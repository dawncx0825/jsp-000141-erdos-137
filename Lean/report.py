#!/usr/bin/env python3
"""Read-only audit of a downloaded replay.py logs/ directory, Python 3.10+.

python3 -B report.py --logs fetched/logs --src src --targets first.txt > first.report
Exit codes: 0 complete pass, 1 complete with failures, 2 partial, 3 inconsistent.
Repeat --targets to require the union of those lists as the exact planned roots.
A complete report needs plan.json, events.jsonl, summary.json and all passing
.json/.log pairs. Historical stamps with no current success event never count.
No Lean executable, object directory, replay.py or network access is needed.
"""
import argparse
from collections import Counter, defaultdict
import graphlib
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys

SUCCESS = {"passed", "cached"}
TERMINAL = SUCCESS | {"blocked", "cycle", "failed"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
IDENT = r"(?:«[^\n»]+»|[\w'!?\u0300-\u036f]+)"
QUALIFIED = IDENT + r"(?:\." + IDENT + r")*"
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|all|meta)\s+)*"
                    r"import\s+(?:(?:meta|all)\s+)*(" + QUALIFIED + r")")
PRINT = re.compile(r"(?m)^[ \t]*#print\s+axioms\s+(" + QUALIFIED + r")")
# Keep Lean comments, string literals and character quotes out of the scan.
TOKEN = re.compile(r'''/-|--[^\n]*|'"'|"[^"\\]*(?:\\.[^"\\]*)*"''', re.S)
DELIM = re.compile(r"/-|-/")
LEAN_REPORT = re.compile(
    r"^ *'([^\n\r]+)' +(?:does not depend on any axioms\.?|"
    r"depends on axioms:\s*\[([^\]]*)\])[ \t]*\r?$", re.M)
DIAGNOSTIC = re.compile(
    r"\bsorryAx\b|declaration uses .?sorry\b|(?:^|:\s+)error(?:\([^\n)]*\))?:|^\s*PANIC\b", re.M)
HEX = re.compile(r"[0-9a-f]{64}\Z")
ERRORS = (KeyError, TypeError, ValueError, OSError, IndexError, AttributeError)


def require(cond, why):
    if not cond:
        raise ValueError(why)


def strict_pairs(items):
    obj = dict(items)
    require(len(items) == len(obj), "duplicate JSON field")
    return obj


def decode(raw):
    return json.loads(raw, object_pairs_hook=strict_pairs)


def read(path):
    return decode(path.read_bytes())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_version(v, opts):
    require(isinstance(v, str) and v and
            re.search(r"(?<![\d.])" + re.escape(opts.version) + r"(?![\d.])", v)
            and (opts.any_platform or "linux" in v.lower()), f"unexpected compiler version/platform: {v}")


def fingerprint(value):
    return sha(json.dumps(value, sort_keys=True, ensure_ascii=False).encode())


def norm(name):
    return name.replace("«", "").replace("»", "").removeprefix("_root_.")


def module_path(m):
    require(re.fullmatch(QUALIFIED, m) and norm(m) == m, f"unsafe module name {m!r}")
    return PurePosixPath(*m.split(".")).with_suffix(".lean")


def strip_lean(text):
    chunks, cursor = [], 0
    while token := TOKEN.search(text, cursor):
        chunks.append(text[cursor:token.start()])
        cursor = token.end()
        if token.group() == "/-":
            level = 1
            while level:
                edge = DELIM.search(text, cursor)
                require(edge, "unclosed block comment")
                level += 1 if edge.group() == "/-" else -1
                cursor = edge.end()
        chunks.append(" " + "\n" * text.count("\n", token.start(), cursor))
    chunks.append(text[cursor:])
    return "".join(chunks)


def scan(data):
    text = strip_lean(data.decode("utf-8-sig"))
    imports = list(dict.fromkeys(map(norm, IMPORT.findall(text))))
    checks = list(map(norm, PRINT.findall(text)))
    require(len(checks) == len(re.findall(r"(?m)^[ \t]*#print\s+axioms\b", text)),
            "cannot parse #print axioms command")
    require(not re.search(r"\b(?:sorryAx|sorry|admit)\b", text), "sorry/admit in source")
    return imports, checks, bool(re.search(r"(?m)^[ \t]*module\b", text))


def audit_axioms(output, wanted):
    hit = DIAGNOSTIC.search(output)
    if hit:
        raise ValueError("Lean diagnostic " + hit.group().strip())
    found = LEAN_REPORT.findall(output)
    banners = re.findall(r"(?m)^\s*'[^\n\r]+'\s+(?:depends on axioms|does not depend on any axioms)", output)
    require(len(found) == len(banners) == len(wanted),
            f"expected {len(wanted)} axiom reports, parsed {len(found)} of {len(banners)}")
    results = []
    remaining = Counter()
    for name, payload in found:
        names = [x.strip() for x in payload.split(",")] if payload.strip() else []
        require(set(names) <= AXIOMS, f"unapproved axiom in {name}: {names}")
        remaining[norm(name)] += 1
        results.append([name, names])
    # Most qualified requests first. The log may expand a short name in a namespace.
    for name in sorted(wanted, key=len, reverse=True):
        full = name if remaining[name] else next(
            (k for k in remaining if remaining[k] and k.endswith("." + name)), None)
        require(full, f"missing #print axioms {name}")
        remaining[full] -= 1
    return results


def check_stamp(m, info, logs, version, opts):
    stamp = read(logs / (m + ".json"))
    require(stamp["module"] == m and stamp["source"] == info["sha256"]
            and stamp["module_header"] is info["module"], "stamp mismatches module or source")
    require(type(stamp["returncode"]) is int and stamp["returncode"] == 0, "nonzero return code")
    v = stamp["version"]
    check_version(v, opts)
    require(not version or version == v, "Lean version mismatch")
    args = stamp["command"]
    i = 1 + len(info["flags"])
    require(isinstance(args, list) and args[0] and len(args) == i + 5 and
            args[1:i] == info["flags"] and args[i] == "-R" and args[i+3] == "-o",
            "compiler flags or command mismatch")
    remote_src = PurePosixPath(args[i+1])
    require(remote_src.name == "src" and remote_src.is_absolute() and
            PurePosixPath(args[i+2]) == remote_src / module_path(m) and
            PurePosixPath(args[i+4]) == remote_src.parent / "obj" / module_path(m).with_suffix(".olean"),
            "compiler source/output paths mismatch")
    arts = stamp["artifacts"]
    require(".olean" in arts and all(HEX.fullmatch(x) for x in arts.values())
            and HEX.fullmatch(stamp["signature"]), "invalid artifact or cache digest")
    raw = (logs / (m + ".log")).read_bytes()
    require(sha(raw) == stamp["log"], "log SHA256 mismatch")
    reports = audit_axioms(raw.decode("utf-8"), info["checks"])
    require(reports == stamp["axioms"], "stamp differs from actual axiom reports")
    return stamp, reports


def closure(graph, roots):
    reached, todo = set(), list(roots)
    while todo:
        m = todo.pop()
        if m not in reached:
            reached.add(m)
            todo.extend(graph[m])
    return reached


def check_plan(plan, opts):
    graph, roots = plan["deps"], plan["targets"]
    require(isinstance(graph, dict) and graph and isinstance(roots, list) and roots,
            "empty plan or targets")
    require(len(roots) == len(set(roots)) and set(roots) <= graph.keys() and
            set(plan["priority"]) <= set(roots), "invalid roots or priority")
    if opts.targets:
        expected = {norm(x) for f in opts.targets for line in f.read_text(encoding="utf-8-sig").splitlines()
                    for x in line.partition("#")[0].split()}
        require(set(roots) == expected, f"target list differs: {sorted(set(roots) ^ expected)[:10]}")
    for m, deps in graph.items():
        module_path(m)
        require(isinstance(deps, list) and len(deps) == len(set(deps)) and set(deps) <= graph.keys(),
                f"{m}: duplicate or missing local dependencies")
    require(closure(graph, roots) == graph.keys(), "plan has modules unreachable from roots")
    sorter = graphlib.TopologicalSorter(graph)
    try:
        sorter.prepare()
    except graphlib.CycleError:
        pass
    ready = set()
    while sorter.is_active():
        layer = sorter.get_ready()
        ready.update(layer)
        sorter.done(*layer)
    seen = set()
    for m in plan["order"]:
        require(m not in seen and set(graph[m]) <= seen, f"bad topological order at {m}")
        seen.add(m)
    require(seen == ready and sorted(graph.keys() - ready) == plan["unresolved"],
            "order or unresolved set inconsistent")
    cycle = plan["cycle"]
    if len(ready) < len(graph):
        require(len(cycle) > 1 and cycle[0] == cycle[-1] and
                all(y in graph[x] for x, y in zip(cycle, cycle[1:])), "invalid cycle witness")
    else:
        require(not cycle, "spurious cycle")
    require(graph.keys() == plan["sources"].keys() == plan["external"].keys()
            and not plan["invalid"], "missing source/edge record or invalid source in plan")
    return graph, roots


def events(logs, graph, plan, finalized):
    status, failures = {}, {}
    path = logs / "events.jsonl"
    if not path.exists() and not finalized:
        return status, failures
    unresolved = set(plan["unresolved"])
    with path.open("rb") as stream:
        for n, line in enumerate(stream, 1):
            if not line.endswith(b"\n") and not finalized:
                break  # an in-flight write at the end of a partial snapshot
            row = decode(line)
            m, state = row["module"], row["state"]
            require(m in graph and state in TERMINAL | {"running"}, f"unknown event #{n}")
            old = status.get(m)
            if m in unresolved:
                want = "cycle" if m in plan["cycle"] else "blocked"
                require(old is None and state == want, f"inconsistent cycle event for {m}")
            elif state == "running":
                require(old is None and all(status.get(d) in SUCCESS for d in graph[m]),
                        f"{m} started twice or before dependencies passed")
            elif state == "blocked":
                states = [status.get(d) for d in graph[m]]
                require(old is None and all(x in TERMINAL for x in states)
                        and any(x not in SUCCESS for x in states), f"unjustified block for {m}")
            else:
                require(old == "running", f"invalid transition {m}: {old} -> {state}")
            if state == "failed":
                failures[m] = row["error"]
            status[m] = state
    return status, failures


def verify_summary(summary, graph, roots, status, failures, report_count):
    counts = Counter(status.values())
    counts["reports"] = report_count
    require(status.keys() == graph.keys() and set(status.values()) <= TERMINAL,
            "summary without a terminal event for every module")
    require(summary["stats"] == dict(counts) and status == summary["status"]
            and summary["failures"] == failures, "events and summary disagree")
    require(summary["targets"] == {m: status[m] for m in roots}, "root status mismatch")
    require(summary["pass"] is all(v in SUCCESS for v in status.values()), "incorrect pass bit")
    require(HEX.fullmatch(summary["environment_key"]), "invalid environment key")


def short(items, limit):
    xs = sorted(items)
    return ", ".join(xs[:limit]) + (f" (+{len(xs)-limit})" if len(xs) > limit else "")


def run(opts):
    logs, src = opts.logs, opts.src
    require(src.is_dir(), f"no source directory {src}")
    raw = (logs / "plan.json").read_bytes()
    plan = decode(raw)
    graph, roots = check_plan(plan, opts)
    final = (logs / "summary.json").is_file()
    summary = read(logs / "summary.json") if final else None
    status, failures = events(logs, graph, plan, final)
    issues = []
    sources_ok = set()
    wanted = sum(len(plan["sources"][m]["checks"]) for m in graph)
    for m in graph:
        try:
            info = plan["sources"][m]
            data = (src / module_path(m)).read_bytes()
            require(sha(data) == info["sha256"], "source SHA256 mismatch")
            imports, expected, header = scan(data)
            local = [d for d in imports if (src / module_path(d)).is_file()]
            outside = [d for d in imports if d not in local]
            require(local == graph[m] and outside == plan["external"][m], "import lists differ")
            require(expected == info["checks"] and header is info["module"],
                    "axiom requests or module header differ")
            require(re.fullmatch(r"-j1 -s[1-9][0-9]*(?: -DautoImplicit=false)?",
                                 " ".join(info["flags"])), "unexpected compile options")
            sources_ok.add(m)
        except ERRORS as exc:
            issues.append(f"{m}: {exc}")
    if final:
        try:
            check_version(summary["version"], opts)
            verify_summary(summary, graph, roots, status, failures,
                           sum(len(plan["sources"][m]["checks"]) for m in graph
                               if status.get(m) in SUCCESS))
        except ERRORS as exc:
            issues.append(f"summary: {exc}")
    version = summary["version"] if final else None
    verified, keys, used = set(), {}, Counter()
    nreports = nempty = nfiles = nsig = 0
    # External object digests are not downloaded. Cache signatures are reproducible
    # only for modules with no direct external edges and a final environment key.
    for m in plan["order"]:
        if status.get(m) not in SUCCESS or m not in sources_ok:
            continue
        try:
            info = plan["sources"][m]
            stamp, reports = check_stamp(m, info, logs, version, opts)
            version = stamp["version"]
            if not set(graph[m]) <= verified:
                continue  # a local failure already recorded invalidates every descendant
            if final and not plan["external"][m]:
                expected = fingerprint([summary["environment_key"], m, stamp["source"], info["flags"],
                                        [(d, keys[d]) for d in graph[m]], []])
                require(stamp["signature"] == expected, "dependency signature mismatch")
                nsig += 1
            keys[m] = fingerprint([stamp["signature"], stamp["artifacts"]])
            verified.add(m)
            nfiles += bool(reports)
            nreports += len(reports)
            for _, axioms in reports:
                used.update(axioms)
                nempty += not axioms
        except ERRORS as exc:
            issues.append(f"{m}: {exc}")
    counts = Counter(status.get(m, "pending") for m in graph)
    ok = len(verified) == len(graph)
    title, code = (("INVALID", 3) if issues else ("PARTIAL", 2) if not final
                   else ("COMPLETE PASS", 0) if ok else ("COMPLETE FAIL", 1))
    print(f"{title} | {version or 'no successful compile recorded'}")
    print(f"plan SHA256 {sha(raw)}")
    print(f"sources {len(sources_ok)}/{len(graph)} | local edges {sum(map(len, graph.values()))}"
          f" | unresolved {len(plan['unresolved'])} | dependency signatures {nsig}")
    print(f"validated {len(verified)}/{len(graph)} | " +
          " ".join(f"{k}={counts[k]}" for k in
                   ("passed", "cached", "failed", "blocked", "cycle", "running", "pending")))
    print(f"#print axioms {nreports}/{wanted} in {nfiles} validated modules"
          f" | axiom-free={nempty} | " + " ".join(f"{k}={used[k]}" for k in sorted(AXIOMS)))
    groups = defaultdict(list)
    causes = defaultdict(list)
    for root in roots:
        state = status.get(root, "pending")
        if state in SUCCESS and root not in verified:
            state = "unverified"
        groups[state].append(root)
        if root not in verified:
            for bad in closure(graph, [root]):
                if status.get(bad) in {"failed", "cycle"}:
                    causes[bad].append(root)
    print(f"roots {len(set(roots) & verified)}/{len(roots)} validated")
    for state, names in sorted(groups.items()):
        print(f"  {state} ({len(names)}): {short(names, opts.limit)}")
    for bad in sorted(causes)[:opts.limit]:
        msg = str(failures.get(bad, "cycle")).splitlines()
        print(f"  {bad} -> {short(causes[bad], opts.limit)} | {(msg or [''])[0][:180]}")
    if len(causes) > opts.limit:
        print(f"  ... {len(causes)-opts.limit} more failing branches")
    if not final:
        print("No final summary. Only successful events in this snapshot can count.")
    if issues:
        print(f"Audit errors ({len(issues)}):")
        for msg in issues[:opts.limit]:
            print("  " + msg[:240])
    print("Scope: downloaded logs and source #print requests only. No object files rechecked.")
    return code


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--logs", type=Path, required=True)
    parser.add_argument("--src", type=Path, required=True)
    parser.add_argument("--targets", type=Path, action="append", default=[])
    parser.add_argument("--limit", type=int, default=30)
    parser.add_argument("--version", default="4.34.1", help="expected Lean version number")
    parser.add_argument("--any-platform", action="store_true", help="do not require Linux")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("--limit must be positive")
    try:
        return run(args)
    except ERRORS as exc:
        print("INVALID |", str(exc))
        return 3


if __name__ == "__main__":
    sys.exit(main())
