#!/usr/bin/env python3
"""Standalone Python 3.10+ Lean replay. Run from a private build directory.

  LEAN_PATH=... python3 replay.py --jobs 8 --priority Root.A Root.A Root.B
  python3 replay.py --targets targets.txt --plan

Only src/ modules in the requested dependency closure are scheduled. Names in
priority order give their dependencies precedence, then long chains win ties.
The external LEAN_PATH must contain only trusted third-party libraries. Change
--cache-key when their revision changes in place. Use --fresh to ignore stamps.
The audit covers exactly the #print axioms commands present in each source.
"""
import argparse
import collections
import concurrent.futures as cf
import fcntl
import graphlib
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ARTIFACTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".ilean")
NAME = re.compile(r"[^\s.\\/\x00:]+(?:\.[^\s.\\/\x00:]+)*\Z")
# Quoted component names such as Foo.«lemma» use Foo/lemma.lean.
COMP = r"(?:«[^»\r\n]+»|[\w'!?\u0300-\u036f]+)"
QUAL = COMP + r"(?:\." + COMP + r")*"
IMPORT = re.compile(r"(?m)^[ \t]*(?:(?:public|private|meta|all)\s+)*import\s+"
                    r"(?:(?:all|meta)\s+)*(" + QUAL + r")")
CHECK = re.compile(r"(?m)^[ \t]*#print\s+axioms\s+(" + QUAL + r")")
LEX = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"', re.S)
BLOCK = re.compile(r"/-|-/")
DIAGNOSTIC = re.compile(r"\bsorryAx\b|\bdeclaration uses [`'\"]?sorry\b|"
                        r"(?:^|:\s+)error(?:\([^\n)]*\))?:|^\s*PANIC\b", re.M)
REPORT = re.compile(r"(?m)^[ \t]*'([^\r\n]+)'\s+(?:depends on axioms:\s*"
                    r"\[([^\]]*)\]|does not depend on any axioms\.?)[ \t]*\r?$")
BANNER = re.compile(r"(?m)^[ \t]*'[^\r\n]+'\s+(?:depends on axioms|does not depend on any axioms)")


def checked_name(s):
    name = s.replace("«", "").replace("»", "")
    if not NAME.fullmatch(name) or name.startswith("-"):
        raise ValueError(f"invalid module name {s!r}")
    return name


def path(base, name, ext):
    return base.joinpath(*name.split(".")).with_suffix(ext)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(p):
    h = hashlib.sha256()
    with p.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def fingerprint(value):
    return sha(json.dumps(value, sort_keys=True, ensure_ascii=False).encode())


def dump(p, data):
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(data, sort_keys=True, ensure_ascii=False, indent=1) + "\n",
                   encoding="utf-8")
    os.replace(tmp, p)


def uncomment(text):
    """Erase strings, -- comments and arbitrarily nested /- comments."""
    pieces, pos = [], 0
    while match := LEX.search(text, pos):
        pieces.append(text[pos:match.start()])
        pos = match.end()
        if match[0] == "/-":
            depth = 1
            while depth:
                token = BLOCK.search(text, pos)
                if not token:
                    raise ValueError("unterminated Lean block comment")
                depth += 1 if token[0] == "/-" else -1
                pos = token.end()
        pieces.append(" " + "\n" * text.count("\n", match.start(), pos))
    pieces.append(text[pos:])
    return "".join(pieces)


def scan(data):
    text = uncomment(data.decode("utf-8-sig"))
    imports = list(dict.fromkeys(checked_name(m) for m in IMPORT.findall(text)))
    expected = [s.replace("«", "").replace("»", "").removeprefix("_root_.")
                for s in CHECK.findall(text)]
    if len(expected) != len(re.findall(r"(?m)^\s*#print\s+axioms\b", text)):
        raise ValueError("unparsed #print axioms instruction")
    if re.search(r"\b(?:sorryAx|sorry|admit)\b", text):
        raise ValueError("sorry, admit or sorryAx in source")
    return imports, expected, bool(re.search(r"(?m)^\s*module\b", text))


def audit(log, expected):
    output = log.read_text(encoding="utf-8")
    if hit := DIAGNOSTIC.search(output):
        raise ValueError(f"Lean diagnostic: {hit[0].strip()}")
    reports = REPORT.findall(output)
    if len(reports) != len(BANNER.findall(output)) or len(reports) != len(expected):
        raise ValueError(f"axiom reports: expected {len(expected)}, found {len(reports)}")
    got = collections.Counter()
    results = []
    for name, payload in reports:
        names = [a.strip() for a in payload.split(",")] if payload.strip() else []
        if set(names) - AXIOMS:
            raise ValueError(f"unexpected axioms for {name}: {names}")
        got[name.replace("«", "").replace("»", "")] += 1
        results.append([name, names])
    # Lean resolves short and partly qualified names in the open namespaces.
    for target in sorted(expected, key=lambda s: -len(s)):
        if got[target]:
            got[target] -= 1
        else:
            found = next((x for x in got if got[x] and x.endswith("." + target)), None)
            if not found:
                raise ValueError(f"missing axiom report for {target}")
            got[found] -= 1
    return results


def load_list(files):
    names = []
    for file in files:
        for line in Path(file).read_text(encoding="utf-8-sig").splitlines():
            names.extend(line.partition("#")[0].split())
    return names


def build_graph(src, roots, preferred):
    graph, inputs, errors, external, priority = {}, {}, {}, {}, {}
    for rank, root in enumerate(dict.fromkeys(preferred + roots)):
        todo = [root]
        while todo:
            name = todo.pop()
            if name in graph:
                continue
            graph[name], priority[name] = [], rank
            try:
                data = path(src, name, ".lean").read_bytes()
                imports, checks, is_module = scan(data)
                inputs[name] = (sha(data), checks, is_module)
                internal = [m for m in imports if path(src, m, ".lean").is_file()]
                graph[name] = internal
                external[name] = [m for m in imports if m not in internal]
                todo.extend(reversed(internal))
            except (OSError, ValueError) as exc:
                errors[name] = str(exc)
    return graph, inputs, errors, external, priority


def flags(name, args):
    stack = (65536 if name.startswith("Erdos137.") else
             16384 if name.startswith("OAI.") else 8192)
    implicit = name.startswith(("JSP300.", "Relative")) or name == "JSP300"
    for prefix in args.implicit:
        if name.startswith(prefix):
            implicit = True
    for prefix in args.no_implicit:
        if name.startswith(prefix):
            implicit = False
    for prefix, size in args.stack:
        if name.startswith(prefix):
            stack = size
    return ["-j1", "-s" + str(stack)] + ([] if implicit else ["-DautoImplicit=false"])


def artifacts(obj, name):
    files = {}
    for suffix in ARTIFACTS:
        p = path(obj, name, suffix)
        if p.is_file():
            if p.is_symlink() or p.stat().st_size == 0:
                raise ValueError(f"invalid output {p}")
            files[suffix] = digest(p)
    if ".olean" not in files:
        raise ValueError(f"missing {name}.olean")
    return files


def run_build(args, src, obj, logs, roots, priority_names):
    graph, inputs, invalid, external, ranks = build_graph(src, roots, priority_names)
    topo = graphlib.TopologicalSorter(graph)
    cycle = []
    try:
        topo.prepare()
    except graphlib.CycleError as exc:
        cycle = exc.args[1]
        print("import cycle:", " -> ".join(cycle), flush=True)
    order = []
    while topo.is_active():
        layer = topo.get_ready()
        order.extend(layer)
        topo.done(*layer)
    # Kahn's algorithm retains independent DAGs when a cycle is present.
    unresolved = set(graph).difference(order)
    children = {m: [] for m in graph}
    count = {m: len(graph[m]) for m in graph}
    for m, deps in graph.items():
        for d in deps:
            children[d].append(m)
    depth = {}
    for m in reversed(order):
        depth[m] = 1 + max((depth[c] for c in children[m] if c in depth), default=0)
    plan = {"targets": roots, "priority": priority_names, "deps": graph,
            "external": external, "invalid": invalid, "cycle": cycle,
            "unresolved": sorted(unresolved), "order": order,
            "sources": {m: {"sha256": s, "checks": e, "module": mod,
                             "flags": flags(m, args)} for m, (s, e, mod) in inputs.items()}}
    dump(logs / "plan.json", plan)
    print(f"plan: {len(graph)} modules, {len(roots)} targets, "
          f"{sum(len(i[1]) for i in inputs.values())} axiom checks, {args.jobs} workers",
          flush=True)
    for m, error in invalid.items():
        print("invalid", m, error, flush=True)
    if args.plan:
        return int(bool(invalid or unresolved))

    lean = shutil.which(args.lean)
    if not lean:
        raise ValueError(f"Lean executable not found: {args.lean}")
    lean = os.path.abspath(lean)  # do not dereference the elan 'lean' proxy
    paths = [Path(s).absolute() for s in os.getenv("LEAN_PATH", "").split(os.pathsep) if s]
    env = dict(os.environ, LEAN_NUM_THREADS="1", NO_COLOR="1",
               LEAN_PATH=os.pathsep.join(map(str, [obj, *paths])))
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    print(version, flush=True)
    salt = fingerprint([digest(Path(__file__)), version, digest(Path(lean)),
                        env["LEAN_PATH"], env.get("ELAN_TOOLCHAIN"), args.cache_key])
    # Include first-party external imports in addition to the library revision salt.
    lib_keys = {}
    for dep in sorted({d for deps in external.values() for d in deps}):
        if path(obj, dep, ".olean").exists():
            lib_keys[dep] = None  # never load an obsolete local module as an external
            continue
        lib_keys[dep] = "toolchain"
        for lib in paths:
            file = path(lib, dep, ".olean")
            if file.is_file():
                lib_keys[dep] = fingerprint([str(lib), artifacts(lib, dep)])
                break
    status, keys, failed = {}, {}, {}
    stats = collections.Counter()
    queue = []
    started = time.monotonic()

    def build(name):
        if name in invalid:
            raise ValueError(invalid[name])
        source = path(src, name, ".lean")
        target = path(obj, name, ".olean")
        log, stamp = logs / (name + ".log"), logs / (name + ".json")
        local, expected, is_mod = inputs[name]
        if digest(source) != local:
            raise ValueError("source changed after dependency scan")
        for dep in external[name]:
            if lib_keys[dep] is None:
                raise ValueError(f"local source missing for stale object {dep}")
        options = flags(name, args)
        sig = fingerprint([salt, name, local, options, [(d, keys[d]) for d in graph[name]],
                           [(d, lib_keys[d]) for d in external[name]]])
        if not args.fresh and stamp.is_file() and log.is_file() and target.is_file():
            try:
                saved = json.loads(stamp.read_text(encoding="utf-8"))
                if (saved["signature"] == sig and saved["returncode"] == 0
                        and saved["log"] == digest(log) and saved["artifacts"] == artifacts(obj, name)
                        and saved["axioms"] == audit(log, expected)):
                    return "cached", fingerprint([sig, saved["artifacts"]]), len(saved["axioms"])
            except (ValueError, KeyError, TypeError, OSError):
                pass
        stamp.unlink(missing_ok=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        for ext in ARTIFACTS:
            path(obj, name, ext).unlink(missing_ok=True)
        command = [lean, *options, "-R", str(src), str(source), "-o", str(target)]
        t = time.monotonic()
        with log.open("wb") as stream:
            result = subprocess.run(command, env=env, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode != 0:
            raise ValueError(f"Lean returncode {result.returncode} (see {log})")
        reports = audit(log, expected)
        produced = artifacts(obj, name)
        if digest(source) != local:
            raise ValueError("source changed during compilation")
        dump(stamp, {"signature": sig, "module": name, "source": local,
                     "artifacts": produced, "log": digest(log), "axioms": reports,
                     "command": command, "version": version, "returncode": result.returncode,
                     "elapsed": time.monotonic()-t, "module_header": is_mod})
        return "passed", fingerprint([sig, produced]), len(reports)

    def enqueue(m):
        heapq.heappush(queue, (ranks[m], -depth[m], -len(children[m]), m))

    for m in order:
        if not count[m]:
            enqueue(m)
    running = {}
    events = logs / "events.jsonl"
    summary = logs / "summary.json"
    summary.unlink(missing_ok=True)
    with events.open("w", encoding="utf-8") as stream, cf.ThreadPoolExecutor(args.jobs) as pool:
        def record(m, state, error=None, reports=0):
            state_row = {"module": m, "state": state, "elapsed": round(time.monotonic()-started, 3)}
            if error:
                state_row["error"] = error
            if state != "running":
                status[m] = state
                stats[state] += 1
                stats["reports"] += reports
                if state == "failed":
                    failed[m] = error
                for nxt in children[m]:
                    count[nxt] -= 1
                    if not count[nxt] and nxt not in unresolved:
                        enqueue(nxt)
            stream.write(json.dumps(state_row, ensure_ascii=False) + "\n")
            stream.flush()
            if not args.quiet or state in ("failed", "cycle") or m in roots:
                print(f"[{len(status)}/{len(graph)}] {state} {m}", error or "", flush=True)

        for m in sorted(unresolved):
            record(m, "cycle" if m in cycle else "blocked", "cyclic dependency")
        while queue or running:
            while queue and len(running) < args.jobs:
                m = heapq.heappop(queue)[-1]
                bad = [d for d in graph[m] if d not in keys]
                if bad:
                    record(m, "blocked", "dependency: " + ", ".join(bad))
                    continue
                record(m, "running")
                running[pool.submit(build, m)] = m
            if running:
                for future in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
                    m = running.pop(future)
                    try:
                        state, keys[m], reports = future.result()
                    except Exception as error:
                        record(m, "failed", str(error) or type(error).__name__)
                    else:
                        record(m, state, reports=reports)
    ok = len(keys) == len(graph) and all(m in keys for m in roots)
    result = {"pass": ok, "targets": {m: status.get(m) for m in roots},
              "status": status, "failures": failed, "stats": dict(stats),
              "version": version, "environment_key": salt, "seconds": time.monotonic()-started}
    dump(summary, result)
    print("PASS" if ok else "FAIL", dict(stats), "targets:", result["targets"], flush=True)
    return int(not ok)


def main():
    cli = argparse.ArgumentParser(description=__doc__,
                                  formatter_class=argparse.RawDescriptionHelpFormatter)
    cli.add_argument("modules", nargs="*")
    cli.add_argument("--targets", action="append", default=[], metavar="FILE")
    cli.add_argument("--priority", action="append", default=[], metavar="MODULE")
    cli.add_argument("--priority-file", action="append", default=[], metavar="FILE")
    cli.add_argument("--root", type=Path, default=Path.cwd())
    cli.add_argument("--jobs", type=int, default=int(os.getenv("JOBS", "2")))
    cli.add_argument("--lean", default=os.getenv("LEAN", "lean"))
    cli.add_argument("--cache-key", default=os.getenv("REPLAY_CACHE_KEY", ""))
    cli.add_argument("--stack", action="append", default=[], metavar="PREFIX=KB")
    cli.add_argument("--implicit", action="append", default=[], metavar="PREFIX")
    cli.add_argument("--no-implicit", action="append", default=[], metavar="PREFIX")
    cli.add_argument("--plan", action="store_true")
    cli.add_argument("--fresh", action="store_true")
    cli.add_argument("--quiet", action="store_true")
    args = cli.parse_intermixed_args()
    if args.jobs < 1:
        cli.error("--jobs must be positive")
    stacks = []
    for spec in args.stack:
        prefix, _, size = spec.partition("=")
        if not size.isdecimal() or int(size) < 1:
            cli.error("--stack needs PREFIX=positive_integer")
        stacks.append((prefix, int(size)))
    args.stack = stacks
    root = args.root.resolve()
    src, obj, logs = [root / n for n in ("src", "obj", "logs")]
    if not src.is_dir():
        cli.error(f"source directory not found: {src}")
    preferred = [checked_name(m) for m in args.priority + load_list(args.priority_file)]
    requested = args.modules + load_list(args.targets)
    roots = list(dict.fromkeys([checked_name(m) for m in requested] + preferred))
    if not roots:
        cli.error("specify Lean modules or --targets FILE")
    for folder in [obj, logs]:
        if folder.is_symlink():
            cli.error(f"output directory cannot be a symlink: {folder}")
        folder.mkdir(exist_ok=True)
    with (root / ".replay.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return run_build(args, src, obj, logs, roots, preferred)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"replay failed: {err}")
