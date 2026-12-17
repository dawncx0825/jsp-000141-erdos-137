"""Check import coverage and the axiom reports printed by Audit.lean."""
from pathlib import Path
import json
from replay import audit, scan

plan = json.loads(Path("logs/plan.json").read_text())
modules = Path("modules.txt").read_text().splitlines()
if list(sorted(plan["deps"])) != modules or plan["targets"] != ["UpFinalSolution"]:
    raise SystemExit("Unexpected dependency graph")
expected = scan(Path("Audit.lean").read_bytes())[1]
reports = audit(Path("logs/audit.txt"), expected)
if len(reports) != 4:
    raise SystemExit("Expected four theorem reports")
print(f"Verified {len(modules)} modules and {len(reports)} final axiom reports")
