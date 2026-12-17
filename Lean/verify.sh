#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 - <<'PY'
from pathlib import Path
import hashlib
for row in Path('SHA256SUMS').read_text().splitlines():
    digest, name = row.split('  ', 1)
    if hashlib.sha256(Path(name).read_bytes()).hexdigest() != digest:
        raise SystemExit('File mismatch: ' + name)
PY
lake exe cache get
lake env bash -euo pipefail -c '
  python3 replay.py --implicit Cover --implicit Neutral --implicit QuadraticInput --jobs "${JOBS:-2}" "$@" UpFinalSolution
  python3 report.py --logs logs --src src
  export LEAN_PATH="$PWD/obj:$LEAN_PATH"
  lean -j1 -s65536 -DautoImplicit=false Audit.lean | tee logs/audit.txt
  python3 audit.py
' verify "$@"
