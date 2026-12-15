#!/bin/sh
set -eu
unset PYTHONOPTIMIZE
python3 -c "import sys; sys.exit(not __debug__)"
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
here=$(pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/e137.XXXXXXXX")
trap 'rm -rf "$out"' EXIT
mkdir "$out/certificates"
python3 proof/mixed.py
python3 proof/interval.py > "$out/interval.txt"
cmp results/interval.txt "$out/interval.txt"
(cd "$out" && python3 "$here/proof/long.py")
cmp certificates/rules17.txt "$out/certificates/rules17.txt"
python3 proof/audit.py
python3 proof/combine.py
python3 proof/checkblocks.py results/b80.log > "$out/residual"
tail -n 1 "$out/residual"
for src in small odd gauss block middle; do
  "${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra "proof/$src.cpp" -o "$out/$src"
done
run() {
 echo "Running $1 $2"
 "$out/$1" "$2" > "$out/$3"
 cmp "$out/$3" "results/$3"
}
run small 62 s62.log & s=$!
run odd 135 o135.log & o=$!
run gauss 84 g84.txt
run middle 32 middle.log
run block 80 b80.log < certificates/rules17.txt
wait "$s"
wait "$o"
echo "All checks passed."
