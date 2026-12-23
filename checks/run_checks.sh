#!/usr/bin/env bash
# Short check of the theorems (a few seconds on 8 cores). Needs gcc with OpenMP and Python 3.
set -euo pipefail
cd "$(dirname "$0")"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
gcc -O2 -fopenmp bottles.c -o "$T/bottles"
echo "Capacities 1..n, whole litres:"
for n in 2 3 4 5 6 7 8 9 10; do "$T/bottles" 1 $(seq 1 $n); done
echo "Capacities 1..n, contents in multiples of 1/N:"
"$T/bottles" 11 1 2; "$T/bottles" 11 1 2 3; "$T/bottles" 11 1 2 3 4; "$T/bottles" 7 1 2 3 4 5
echo "Definitions of the Lean proof against brute force:"
python3 lean_definitions.py 8
echo "Other capacities:"
python3 capacities.py "$T/bottles"
