#!/bin/bash
# Rebuilds the project, looks for gaps, and lists the axioms behind every main theorem. Exits 1 if anything is wrong.
export PATH=$HOME/.elan/bin:$PATH; cd "$(dirname "$0")" || exit 1
lake build || exit 1
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|debug\.)' Bottles/*.lean; then echo "FORBIDDEN WORD FOUND"; exit 1; fi
lake env lean Audit.lean > audit.txt 2>&1 || { cat audit.txt; exit 1; }
cat audit.txt
want=$(grep -c '^#print axioms' Audit.lean)
bad=$(grep 'depends on axioms' audit.txt | sed 's/.*\[//; s/\]//; s/, /\n/g' | grep -vxE 'propext|Classical.choice|Quot.sound')
got=$(grep -cE 'depends on axioms|does not depend on any axioms' audit.txt)
[ -z "$bad" ] && [ "$got" = "$want" ] || { echo "UNEXPECTED AXIOM"; exit 1; }
echo "$got of $want theorems rest only on the standard axioms of Lean"
for m in Defs Lower Families Upper Small Main; do
  lake env leanchecker Bottles.$m && echo "Bottles.$m: kernel replay ok" || { echo "Bottles.$m: REPLAY FAILED"; exit 1; }
done
echo "AUDIT PASSED"
