# One litre in each bottle: the worst case of a pouring puzzle

Paper and programs by **Shady Mayez**: [one-litre-in-each-bottle.pdf](one-litre-in-each-bottle.pdf)

Bottles of capacities 1, 2, …, n hold n litres together. A move pours one bottle into another until the first is empty or the
second is full. The goal is one litre in each bottle. The paper proves that the worst start in whole litres needs exactly

a(n) = n + ⌊n/3⌋ − 1 moves, except that n = 3, 4, 6 need one less.

This is OEIS sequence [A387318](https://oeis.org/A387318) by Yifan Xie, where the bound a(n) ≤ (4n−2)/3 was proved. The paper
also finds the maximum for each number of empty bottles, shows that no other capacities (with c₁ = 1 and cᵢ ≥ i) have an
easier worst case, and shows that arbitrary real contents need exactly 2n − 3 moves in the worst case.

## Access

This repository is private. The code and data are **available from the author on request**, so that editors, referees and
readers can review the code and reproduce the results. Please write to
[shadymayezs@gmail.com](mailto:shadymayezs@gmail.com) and name the GitHub account that should get access. No licence for
reuse has been granted.

## Contents

| Path | What it is |
|---|---|
| `one-litre-in-each-bottle.tex`, `.pdf` | the paper |
| `checks/` | programs that compute the exact distance of every start; `checks/reviewer/` has the separate programs of the sceptical AI reviewer |
| `lean/` | complete Lean 4 proof of the formula for a(n), for every n, and of the statement about other capacities; see `lean/README.md` |
| `prior-art-search.md` | where earlier solutions were looked for, what was found, and what could not be checked |

## Reproducing the results

`checks/run_checks.sh` (Linux, gcc with OpenMP, Python 3; a few seconds) runs the main checks. Larger cases:
`gcc -O2 -fopenmp checks/bottles.c -o bottles`, then for example `./bottles 1 1 2 3 4 5 6 7 8 9 10 11`.
Lean definitions against brute force: `python3 checks/lean_definitions.py`. Lean proof: `lean/audit.sh`.
Paper: `latexmk -pdf one-litre-in-each-bottle.tex`

## Status

The proofs, programs and text were produced with Claude, an AI system by Anthropic, at the request of the author. A second
instance of the same system tried to refute them and found no mathematical error. The formula for a(n) and the
statement about other capacities are proved in Lean 4 (`lean/`), for every n. The table for each number of empty bottles and
the results about real contents are not formalized. No mathematician has checked the paper yet. No earlier proof was found, but unpublished work cannot be excluded.
