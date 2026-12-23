# Lean 4 proof: one litre in each bottle (OEIS A387318)

Bottles of capacities 1, …, n hold n litres together, in whole litres. A pour goes on until the source is empty or the target is
full. The goal is one litre in each bottle. The theorem gives the number of pours that the worst start needs:

```lean
def a (n : ℕ) : ℕ := if n = 3 ∨ n = 4 ∨ n = 6 then n + n / 3 - 2 else n + n / 3 - 1

theorem isGreatest_dist (hn : 1 ≤ n) : IsGreatest {d | ∃ b, Valid n id b ∧ dist n id b = d} (a n)

theorem main (hn : 1 ≤ n) :
    (∀ b, Valid n id b → ∃ l ≤ a n, Reach n id l b (goal n)) ∧
      ∃ b, Valid n id b ∧ ∀ l, Reach n id l b (goal n) → a n ≤ l

theorem best_possible {c : ℕ → ℕ} (hn : 1 ≤ n) (hc : ∀ i ∈ Icc 1 n, i ≤ c i) :
    ∃ b, Valid n c b ∧ ∀ l, Reach n c l b (goal n) → a n ≤ l
```

`/` is division without remainder. `id` stands for the capacities c i = i.

| File | Contents |
|---|---|
| `Bottles/Defs.lean` | the puzzle: `pour`, `Reach` (a sequence of exactly m pours), `Valid`, `goal`, `a`. **Read this file to see what is proved** |
| `Bottles/Lower.lean` | what holds after each pour of an arbitrary sequence (types of pours, clusters) |
| `Bottles/Families.lean` | starting states that need at least `a n` pours |
| `Bottles/Upper.lean` | ways to reach the goal quickly |
| `Bottles/Small.lean` | n = 3, n = 4, and n = 6 with four empty bottles, state by state |
| `Bottles/Main.lean` | the theorems above, the formula for n ≥ 7, and the values for n = 1, …, 15 |

## Check it yourself

Install [Lean](https://lean-lang.org/install/), then in this folder:

```bash
lake exe cache get
```

```bash
./audit.sh
```

The script builds everything, searches for gaps (`sorry`, extra axioms, `native_decide`), prints the axioms used by each theorem
(only `propext`, `Classical.choice`, `Quot.sound`), and lets Lean's kernel check all compiled files a second time.
The last output is in `audit.txt`.

## Limits

Not formalized: the maximum for each number of empty bottles, and the results about real contents. The files were written by
Claude, an AI system by Anthropic. Lean checks the proofs; that the definitions describe the puzzle has to be judged by a
reader. `../checks/lean_definitions.py` compares them with a brute-force search for small n.
