import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Common

/-!
# One litre in each bottle (OEIS A387318): definitions

Bottles are numbered `1, …, n`; bottle `i` has capacity `c i` (for the OEIS sequence, `c i = i`).
A state is a function `b : ℕ → ℕ`, `b i` litres in bottle `i`, and `0` for every number that is not a bottle.
-/

open Finset

namespace Bottles

/-- Pour bottle `i` into bottle `j`: move `min (b i) (c j - b j)` litres, so that afterwards
bottle `i` is empty or bottle `j` is full. -/
def pour (c b : ℕ → ℕ) (i j : ℕ) : ℕ → ℕ := fun x =>
  if x = i then b i - min (b i) (c j - b j)
  else if x = j then b j + min (b i) (c j - b j)
  else b x

/-- `Reach n c m b b'`: there is a sequence of exactly `m` pours that leads from `b` to `b'`. -/
inductive Reach (n : ℕ) (c : ℕ → ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | refl (b : ℕ → ℕ) : Reach n c 0 b b
  | step {m : ℕ} {b b' : ℕ → ℕ} {i j : ℕ} (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hij : i ≠ j)
      (h : Reach n c m (pour c b i j) b') : Reach n c (m + 1) b b'

/-- A valid starting state: no bottle holds more than its capacity, and there are `n` litres in total. -/
structure Valid (n : ℕ) (c b : ℕ → ℕ) : Prop where
  cap : ∀ i ∈ Icc 1 n, b i ≤ c i
  out : ∀ i, i ∉ Icc 1 n → b i = 0
  sum : ∑ i ∈ Icc 1 n, b i = n

/-- The goal: one litre in each bottle. -/
def goal (n : ℕ) : ℕ → ℕ := fun i => if i ∈ Icc 1 n then 1 else 0

/-- The value of the sequence. -/
def a (n : ℕ) : ℕ := if n = 3 ∨ n = 4 ∨ n = 6 then n + n / 3 - 2 else n + n / 3 - 1

/-- The number of empty bottles. -/
def empties (n : ℕ) (b : ℕ → ℕ) : ℕ := #{i ∈ Icc 1 n | b i = 0}

variable {n : ℕ} {c b : ℕ → ℕ} {i j : ℕ}

theorem pour_src : pour c b i j i = b i - min (b i) (c j - b j) := by simp [pour]

theorem pour_tgt (h : i ≠ j) : pour c b i j j = b j + min (b i) (c j - b j) := by
  simp [pour, h.symm]

theorem pour_other {x : ℕ} (hi : x ≠ i) (hj : x ≠ j) : pour c b i j x = b x := by
  simp [pour, hi, hj]

theorem Reach.trans {m m' : ℕ} {b b' b'' : ℕ → ℕ} (h : Reach n c m b b') (h' : Reach n c m' b' b'') :
    Reach n c (m + m') b b'' := by
  induction h with
  | refl b => simpa using h'
  | step hi hj hij _ ih =>
    have := Reach.step hi hj hij (ih h')
    rwa [show ∀ x y : ℕ, x + 1 + y = x + y + 1 by intros; omega]

theorem Reach.one (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hij : i ≠ j) :
    Reach n c 1 b (pour c b i j) := Reach.step hi hj hij (Reach.refl _)

/-- Splitting a sum at two places. -/
theorem sum_split (X : Finset ℕ) (g : ℕ → ℕ) (h : i ≠ j) :
    ∑ x ∈ X, g x = ∑ x ∈ (X.erase i).erase j, g x + (if i ∈ X then g i else 0)
      + (if j ∈ X then g j else 0) := by
  by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
  · have h1 := sum_erase_add X g hi
    have h2 := sum_erase_add (X.erase i) g (mem_erase.2 ⟨h.symm, hj⟩)
    simp only [hi, hj, ite_true]; omega
  · have h1 := sum_erase_add X g hi
    have : (X.erase i).erase j = X.erase i := erase_eq_of_notMem (by simp [hj])
    simp only [hi, hj, ite_true, ite_false, this]; omega
  · have h1 := sum_erase_add X g hj
    have : X.erase i = X := erase_eq_of_notMem hi
    simp only [hi, hj, ite_true, ite_false, this]; omega
  · have h1 : X.erase i = X := erase_eq_of_notMem hi
    have h2 : X.erase j = X := erase_eq_of_notMem hj
    simp [hi, hj]

theorem card_split (X : Finset ℕ) (h : i ≠ j) :
    #X = #((X.erase i).erase j) + (if i ∈ X then 1 else 0) + (if j ∈ X then 1 else 0) := by
  simpa using sum_split X (fun _ => 1) h

end Bottles
