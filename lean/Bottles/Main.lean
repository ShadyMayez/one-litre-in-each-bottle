import Bottles.Small
import Mathlib.Order.Lattice.Nat

/-!
# The main theorem

`a n` is the exact answer for every `n ≥ 1`: from every starting state in whole litres the goal can be reached
with at most `a n` pours, and for one starting state fewer pours are not enough.
-/

open Finset

namespace Bottles

variable {n : ℕ}

/-- Upper bound: the capacities are `1, 2, …, n`. -/
theorem upper (hn : 1 ≤ n) {b : ℕ → ℕ} (hv : Valid n id b) : ∃ l ≤ a n, Reach n id l b (goal n) := by
  have h1n : 1 ∈ Icc 1 n := mem_Icc.2 ⟨le_rfl, hn⟩
  by_cases hk : empties n b = 0
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [← eq_goal hv hk]
    exact Reach.refl b
  by_cases h3 : n = 3
  · subst h3; simpa [a] using upper3 hv
  by_cases h4 : n = 4
  · subst h4; simpa [a] using upper4 hv
  by_cases h6 : n = 6 ∧ empties n b = 4
  · obtain ⟨rfl, h6⟩ := h6
    simpa [a] using upper6 hv h6
  have hb1 := hv.cap 1 h1n
  rw [id_eq] at hb1
  have hn2 : 2 ≤ n := by
    by_contra h
    obtain rfl : n = 1 := by omega
    have := hv.sum
    rw [empties_eq] at hk
    simp only [Icc_self, sum_singleton] at this hk
    simp [this] at hk
  obtain ⟨l₁, h1, r1⟩ := upper_a (c := id) rfl (fun x hx => (mem_Icc.1 hx).1) hn hv
  obtain ⟨l₂, h2, r2⟩ := upper_b hn2 hv
  by_cases hs : l₁ ≤ a n
  · exact ⟨l₁, hs, r1⟩
  by_cases hs' : l₂ ≤ a n
  · exact ⟨l₂, hs', r2⟩
  unfold a at hs hs' ⊢
  by_cases hb : b 1 = 0
  · simp only [hb, ite_true] at h1
    split_ifs at hs hs' ⊢ <;> omega
  · simp only [hb, ite_false] at h1
    have hn3 : 3 ≤ n := by
      by_contra h
      obtain rfl : n = 2 := by omega
      have := hv.sum
      rw [empties_eq] at hk
      rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide)] at this hk
      split_ifs at hk <;> omega
    obtain ⟨l₃, h5, r3⟩ := upper_c hn3 hv (by omega)
    refine ⟨l₃, ?_, r3⟩
    split_ifs at hs hs' ⊢ <;> omega

/-- The least number of pours from `b` to the goal. (It is `0` if the goal cannot be reached;
`upper` shows that this does not happen for the capacities `1, …, n`.) -/
noncomputable def dist (n : ℕ) (c b : ℕ → ℕ) : ℕ := sInf {l | Reach n c l b (goal n)}

/-- **Main theorem**, stated without `dist`. -/
theorem main (hn : 1 ≤ n) :
    (∀ b, Valid n id b → ∃ l ≤ a n, Reach n id l b (goal n)) ∧
      ∃ b, Valid n id b ∧ ∀ l, Reach n id l b (goal n) → a n ≤ l :=
  ⟨fun _ hv => upper hn hv, exists_hard hn fun _ _ => le_rfl⟩

/-- **Main theorem** (OEIS A387318): the largest distance of a starting state is `a n`. -/
theorem isGreatest_dist (hn : 1 ≤ n) : IsGreatest {d | ∃ b, Valid n id b ∧ dist n id b = d} (a n) := by
  have hle : ∀ b, Valid n id b → dist n id b ≤ a n := fun b hv => by
    obtain ⟨l, hl, hr⟩ := upper hn hv
    exact (Nat.sInf_le hr).trans hl
  refine ⟨?_, fun d ⟨b, hv, hd⟩ => hd ▸ hle b hv⟩
  obtain ⟨b, hv, hb⟩ := exists_hard (c := id) hn fun _ _ => le_rfl
  refine ⟨b, hv, le_antisymm (hle b hv) ?_⟩
  obtain ⟨l, _, hr⟩ := upper hn hv
  have h : dist n id b ∈ {l | Reach n id l b (goal n)} := Nat.sInf_mem ⟨l, hr⟩
  exact hb _ h

/-- The formula for all `n ≥ 7`. -/
theorem a_eq (hn : 7 ≤ n) : a n = n + n / 3 - 1 := by
  unfold a; split_ifs <;> omega

/-- The values for `n = 1, …, 15`, as listed in the OEIS. -/
theorem a_values : (List.range 15).map (fun i => a (i + 1)) =
    [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 13, 15, 16, 17, 19] := by decide

/-- For all capacities with `i ≤ c i`, not only for `1, …, n`, some starting state needs at least `a n` pours. -/
theorem best_possible {c : ℕ → ℕ} (hn : 1 ≤ n) (hc : ∀ i ∈ Icc 1 n, i ≤ c i) :
    ∃ b, Valid n c b ∧ ∀ l, Reach n c l b (goal n) → a n ≤ l := exists_hard hn hc

end Bottles
