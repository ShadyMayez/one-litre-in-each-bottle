import Bottles.Upper

/-!
# The exceptional cases `n = 3, 4` and `n = 6` with four empty bottles

A state is a list `[0, b 1, …, b n]`. For every state one of the listed sequences of pours leads to the goal.
The lists were found by a computer search; here the kernel of Lean checks them.
-/

open Finset

namespace Bottles

def toF (L : List ℕ) : ℕ → ℕ := fun x => L.getD x 0

def pourL (L : List ℕ) (i j : ℕ) : List ℕ :=
  (L.set i (L.getD i 0 - min (L.getD i 0) (j - L.getD j 0))).set j
    (L.getD j 0 + min (L.getD i 0) (j - L.getD j 0))

def runL (p : List (ℕ × ℕ)) (L : List ℕ) : List ℕ := p.foldl (fun L m => pourL L m.1 m.2) L

theorem toF_pourL {L : List ℕ} {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
    toF (pourL L i j) = pour id (toF L) i j := by
  funext x
  simp only [toF, pourL, pour, id_eq, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : j = x
  · subst h1; simp [hj, hij.symm]
  · by_cases h2 : i = x
    · subst h2; simp [hi, h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem reach_runL {n : ℕ} (p : List (ℕ × ℕ)) (hp : ∀ m ∈ p, m.1 ∈ Icc 1 n ∧ m.2 ∈ Icc 1 n ∧ m.1 ≠ m.2) :
    ∀ L : List ℕ, L.length = n + 1 → Reach n id p.length (toF L) (toF (runL p L)) := by
  induction p with
  | nil => intro L _; exact Reach.refl _
  | cons m p ih =>
    intro L hL
    obtain ⟨h1, h2, h3⟩ := hp m (by simp)
    have h4 := ih (fun x hx => hp x (by simp [hx])) (pourL L m.1 m.2) (by simp [pourL, hL])
    rw [toF_pourL (by rw [mem_Icc] at h1; omega) (by rw [mem_Icc] at h2; omega) h3] at h4
    exact Reach.step h1 h2 h3 h4

def paths3 : List (List (ℕ × ℕ)) :=
  [[(3, 2), (2, 1)],
  [(1, 2), (3, 1)],
  [],
  [(1, 3), (2, 1)]]

def paths4 : List (List (ℕ × ℕ)) :=
  [[(4, 3), (3, 2), (2, 1)],
  [(2, 3), (4, 2), (2, 1)],
  [(4, 1)],
  [(3, 1)],
  [(2, 4), (3, 2), (2, 1)],
  [(2, 1), (1, 3), (4, 1)],
  [(2, 1)],
  [(2, 1), (1, 4), (3, 1)],
  [(1, 3), (4, 2), (2, 1)],
  [(1, 2), (4, 1)],
  [(1, 2), (3, 1)],
  [(1, 4), (3, 2), (2, 1)]]

def paths6 : List (List (ℕ × ℕ)) :=
  [[(6, 4), (4, 3), (3, 2), (2, 1)],
  [(5, 1), (1, 4), (6, 3), (3, 2), (2, 1)],
  [(6, 5), (5, 4), (4, 3), (3, 2), (2, 1)],
  [(4, 5), (6, 4), (4, 3), (3, 2), (2, 1)],
  [(4, 6), (5, 4), (4, 3), (3, 2), (2, 1)],
  [(4, 1), (1, 5), (6, 3), (3, 2), (2, 1)],
  [(4, 1), (1, 6), (5, 3), (3, 2), (2, 1)],
  [(4, 1), (1, 3), (4, 1), (1, 5), (6, 2), (2, 1)],
  [(4, 1), (1, 3), (4, 1), (1, 6), (5, 2), (2, 1)],
  [(4, 3), (3, 2), (2, 1), (1, 5), (6, 1)],
  [(4, 3), (3, 2), (2, 1), (1, 6), (5, 1)],
  [(3, 5), (6, 4), (4, 3), (3, 2), (2, 1)],
  [(3, 6), (5, 4), (4, 3), (3, 2), (2, 1)],
  [(3, 1), (1, 4), (3, 5), (6, 3), (3, 2), (2, 1)],
  [(3, 1), (1, 4), (3, 6), (5, 3), (3, 2), (2, 1)],
  [(3, 1), (1, 5), (3, 6), (4, 3), (3, 2), (2, 1)],
  [(3, 1), (1, 4), (3, 1), (1, 5), (6, 2), (2, 1)],
  [(3, 1), (1, 4), (3, 1), (1, 6), (5, 2), (2, 1)],
  [(3, 1), (1, 5), (3, 1), (1, 6), (4, 2), (2, 1)],
  [(2, 5), (6, 4), (4, 3), (3, 2), (2, 1)],
  [(2, 6), (5, 4), (4, 3), (3, 2), (2, 1)],
  [(2, 1), (1, 4), (2, 5), (6, 3), (3, 2), (2, 1)],
  [(2, 1), (1, 4), (2, 6), (5, 3), (3, 2), (2, 1)],
  [(2, 1), (1, 5), (2, 6), (4, 3), (3, 2), (2, 1)],
  [(1, 5), (6, 4), (4, 3), (3, 2), (2, 1)],
  [(1, 6), (5, 4), (4, 3), (3, 2), (2, 1)]]

theorem ok3 : ∀ p ∈ paths3, p.length ≤ 2 ∧ ∀ m ∈ p, m.1 ∈ Icc 1 3 ∧ m.2 ∈ Icc 1 3 ∧ m.1 ≠ m.2 := by decide +kernel
theorem ok4 : ∀ p ∈ paths4, p.length ≤ 3 ∧ ∀ m ∈ p, m.1 ∈ Icc 1 4 ∧ m.2 ∈ Icc 1 4 ∧ m.1 ≠ m.2 := by decide +kernel
theorem ok6 : ∀ p ∈ paths6, p.length ≤ 6 ∧ ∀ m ∈ p, m.1 ∈ Icc 1 6 ∧ m.2 ∈ Icc 1 6 ∧ m.1 ≠ m.2 := by decide +kernel

theorem all3 : ∀ x1 < 2, ∀ x2 < 3, ∀ x3 < 4, x1 + x2 + x3 = 3 →
    ∃ p ∈ paths3, runL p [0, x1, x2, x3] = [0, 1, 1, 1] := by decide +kernel

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
theorem all4 : ∀ x1 < 2, ∀ x2 < 3, ∀ x3 < 4, ∀ x4 < 5, x1 + x2 + x3 + x4 = 4 →
    ∃ p ∈ paths4, runL p [0, x1, x2, x3, x4] = [0, 1, 1, 1, 1] := by decide +kernel

/-- The statement that is checked for each state with `n = 6`. -/
def Good6 (L : List ℕ) : Prop :=
  L.sum = 6 → L.count 0 = 4 → ∃ p ∈ paths6, runL p (0 :: L) = [0, 1, 1, 1, 1, 1, 1]

instance (L : List ℕ) : Decidable (Good6 L) := by unfold Good6; infer_instance

set_option synthInstance.maxSize 1024 in
theorem all6 : ∀ x1 < 2, ∀ x2 < 3, ∀ x3 < 4, ∀ x4 < 5, ∀ x5 < 6, ∀ x6 < 7,
    Good6 [x1, x2, x3, x4, x5, x6] := by decide +kernel

theorem eq_toF {n : ℕ} {b : ℕ → ℕ} (hv : Valid n id b) : b = toF ((List.range (n + 1)).map b) := by
  funext x
  by_cases hx : x < n + 1
  · simp [toF, List.getD_eq_getElem?_getD, hx]
  · rw [hv.out x (by rw [mem_Icc]; omega)]
    simp [toF, List.getD_eq_getElem?_getD, hx]

theorem goal_eq_toF (n : ℕ) : goal n = toF (0 :: List.replicate n 1) := by
  funext x
  rcases x with _ | x
  · simp [goal, toF]
  · by_cases hx : x < n
    · simp [goal, toF, List.getD_eq_getElem?_getD, Nat.succ_le_of_lt hx]
    · have : ¬ x + 1 ≤ n := by omega
      simp [goal, toF, List.getD_eq_getElem?_getD, this]

theorem finish {n B : ℕ} {b : ℕ → ℕ} {P : List (List (ℕ × ℕ))} (hv : Valid n id b)
    (hP : ∀ p ∈ P, p.length ≤ B ∧ ∀ m ∈ p, m.1 ∈ Icc 1 n ∧ m.2 ∈ Icc 1 n ∧ m.1 ≠ m.2)
    (h : ∃ p ∈ P, runL p ((List.range (n + 1)).map b) = 0 :: List.replicate n 1) :
    ∃ l ≤ B, Reach n id l b (goal n) := by
  obtain ⟨p, hp, h1⟩ := h
  obtain ⟨h2, h3⟩ := hP p hp
  have h4 := reach_runL p h3 ((List.range (n + 1)).map b) (by simp)
  rw [h1, ← goal_eq_toF, ← eq_toF hv] at h4
  exact ⟨_, h2, h4⟩

theorem upper3 {b : ℕ → ℕ} (hv : Valid 3 id b) : ∃ l ≤ 2, Reach 3 id l b (goal 3) := by
  have h0 := hv.out 0 (by simp)
  have h1 := hv.cap 1 (by simp)
  have h2 := hv.cap 2 (by simp)
  have h3 := hv.cap 3 (by simp)
  have hs := hv.sum
  simp only [id_eq] at h1 h2 h3
  simp only [sum_Icc_succ_top, Icc_self, sum_singleton, Nat.reduceAdd,
    Nat.reduceLeDiff] at hs
  refine finish hv ok3 ?_
  have := all3 (b 1) (by omega) (b 2) (by omega) (b 3) (by omega) hs
  simpa [List.range_succ, h0, List.replicate] using this

theorem upper4 {b : ℕ → ℕ} (hv : Valid 4 id b) : ∃ l ≤ 3, Reach 4 id l b (goal 4) := by
  have h0 := hv.out 0 (by simp)
  have h1 := hv.cap 1 (by simp)
  have h2 := hv.cap 2 (by simp)
  have h3 := hv.cap 3 (by simp)
  have h4 := hv.cap 4 (by simp)
  have hs := hv.sum
  simp only [id_eq] at h1 h2 h3 h4
  simp only [sum_Icc_succ_top, Icc_self, sum_singleton, Nat.reduceAdd,
    Nat.reduceLeDiff] at hs
  refine finish hv ok4 ?_
  have := all4 (b 1) (by omega) (b 2) (by omega) (b 3) (by omega) (b 4) (by omega) hs
  simpa [List.range_succ, h0, List.replicate] using this

theorem upper6 {b : ℕ → ℕ} (hv : Valid 6 id b) (hk : empties 6 b = 4) :
    ∃ l ≤ 6, Reach 6 id l b (goal 6) := by
  have h0 := hv.out 0 (by simp)
  have h1 := hv.cap 1 (by simp)
  have h2 := hv.cap 2 (by simp)
  have h3 := hv.cap 3 (by simp)
  have h4 := hv.cap 4 (by simp)
  have h5 := hv.cap 5 (by simp)
  have h6 := hv.cap 6 (by simp)
  have hs := hv.sum
  rw [empties_eq] at hk
  simp only [id_eq] at h1 h2 h3 h4 h5 h6
  simp only [sum_Icc_succ_top, Icc_self, sum_singleton, Nat.reduceAdd,
    Nat.reduceLeDiff] at hs hk
  refine finish hv ok6 ?_
  have := all6 (b 1) (by omega) (b 2) (by omega) (b 3) (by omega) (b 4) (by omega) (b 5) (by omega)
    (b 6) (by omega) (by simp only [List.sum_cons, List.sum_nil]; omega) (by simp only [List.count_cons, List.count_nil, beq_iff_eq]; omega)
  simpa [List.range_succ, h0, List.replicate] using this

end Bottles
