import Bottles.Lower

/-!
# Starting states that need `a n` pours

The states work for all capacities `c` with `i ≤ c i`.
-/

open Finset

namespace Bottles

variable {n q l e : ℕ} {c b : ℕ → ℕ}

theorem card_full_add_empties (n : ℕ) (b : ℕ → ℕ) : #(full n b) + empties n b = n := by
  have h := card_filter_add_card_filter_not (s := Icc 1 n) (fun x => 0 < b x)
  have h2 : ({x ∈ Icc 1 n | ¬ 0 < b x} : Finset ℕ) = {x ∈ Icc 1 n | b x = 0} :=
    filter_congr fun x _ => by omega
  rw [h2, Nat.card_Icc] at h
  simp only [full, empties]
  omega

theorem sum_full (hv : Valid n c b) : ∑ x ∈ full n b, b x = n := by
  refine Eq.trans ?_ hv.sum
  rw [full, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> omega

/-- A set of bottles contains at most `#Q + k` litres, if `k` bottles are empty. -/
theorem sum_le_card_add (hv : Valid n c b) {Q : Finset ℕ} (hQ : Q ⊆ full n b) :
    ∑ x ∈ Q, b x ≤ #Q + empties n b := by
  have h1 := sum_sdiff (f := b) hQ
  have h2 : #(full n b \ Q) ≤ ∑ x ∈ full n b \ Q, b x := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun x hx => (mem_full.1 (mem_sdiff.1 hx).1).2
  have h3 := card_sdiff_add_card_eq_card hQ
  have h4 := card_full_add_empties n b
  have h5 := sum_full hv
  omega

theorem exists_large {Y : Finset ℕ} (hY : Y ⊆ Icc (q + 1) n) (h : 0 < #Y) : ∃ x ∈ Y, q + #Y ≤ x := by
  by_contra hcon
  push Not at hcon
  have : Y ⊆ Icc (q + 1) (q + #Y - 1) := fun x hx => by
    have h1 := hcon x hx
    have h2 := mem_Icc.1 (hY hx)
    exact mem_Icc.2 ⟨h2.1, by omega⟩
  have := card_le_card this
  rw [Nat.card_Icc] at this
  omega

/-- The numbers behind every lower bound. All bottles after bottle `q` are empty in `b`, and a set `Q` of
bottles contains at most `3 * #Q + e` litres. -/
theorem family (hqn : q ≤ n) (hc : ∀ x ∈ Icc 1 n, x ≤ c x) (hv : Valid n c b) (h0 : ∀ x, q < x → b x = 0)
    (he : ∀ Q ⊆ full n b, ∑ x ∈ Q, b x ≤ 3 * #Q + e) (hr : Reach n c l b (goal n)) :
    ∃ j m t y : ℕ, empties n b + 2 * j + m + t ≤ l ∧ n ≤ q + y + m ∧
      (y = 0 ∨ ∃ u w : ℕ, q + y + u ≤ j + w ∧ u ≤ 1 + j + t ∧ w ≤ 3 * u + e ∧ w ≤ u + empties n b) := by
  have hZ : Icc (q + 1) n ⊆ Icc 1 n := Icc_subset_Icc (by omega) le_rfl
  obtain ⟨j, m, t, Y, hY, h1, h2, h3⟩ := lower_bound (Z := Icc (q + 1) n) hr hZ hv.cap
    (fun x hx => h0 x (by have := (mem_Icc.1 hx).1; omega))
  rw [Nat.card_Icc] at h2
  refine ⟨j, m, t, #Y, h1, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos #Y with h4 | h4
  · exact Or.inl h4
  · right
    obtain ⟨x, hx, h5⟩ := exists_large hY h4
    obtain ⟨Q, hQ, h6, h7⟩ := h3 x hx
    have h8 := hc x (hZ (hY hx))
    exact ⟨#Q, ∑ i ∈ Q, b i, by omega, h7, he Q hQ, sum_le_card_add hv hQ⟩

/-- At most one bottle, number 4, contains more than 3 litres, and it contains at most 4. -/
theorem sum_le_three (h : ∀ x, b x ≤ 3 + if x = 4 then 1 else 0) (Q : Finset ℕ) :
    ∑ x ∈ Q, b x ≤ 3 * #Q + 1 := by
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq']
  split_ifs <;> omega

/-! ### The states -/

/-- `n = 3h`: the state `0,2,3,4,3,…,3,0,…,0`. -/
def st0 (h : ℕ) : ℕ → ℕ := fun x =>
  if x = 2 then 2 else if x = 4 then 4 else if 3 ≤ x ∧ x ≤ h + 1 then 3 else 0

/-- `n = 3h + 1`: the state `1,2,3,4,3,…,3,0,…,0`. -/
def st1 (h : ℕ) : ℕ → ℕ := fun x =>
  if x = 1 then 1 else if x = 2 then 2 else if x = 4 then 4 else if 3 ≤ x ∧ x ≤ h + 1 then 3 else 0

/-- `n = 3h + 2`: the state `0,2,3,…,3,0,…,0`. -/
def st2 (h : ℕ) : ℕ → ℕ := fun x => if x = 2 then 2 else if 3 ≤ x ∧ x ≤ h + 2 then 3 else 0

theorem empties_of_full {k : ℕ} {F : Finset ℕ} (h : full n b = F) (hk : #F + k = n) : empties n b = k := by
  have := card_full_add_empties n b
  rw [h] at this
  omega

theorem sum_of_full {F : Finset ℕ} (h : full n b = F) : ∑ x ∈ Icc 1 n, b x = ∑ x ∈ F, b x := by
  rw [← h, full, sum_filter]
  exact sum_congr rfl fun x _ => by split_ifs <;> omega

theorem full_st0 {h : ℕ} (hh : 3 ≤ h) : full (3 * h) (st0 h) = Icc 2 (h + 1) := by
  ext x
  simp only [mem_full, mem_Icc, st0]
  split_ifs <;> omega

theorem full_st1 {h : ℕ} (hh : 3 ≤ h) : full (3 * h + 1) (st1 h) = Icc 1 (h + 1) := by
  ext x
  simp only [mem_full, mem_Icc, st1]
  split_ifs <;> omega

theorem full_st2 (h : ℕ) : full (3 * h + 2) (st2 h) = Icc 2 (h + 2) := by
  ext x
  simp only [mem_full, mem_Icc, st2]
  split_ifs <;> omega

theorem valid_st0 {h : ℕ} (hh : 3 ≤ h) (hc : ∀ x ∈ Icc 1 (3 * h), x ≤ c x) : Valid (3 * h) c (st0 h) where
  cap x hx := by
    refine le_trans ?_ (hc x hx)
    simp only [st0]; split_ifs <;> omega
  out x hx := by
    rw [mem_Icc] at hx
    simp only [st0]; split_ifs <;> omega
  sum := by
    rw [sum_of_full (full_st0 hh)]
    have h1 : ∑ x ∈ Icc 2 (h + 1), (st0 h x + if x = 2 then 1 else 0)
        = ∑ x ∈ Icc 2 (h + 1), (3 + if x = 4 then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_Icc] at hx
      simp only [st0]; split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_const, Nat.card_Icc, smul_eq_mul,
      ite_eq_left (by rw [mem_Icc]; omega), ite_eq_left (by rw [mem_Icc]; omega)] at h1
    omega

theorem valid_st1 {h : ℕ} (hh : 3 ≤ h) (hc : ∀ x ∈ Icc 1 (3 * h + 1), x ≤ c x) :
    Valid (3 * h + 1) c (st1 h) where
  cap x hx := by
    refine le_trans ?_ (hc x hx)
    simp only [st1]; split_ifs <;> omega
  out x hx := by
    rw [mem_Icc] at hx
    simp only [st1]; split_ifs <;> omega
  sum := by
    rw [sum_of_full (full_st1 hh)]
    have h1 : ∑ x ∈ Icc 1 (h + 1), (st1 h x + ((if x = 1 then 2 else 0) + if x = 2 then 1 else 0))
        = ∑ x ∈ Icc 1 (h + 1), (3 + if x = 4 then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_Icc] at hx
      simp only [st1]; split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq', sum_const,
      Nat.card_Icc, smul_eq_mul, ite_eq_left (by rw [mem_Icc]; omega), ite_eq_left (by rw [mem_Icc]; omega),
      ite_eq_left (by rw [mem_Icc]; omega)] at h1
    omega

theorem valid_st2 (h : ℕ) (hc : ∀ x ∈ Icc 1 (3 * h + 2), x ≤ c x) : Valid (3 * h + 2) c (st2 h) where
  cap x hx := by
    refine le_trans ?_ (hc x hx)
    simp only [st2]; split_ifs <;> omega
  out x hx := by
    rw [mem_Icc] at hx
    simp only [st2]; split_ifs <;> omega
  sum := by
    rw [sum_of_full (full_st2 h)]
    have h1 : ∑ x ∈ Icc 2 (h + 2), (st2 h x + if x = 2 then 1 else 0) = ∑ x ∈ Icc 2 (h + 2), 3 := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_Icc] at hx
      simp only [st2]; split_ifs <;> omega
    rw [sum_add_distrib, sum_ite_eq', sum_const, Nat.card_Icc, smul_eq_mul,
      ite_eq_left (by rw [mem_Icc]; omega)] at h1
    omega

theorem lower_st0 {h : ℕ} (hh : 3 ≤ h) (hc : ∀ x ∈ Icc 1 (3 * h), x ≤ c x)
    (hr : Reach (3 * h) c l (st0 h) (goal (3 * h))) : 4 * h - 1 ≤ l := by
  have hk : empties (3 * h) (st0 h) = 2 * h := empties_of_full (full_st0 hh) (by rw [Nat.card_Icc]; omega)
  obtain ⟨j, m, t, y, h1, h2, h3⟩ := family (q := h + 1) (e := 1) (by omega) hc (valid_st0 hh hc)
    (fun x hx => by simp only [st0]; split_ifs <;> omega)
    (fun Q _ => sum_le_three (fun x => by simp only [st0]; split_ifs <;> omega) Q) hr
  rw [hk] at h1 h3
  rcases h3 with h3 | ⟨u, w, h3, h4, h5, h6⟩ <;> omega

theorem lower_st1 {h : ℕ} (hh : 3 ≤ h) (hc : ∀ x ∈ Icc 1 (3 * h + 1), x ≤ c x)
    (hr : Reach (3 * h + 1) c l (st1 h) (goal (3 * h + 1))) : 4 * h ≤ l := by
  have hk : empties (3 * h + 1) (st1 h) = 2 * h :=
    empties_of_full (full_st1 hh) (by rw [Nat.card_Icc]; omega)
  obtain ⟨j, m, t, y, h1, h2, h3⟩ := family (q := h + 1) (e := 1) (by omega) hc (valid_st1 hh hc)
    (fun x hx => by simp only [st1]; split_ifs <;> omega)
    (fun Q _ => sum_le_three (fun x => by simp only [st1]; split_ifs <;> omega) Q) hr
  rw [hk] at h1 h3
  rcases h3 with h3 | ⟨u, w, h3, h4, h5, h6⟩ <;> omega

theorem lower_st2 (h : ℕ) (hc : ∀ x ∈ Icc 1 (3 * h + 2), x ≤ c x)
    (hr : Reach (3 * h + 2) c l (st2 h) (goal (3 * h + 2))) : 4 * h + 1 ≤ l := by
  have hk : empties (3 * h + 2) (st2 h) = 2 * h + 1 :=
    empties_of_full (full_st2 h) (by rw [Nat.card_Icc]; omega)
  obtain ⟨j, m, t, y, h1, h2, h3⟩ := family (q := h + 2) (e := 0) (by omega) hc (valid_st2 h hc)
    (fun x hx => by simp only [st2]; split_ifs <;> omega)
    (fun Q _ => by
      rw [mul_comm, ← smul_eq_mul, add_zero]
      exact sum_le_card_nsmul Q _ 3 fun x _ => by simp only [st2]; split_ifs <;> omega) hr
  rw [hk] at h1 h3
  rcases h3 with h3 | ⟨u, w, h3, h4, h5, h6⟩ <;> omega

/-- The state with everything in bottle `n`. -/
def stTop (n : ℕ) : ℕ → ℕ := fun x => if x = n then n else 0

/-- `n = 6`: the state `1,2,3,0,0,0`. -/
def st6 : ℕ → ℕ := fun x => if x ≤ 3 then x else 0

/-- `n = 7`: the state `0,0,3,4,0,0,0`. -/
def st7 : ℕ → ℕ := fun x => if x = 3 then 3 else if x = 4 then 4 else 0

theorem valid_stTop (hn : 1 ≤ n) (hc : ∀ x ∈ Icc 1 n, x ≤ c x) : Valid n c (stTop n) where
  cap x hx := by
    refine le_trans ?_ (hc x hx)
    simp only [stTop]; split_ifs <;> omega
  out x hx := by
    rw [mem_Icc] at hx
    simp only [stTop]; split_ifs <;> omega
  sum := by
    have : n ∈ Icc 1 n := mem_Icc.2 ⟨hn, le_rfl⟩
    simp only [stTop]
    rw [sum_ite_eq', ite_eq_left this]

theorem lower_stTop (hn : 1 ≤ n) (hc : ∀ x ∈ Icc 1 n, x ≤ c x) (hr : Reach n c l (stTop n) (goal n)) :
    n - 1 ≤ l := by
  have hF : full n (stTop n) = {n} := by
    ext x
    simp only [mem_full, mem_Icc, stTop, mem_singleton]
    split_ifs <;> omega
  have hk : empties n (stTop n) = n - 1 := empties_of_full hF (by rw [card_singleton]; omega)
  obtain ⟨j, m, t, Y, _, h1, _⟩ := lower_bound (Z := ∅) hr (by simp) (valid_stTop hn hc).cap (by simp)
  omega

theorem lower_st6 (hc : ∀ x ∈ Icc 1 6, x ≤ c x) (hv : Valid 6 c st6) (hr : Reach 6 c l st6 (goal 6)) :
    6 ≤ l := by
  have hk : empties 6 st6 = 3 := by decide
  obtain ⟨j, m, t, y, h1, h2, h3⟩ := family (q := 3) (e := 1) (by omega) hc hv
    (fun x hx => by simp only [st6]; split_ifs <;> omega)
    (fun Q _ => sum_le_three (fun x => by simp only [st6]; split_ifs <;> omega) Q) hr
  rw [hk] at h1 h3
  rcases h3 with h3 | ⟨u, w, h3, h4, h5, h6⟩ <;> omega

theorem lower_st7 (hc : ∀ x ∈ Icc 1 7, x ≤ c x) (hv : Valid 7 c st7) (hr : Reach 7 c l st7 (goal 7)) :
    8 ≤ l := by
  have hk : empties 7 st7 = 5 := by decide
  obtain ⟨j, m, t, y, h1, h2, h3⟩ := family (q := 4) (e := 1) (by omega) hc hv
    (fun x hx => by simp only [st7]; split_ifs <;> omega)
    (fun Q _ => sum_le_three (fun x => by simp only [st7]; split_ifs <;> omega) Q) hr
  rw [hk] at h1 h3
  rcases h3 with h3 | ⟨u, w, h3, h4, h5, h6⟩ <;> omega

/-- For all capacities with `i ≤ c i` there is a starting state in whole litres from which
every sequence of pours to the goal has at least `a n` pours. -/
theorem exists_hard (hn : 1 ≤ n) (hc : ∀ x ∈ Icc 1 n, x ≤ c x) :
    ∃ b, Valid n c b ∧ ∀ l, Reach n c l b (goal n) → a n ≤ l := by
  have h3 : n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ (∃ h, 3 ≤ h ∧ n = 3 * h) ∨
      (∃ h, 3 ≤ h ∧ n = 3 * h + 1) ∨ ∃ h, n = 3 * h + 2 := by
    have h1 : n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2 := by omega
    rcases h1 with h1 | h1 | h1
    · by_cases h2 : 3 ≤ n / 3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h2, h1⟩)))))
      · omega
    · by_cases h2 : 3 ≤ n / 3
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, h2, h1⟩))))))
      · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, h1⟩))))))
  rcases h3 with rfl | rfl | rfl | rfl | rfl | ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨_, valid_stTop hn hc, fun l _ => by simp [a]⟩
  · exact ⟨_, valid_stTop hn hc, fun l hr => by have := lower_stTop hn hc hr; simp [a]; omega⟩
  · exact ⟨_, valid_stTop hn hc, fun l hr => by have := lower_stTop hn hc hr; simp [a]; omega⟩
  · have hv : Valid 6 c st6 :=
      { cap := fun x hx => le_trans (by simp only [st6]; split_ifs <;> omega) (hc x hx)
        out := fun x hx => by rw [mem_Icc] at hx; simp only [st6]; split_ifs <;> omega
        sum := by decide }
    exact ⟨_, hv, fun l hr => by have := lower_st6 hc hv hr; simp [a]; omega⟩
  · have hv : Valid 7 c st7 :=
      { cap := fun x hx => le_trans (by simp only [st7]; split_ifs <;> omega) (hc x hx)
        out := fun x hx => by rw [mem_Icc] at hx; simp only [st7]; split_ifs <;> omega
        sum := by decide }
    exact ⟨_, hv, fun l hr => by have := lower_st7 hc hv hr; simp [a]; omega⟩
  · refine ⟨_, valid_st0 hh hc, fun l hr => ?_⟩
    have := lower_st0 hh hc hr
    unfold a; split_ifs <;> omega
  · refine ⟨_, valid_st1 hh hc, fun l hr => ?_⟩
    have := lower_st1 hh hc hr
    unfold a; split_ifs <;> omega
  · refine ⟨_, valid_st2 h hc, fun l hr => ?_⟩
    have := lower_st2 h hc hr
    unfold a; split_ifs <;> omega

end Bottles
