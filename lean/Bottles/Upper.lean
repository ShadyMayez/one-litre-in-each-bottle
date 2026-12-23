import Bottles.Families

/-!
# Upper bounds: how to reach the goal quickly
-/

open Finset

namespace Bottles

variable {n : ℕ} {c b : ℕ → ℕ}

theorem Valid.pour (hv : Valid n c b) {i j : ℕ} (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hij : i ≠ j) :
    Valid n c (pour c b i j) where
  cap x hx := by
    have h1 := hv.cap i hi
    have h2 := hv.cap j hj
    by_cases hxi : x = i
    · subst hxi; rw [pour_src]; omega
    · by_cases hxj : x = j
      · subst hxj; rw [pour_tgt hij]; omega
      · rw [pour_other hxi hxj]; exact hv.cap x hx
  out x hx := by
    have h1 : x ≠ i := by rintro rfl; exact hx hi
    have h2 : x ≠ j := by rintro rfl; exact hx hj
    rw [pour_other h1 h2]
    exact hv.out x hx
  sum := by
    have h1 := sum_split (Icc 1 n) (Bottles.pour c b i j) hij
    have h2 := sum_split (Icc 1 n) b hij
    have h3 : ∑ x ∈ ((Icc 1 n).erase i).erase j, Bottles.pour c b i j x
        = ∑ x ∈ ((Icc 1 n).erase i).erase j, b x := by
      refine sum_congr rfl fun x hx => ?_
      simp only [mem_erase] at hx
      exact pour_other hx.2.1 hx.1
    have h4 := hv.sum
    simp only [hi, hj, ite_true, h3, pour_src, pour_tgt hij] at h1 h2
    omega

/-- If a bottle is empty, another one contains at least two litres. -/
theorem exists_two (hv : Valid n c b) (hk : 0 < empties n b) : ∃ i ∈ Icc 1 n, 2 ≤ b i := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ x ∈ full n b, b x ≤ ∑ x ∈ full n b, 1 :=
    sum_le_sum fun x hx => by have := hcon x (mem_full.1 hx).1; omega
  rw [sum_full hv, ← card_eq_sum_ones] at h1
  have := card_full_add_empties n b
  omega

/-- The only valid state without empty bottles is the goal. -/
theorem eq_goal (hv : Valid n c b) (hk : empties n b = 0) : b = goal n := by
  have hpos : ∀ x ∈ Icc 1 n, 0 < b x := fun x hx => by
    rw [empties, card_eq_zero, filter_eq_empty_iff] at hk
    exact Nat.pos_of_ne_zero (hk hx)
  have h1 : ∑ x ∈ Icc 1 n, 1 = ∑ x ∈ Icc 1 n, b x := by rw [hv.sum]; simp
  have h2 := (sum_eq_sum_iff_of_le (fun x hx => hpos x hx)).1 h1
  funext x
  by_cases hx : x ∈ Icc 1 n
  · simp only [goal, hx, ite_true]; exact (h2 x hx).symm
  · simp only [goal, hx, ite_false]; exact hv.out x hx

theorem exists_empty (h : 1 < empties n b ∨ (0 < empties n b ∧ b 1 ≠ 0)) :
    ∃ z ∈ Icc 1 n, b z = 0 ∧ z ≠ 1 := by
  rcases h with h | ⟨h, h1⟩
  · obtain ⟨z, hz, hz1⟩ := exists_mem_ne h 1
    rw [mem_filter] at hz
    exact ⟨z, hz.1, hz.2, hz1⟩
  · obtain ⟨z, hz⟩ := card_pos.1 h
    rw [mem_filter] at hz
    exact ⟨z, hz.1, hz.2, fun h2 => h1 (h2 ▸ hz.2)⟩

/-- Bottle 1 is empty and `k + 1` bottles are empty: `2k + 1` pours are enough. -/
theorem upper_zero (hc1 : c 1 = 1) (hc : ∀ x ∈ Icc 1 n, 1 ≤ c x) (hn : 1 ≤ n) (k : ℕ) :
    ∀ b, Valid n c b → empties n b = k + 1 → b 1 = 0 → Reach n c (2 * k + 1) b (goal n) := by
  have h1n : 1 ∈ Icc 1 n := mem_Icc.2 ⟨le_rfl, hn⟩
  induction k with
  | zero =>
    intro b hv hk hb
    obtain ⟨i, hi, h2⟩ := exists_two hv (by omega)
    have hi1 : i ≠ 1 := by rintro rfl; omega
    have hE := empties_pour (c := c) (s := b) hi h1n hi1
    rw [pour_src, pour_tgt hi1, hb, hc1] at hE
    have h3 : empties n (pour c b i 1) = 0 := by split_ifs at hE <;> omega
    have h4 := eq_goal (hv.pour hi h1n hi1) h3
    rw [← h4]
    exact Reach.one hi h1n hi1
  | succ k ih =>
    intro b hv hk hb
    obtain ⟨i, hi, h2⟩ := exists_two hv (by omega)
    obtain ⟨z, hz, hz0, hz1⟩ := exists_empty (b := b) (n := n) (Or.inl (by omega))
    have hi1 : i ≠ 1 := by rintro rfl; omega
    have hiz : z ≠ i := by rintro rfl; omega
    have hE := empties_pour (c := c) (s := b) hi h1n hi1
    have hv' := hv.pour hi h1n hi1
    have e1 : pour c b i 1 1 = 1 := by rw [pour_tgt hi1, hb, hc1]; omega
    have e2 : pour c b i 1 z = 0 := by rw [pour_other hiz hz1, hz0]
    have e3 : pour c b i 1 i ≠ 0 := by rw [pour_src, hb, hc1]; omega
    have hE' := empties_pour (c := c) (s := pour c b i 1) h1n hz hz1.symm
    have hv'' := hv'.pour h1n hz hz1.symm
    have h5 := hc z hz
    have e4 : pour c (pour c b i 1) 1 z 1 = 0 := by rw [pour_src, e1, e2]; omega
    have e5 : pour c (pour c b i 1) 1 z z = 1 := by rw [pour_tgt hz1.symm, e1, e2]; omega
    have e6 : b i ≠ 0 := by omega
    simp only [e1, e3, e6, hb, one_ne_zero, ite_true, ite_false] at hE
    simp only [e1, e2, e4, e5, one_ne_zero, ite_true, ite_false] at hE'
    have h6 : empties n (pour c (pour c b i 1) 1 z) = k + 1 := by omega
    exact Reach.step hi h1n hi1 (Reach.step h1n hz hz1.symm (ih _ hv'' h6 e4))

/-- `2k` pours are enough if `k` bottles are empty, and `2k - 1` if bottle 1 is one of them. -/
theorem upper_a (hc1 : c 1 = 1) (hc : ∀ x ∈ Icc 1 n, 1 ≤ c x) (hn : 1 ≤ n) (hv : Valid n c b) :
    ∃ l, l + (if b 1 = 0 then 1 else 0) ≤ 2 * empties n b ∧ Reach n c l b (goal n) := by
  have h1n : 1 ∈ Icc 1 n := mem_Icc.2 ⟨le_rfl, hn⟩
  by_cases hb : b 1 = 0
  · have hk : 0 < empties n b := card_pos.2 ⟨1, mem_filter.2 ⟨h1n, hb⟩⟩
    refine ⟨_, ?_, upper_zero hc1 hc hn (empties n b - 1) b hv (by omega) hb⟩
    simp only [hb, ite_true]; omega
  · by_cases hk : empties n b = 0
    · refine ⟨0, by simp [hb], ?_⟩
      rw [← eq_goal hv hk]
      exact Reach.refl b
    · obtain ⟨z, hz, hz0, hz1⟩ := exists_empty (b := b) (n := n) (Or.inr ⟨by omega, hb⟩)
      have h1 := hv.cap 1 h1n
      have h5 := hc z hz
      have hE := empties_pour (c := c) (s := b) h1n hz hz1.symm
      have e4 : pour c b 1 z 1 = 0 := by rw [pour_src, hz0]; omega
      have e5 : pour c b 1 z z ≠ 0 := by rw [pour_tgt hz1.symm, hz0]; omega
      simp only [e4, e5, hb, hz0, ite_true, ite_false] at hE
      refine ⟨_, ?_, Reach.step h1n hz hz1.symm
        (upper_zero hc1 hc hn (empties n b - 1) _ (hv.pour h1n hz hz1.symm) (by omega) e4)⟩
      simp only [hb, ite_false]; omega

/-- Pour all bottles of `S` into bottle `T`. -/
theorem collect {T : ℕ} (hT : T ∈ Icc 1 n) (S : Finset ℕ) :
    ∀ b : ℕ → ℕ, S ⊆ Icc 1 n → T ∉ S → b T + ∑ x ∈ S, b x ≤ c T →
      Reach n c #S b (fun x => if x ∈ S then 0 else if x = T then b T + ∑ x ∈ S, b x else b x) := by
  induction S using Finset.induction_on with
  | empty =>
    intro b _ _ _
    have : (fun x => if x ∈ (∅ : Finset ℕ) then 0 else if x = T then b T + ∑ x ∈ (∅ : Finset ℕ), b x else b x)
        = b := by
      funext x
      by_cases h : x = T <;> simp [h]
    rw [this]
    exact Reach.refl b
  | insert i S hiS ih =>
    intro b hS hTS hle
    rw [sum_insert hiS] at hle
    have hi : i ∈ Icc 1 n := hS (mem_insert_self _ _)
    have hTi : i ≠ T := fun h => hTS (h ▸ mem_insert_self _ _)
    have hTS' : T ∉ S := fun h => hTS (mem_insert_of_mem h)
    have e1 : pour c b i T i = 0 := by rw [pour_src]; omega
    have e2 : pour c b i T T = b T + b i := by rw [pour_tgt hTi]; omega
    have e3 : ∑ x ∈ S, pour c b i T x = ∑ x ∈ S, b x :=
      sum_congr rfl fun x hx => pour_other (fun h => hiS (h ▸ hx)) (fun h => hTS' (h ▸ hx))
    have h := ih (pour c b i T) ((subset_insert _ _).trans hS) hTS' (by rw [e2, e3]; omega)
    rw [card_insert_of_notMem hiS]
    refine Reach.step hi hT hTi ?_
    convert h using 1
    funext x
    rw [e2, e3, sum_insert hiS]
    by_cases h1 : x = i
    · subst h1; simp [hiS, hTi, e1]
    · by_cases h2 : x ∈ S
      · simp [h2]
      · by_cases h3 : x = T
        · subst h3; simp [h1, h2]; omega
        · simp [h1, h2, h3, pour_other h1 h3]

/-- If bottle `m` is full and the bottles below it are empty, pour `m → m-1 → … → 1`. -/
theorem cascade (m : ℕ) : ∀ b : ℕ → ℕ, m + 1 ≤ n → (∀ y, 1 ≤ y → y ≤ m → b y = 0) → b (m + 1) = m + 1 →
    Reach n id m b (fun x => if 1 ≤ x ∧ x ≤ m + 1 then 1 else b x) := by
  induction m with
  | zero =>
    intro b _ _ h
    have : (fun x => if 1 ≤ x ∧ x ≤ 0 + 1 then 1 else b x) = b := by
      funext x
      split_ifs with h1
      · have : x = 0 + 1 := by omega
        rw [this, h]
      · rfl
    rw [this]
    exact Reach.refl b
  | succ m ih =>
    intro b hm h0 h
    have hne : m + 1 + 1 ≠ m + 1 := by omega
    have e0 := h0 (m + 1) (by omega) le_rfl
    have e1 : pour id b (m + 1 + 1) (m + 1) (m + 1) = m + 1 := by
      rw [pour_tgt hne, id_eq]; omega
    have e2 : pour id b (m + 1 + 1) (m + 1) (m + 1 + 1) = 1 := by
      rw [pour_src, id_eq]; omega
    have h2 := ih (pour id b (m + 1 + 1) (m + 1)) (by omega)
      (fun y h1 h2 => by rw [pour_other (by omega) (by omega)]; exact h0 y h1 (by omega)) e1
    refine Reach.step (mem_Icc.2 ⟨by omega, hm⟩) (mem_Icc.2 ⟨by omega, by omega⟩) hne ?_
    convert h2 using 1
    funext x
    by_cases h3 : 1 ≤ x ∧ x ≤ m + 1
    · rw [ite_eq_left (by omega), ite_eq_left h3]
    · rw [ite_eq_right h3]
      by_cases h4 : x = m + 1 + 1
      · rw [h4, e2, ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), pour_other h4 (by omega)]

/-- Standard capacities: `2n - k - 1` pours are enough if `k` bottles are empty. -/
theorem upper_b (hn : 2 ≤ n) (hv : Valid n id b) :
    ∃ l, l + empties n b + 1 ≤ 2 * n ∧ Reach n id l b (goal n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hT : m + 2 ∈ Icc 1 (m + 2) := mem_Icc.2 ⟨by omega, le_rfl⟩
  have hT' : m + 1 ∈ Icc 1 (m + 2) := mem_Icc.2 ⟨by omega, by omega⟩
  have hne : m + 2 ≠ m + 1 := by omega
  have hx := hv.cap _ hT'
  rw [id_eq] at hx
  set S := ((full (m + 2) b).erase (m + 2)).erase (m + 1) with hS
  have hSs : S ⊆ Icc 1 (m + 2) := fun x hx => by
    simp only [hS, mem_erase] at hx; exact (mem_full.1 hx.2.2).1
  have hsum := sum_split (full (m + 2) b) b hne
  rw [← hS, sum_full hv] at hsum
  have i1 : (if m + 2 ∈ full (m + 2) b then b (m + 2) else 0) = b (m + 2) := by
    split_ifs with h
    · rfl
    · rw [mem_full] at h; push Not at h; have := h hT; omega
  have i2 : (if m + 1 ∈ full (m + 2) b then b (m + 1) else 0) = b (m + 1) := by
    split_ifs with h
    · rfl
    · rw [mem_full] at h; push Not at h; have := h hT'; omega
  rw [i1, i2] at hsum
  have h1 := collect (c := id) hT S b hSs (by simp [hS]) (by rw [id_eq]; omega)
  have hcard : #S ≤ #(full (m + 2) b) := card_le_card fun x hx => by
    simp only [hS, mem_erase] at hx; exact hx.2.2
  have hk := card_full_add_empties (m + 2) b
  set s := (fun x => if x ∈ S then 0 else if x = m + 2 then b (m + 2) + ∑ x ∈ S, b x else b x) with hs
  have s1 : s (m + 2) = m + 2 - b (m + 1) := by
    have : m + 2 ∉ S := by simp [hS]
    simp only [hs, this, ite_true, ite_false]; omega
  have s2 : s (m + 1) = b (m + 1) := by
    have : m + 1 ∉ S := by simp [hS]
    simp only [hs, this, ite_false, hne.symm]
  have s3 : ∀ x, x ≠ m + 1 → x ≠ m + 2 → s x = 0 := fun x h3 h4 => by
    simp only [hs, h4, ite_false]
    split_ifs with h5
    · rfl
    · by_contra h6
      by_cases h7 : x ∈ Icc 1 (m + 2)
      · exact h5 (by simp only [hS, mem_erase]; exact ⟨h3, h4, mem_full.2 ⟨h7, by omega⟩⟩)
      · exact h6 (hv.out x h7)
  have e1 : pour id s (m + 2) (m + 1) (m + 1) = m + 1 := by rw [pour_tgt hne, s1, s2, id_eq]; omega
  have e2 : pour id s (m + 2) (m + 1) (m + 2) = 1 := by rw [pour_src, s1, s2, id_eq]; omega
  have h2 := cascade (n := m + 2) m (pour id s (m + 2) (m + 1)) (by omega)
    (fun y h3 h4 => by rw [pour_other (by omega) (by omega)]; exact s3 y (by omega) (by omega)) e1
  refine ⟨#S + (m + 1), by omega, h1.trans (Reach.step hT hT' hne ?_)⟩
  convert h2 using 1
  funext x
  simp only [goal, mem_Icc]
  by_cases h3 : 1 ≤ x ∧ x ≤ m + 1
  · rw [ite_eq_left (by omega), ite_eq_left h3]
  · rw [ite_eq_right h3]
    by_cases h4 : x = m + 2
    · rw [h4, e2, ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), pour_other h4 (by omega), s3 x (by omega) h4]

/-- Standard capacities, bottle 1 full: `2n - k - 2` pours are enough if `k` bottles are empty. -/
theorem upper_c (hn : 3 ≤ n) (hv : Valid n id b) (hb : b 1 = 1) :
    ∃ l, l + empties n b + 2 ≤ 2 * n ∧ Reach n id l b (goal n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hT : m + 3 ∈ Icc 1 (m + 3) := mem_Icc.2 ⟨by omega, le_rfl⟩
  have hT' : m + 2 ∈ Icc 1 (m + 3) := mem_Icc.2 ⟨by omega, by omega⟩
  have hT'' : m + 1 ∈ Icc 1 (m + 3) := mem_Icc.2 ⟨by omega, by omega⟩
  have h1n : 1 ∈ Icc 1 (m + 3) := mem_Icc.2 ⟨by omega, by omega⟩
  have hne : m + 3 ≠ 1 := by omega
  set S := ((full (m + 3) b).erase (m + 3)).erase 1 with hS
  have hSs : S ⊆ Icc 1 (m + 3) := fun x hx => by
    simp only [hS, mem_erase] at hx; exact (mem_full.1 hx.2.2).1
  have h1F : 1 ∈ full (m + 3) b := mem_full.2 ⟨h1n, by omega⟩
  have hsum := sum_split (full (m + 3) b) b hne
  have hcard := card_split (full (m + 3) b) hne
  rw [← hS, sum_full hv, ite_eq_left h1F, hb] at hsum
  rw [← hS, ite_eq_left h1F] at hcard
  have i1 : (if m + 3 ∈ full (m + 3) b then b (m + 3) else 0) = b (m + 3) := by
    split_ifs with h
    · rfl
    · rw [mem_full] at h; push Not at h; have := h hT; omega
  rw [i1] at hsum
  have h1 := collect (c := id) hT S b hSs (by simp [hS]) (by rw [id_eq]; omega)
  have hk := card_full_add_empties (m + 3) b
  set s := (fun x => if x ∈ S then 0 else if x = m + 3 then b (m + 3) + ∑ x ∈ S, b x else b x) with hs
  have s1 : s (m + 3) = m + 2 := by
    have : m + 3 ∉ S := by simp [hS]
    simp only [hs, this, ite_true, ite_false]; omega
  have s2 : s 1 = 1 := by
    have : 1 ∉ S := by simp [hS]
    simp only [hs, this, ite_false, hne.symm, hb]
  have s3 : ∀ x, x ≠ 1 → x ≠ m + 3 → s x = 0 := fun x h3 h4 => by
    simp only [hs, h4, ite_false]
    split_ifs with h5
    · rfl
    · by_contra h6
      by_cases h7 : x ∈ Icc 1 (m + 3)
      · exact h5 (by simp only [hS, mem_erase]; exact ⟨h3, h4, mem_full.2 ⟨h7, by omega⟩⟩)
      · exact h6 (hv.out x h7)
  -- bottle 1 into bottle `n - 1`
  have ne1 : 1 ≠ m + 2 := by omega
  set s' := pour id s 1 (m + 2) with hs'
  have t1 : s' 1 = 0 := by rw [hs', pour_src, s2, s3 (m + 2) (by omega) (by omega), id_eq]; omega
  have t2 : s' (m + 2) = 1 := by rw [hs', pour_tgt ne1, s2, s3 (m + 2) (by omega) (by omega), id_eq]; omega
  have t3 : s' (m + 3) = m + 2 := by rw [hs', pour_other (by omega) (by omega), s1]
  have t4 : ∀ x, x ≠ m + 2 → x ≠ m + 3 → s' x = 0 := fun x h3 h4 => by
    by_cases h5 : x = 1
    · rw [h5, t1]
    · rw [hs', pour_other h5 h3, s3 x h5 h4]
  -- bottle `n` into bottle `n - 2`
  have ne2 : m + 3 ≠ m + 1 := by omega
  have t5 := t4 (m + 1) (by omega) (by omega)
  have e1 : pour id s' (m + 3) (m + 1) (m + 1) = m + 1 := by rw [pour_tgt ne2, t3, t5, id_eq]; omega
  have e2 : pour id s' (m + 3) (m + 1) (m + 3) = 1 := by rw [pour_src, t3, t5, id_eq]; omega
  have h2 := cascade (n := m + 3) m (pour id s' (m + 3) (m + 1)) (by omega)
    (fun y h3 h4 => by rw [pour_other (by omega) (by omega)]; exact t4 y (by omega) (by omega)) e1
  refine ⟨#S + (m + 1 + 1), by omega, h1.trans (Reach.step h1n hT' ne1 (Reach.step hT hT'' ne2 ?_))⟩
  convert h2 using 1
  funext x
  simp only [goal, mem_Icc]
  by_cases h3 : 1 ≤ x ∧ x ≤ m + 1
  · rw [ite_eq_left (by omega), ite_eq_left h3]
  · rw [ite_eq_right h3]
    by_cases h4 : x = m + 3
    · rw [h4, e2, ite_eq_left (by omega)]
    · rw [pour_other h4 (by omega)]
      by_cases h5 : x = m + 2
      · rw [h5, t2, ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), t4 x h5 h4]

end Bottles
