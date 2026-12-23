import Bottles.Defs

/-!
# The lower-bound engine

We follow an arbitrary sequence of pours that starts in `b` and ends in the goal, and count
* `j`: pours of a bottle completely into a bottle that is not empty (join),
* `m`: pours of a bottle completely into an empty bottle (move),
* `t`: pours that fill a bottle that was not empty, with a rest in the source (top up).

`Inv` collects what is true after every step; `lower_bound` is its value at the goal.
-/

open Finset

namespace Bottles

/-- The bottles that are not empty. -/
def full (n : ℕ) (b : ℕ → ℕ) : Finset ℕ := {i ∈ Icc 1 n | 0 < b i}

theorem mem_full {n : ℕ} {b : ℕ → ℕ} {i : ℕ} : i ∈ full n b ↔ i ∈ Icc 1 n ∧ 0 < b i := by
  simp [full]

/-- `Z` is a set of bottles that are empty in the start `b`; `s` is the present state after `l` pours.
`U` are the bottles of `Z` that nobody has touched, `Y` those whose first pour left a rest in the source. -/
structure Inv (n : ℕ) (c b : ℕ → ℕ) (Z : Finset ℕ) (s : ℕ → ℕ) (l j m t : ℕ) (Y U : Finset ℕ) : Prop where
  cap : ∀ x ∈ Icc 1 n, s x ≤ c x
  len : empties n b + 2 * j + m + t ≤ l + empties n s
  untouched : ∀ x ∈ U, s x = 0
  cnt : #Z ≤ #U + #Y + m
  sub : Y ⊆ Z
  subU : U ⊆ Z
  disj : Disjoint U Y
  big : ∀ x ∈ Y, ∃ Q ⊆ full n b, c x + #Q ≤ j + ∑ i ∈ Q, b i ∧ #Q ≤ 1 + j + t
  clus : ∀ X ⊆ full n s, ∃ Q ⊆ full n b, ∑ i ∈ X, s i + #Q ≤ #X + j + ∑ i ∈ Q, b i ∧ #Q ≤ #X + j + t

variable {n : ℕ} {c b s : ℕ → ℕ} {Z : Finset ℕ}

theorem empties_eq (n : ℕ) (b : ℕ → ℕ) : empties n b = ∑ x ∈ Icc 1 n, if b x = 0 then 1 else 0 := by
  rw [empties, card_filter]

theorem empties_pour {i j : ℕ} (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (hij : i ≠ j) :
    empties n (pour c s i j) + (if s i = 0 then 1 else 0) + (if s j = 0 then 1 else 0)
      = empties n s + (if pour c s i j i = 0 then 1 else 0) + (if pour c s i j j = 0 then 1 else 0) := by
  rw [empties_eq, empties_eq, sum_split (Icc 1 n) (fun x => if pour c s i j x = 0 then 1 else 0) hij,
    sum_split (Icc 1 n) (fun x => if s x = 0 then 1 else 0) hij]
  have : ∑ x ∈ ((Icc 1 n).erase i).erase j, (if pour c s i j x = 0 then 1 else 0)
      = ∑ x ∈ ((Icc 1 n).erase i).erase j, (if s x = 0 then 1 else 0) := by
    refine sum_congr rfl fun x hx => ?_
    simp only [mem_erase] at hx
    rw [pour_other hx.2.1 hx.1]
  simp only [hi, hj, ite_true, this]
  omega

/-- How the statement about sets of bottles changes with a pour. `dj`, `dt` are the increments of `j`, `t`. -/
theorem clus_step {s s' : ℕ → ℕ} {i j J T dj dt : ℕ} (hij : i ≠ j) (hi : i ∈ Icc 1 n) (hj : j ∈ Icc 1 n)
    (hother : ∀ x, x ≠ i → x ≠ j → s' x = s x) (hsi : 0 < s i)
    (hsum : s' i + s' j = s i + s j)
    (hcase : (s j = 0 ∧ dj = 0 ∧ dt = 0) ∨ (0 < s j ∧ s' i = 0 ∧ dj = 1 ∧ dt = 0) ∨
      (0 < s j ∧ 0 < s' i ∧ 0 < s' j ∧ dj = 0 ∧ dt = 1))
    (h : ∀ X ⊆ full n s, ∃ Q ⊆ full n b, ∑ x ∈ X, s x + #Q ≤ #X + J + ∑ x ∈ Q, b x ∧ #Q ≤ #X + J + T) :
    ∀ X ⊆ full n s', ∃ Q ⊆ full n b,
      ∑ x ∈ X, s' x + #Q ≤ #X + (J + dj) + ∑ x ∈ Q, b x ∧ #Q ≤ #X + (J + dj) + (T + dt) := by
  intro X hX
  set R := (X.erase i).erase j with hR
  have hiR : i ∉ R := by simp [hR]
  have hjR : j ∉ R := by simp [hR]
  have hRs : ∑ x ∈ R, s' x = ∑ x ∈ R, s x := sum_congr rfl fun x hx => by
    simp only [hR, mem_erase] at hx; exact hother x hx.2.1 hx.1
  have hRfull : R ⊆ full n s := fun x hx => by
    simp only [hR, mem_erase] at hx
    have := mem_full.1 (hX hx.2.2)
    rw [hother x hx.2.1 hx.1] at this
    exact mem_full.2 this
  have hS := sum_split X s' hij
  have hC := card_split X hij
  rw [← hR, hRs] at hS
  rw [← hR] at hC
  have hposi : i ∈ X → 0 < s' i := fun h => (mem_full.1 (hX h)).2
  have hposj : j ∈ X → 0 < s' j := fun h => (mem_full.1 (hX h)).2
  have hiF : i ∈ full n s := mem_full.2 ⟨hi, hsi⟩
  have hI : insert i R ⊆ full n s := insert_subset hiF hRfull
  have sI : ∑ x ∈ insert i R, s x = s i + ∑ x ∈ R, s x := sum_insert hiR
  have cI : #(insert i R) = #R + 1 := card_insert_of_notMem hiR
  by_cases hiX : i ∈ X <;> by_cases hjX : j ∈ X <;>
    simp only [hiX, hjX, ite_true, ite_false] at hS hC
  · -- both ends of the pour are in the set
    have h1 := hposi hiX
    rcases hcase with ⟨h0, rfl, rfl⟩ | ⟨h0, h2, rfl, rfl⟩ | ⟨h0, h2, h6, rfl, rfl⟩
    · obtain ⟨Q, hQ, h3, h4⟩ := h _ hI
      exact ⟨Q, hQ, by omega, by omega⟩
    · omega
    · have hjF : j ∈ full n s := mem_full.2 ⟨hj, h0⟩
      have hjI : j ∉ insert i R := by simp [hjR, hij.symm]
      obtain ⟨Q, hQ, h3, h4⟩ := h _ (insert_subset hjF hI)
      rw [sum_insert hjI, sI, card_insert_of_notMem hjI, cI] at h3
      rw [card_insert_of_notMem hjI, cI] at h4
      exact ⟨Q, hQ, by omega, by omega⟩
  · have h1 := hposi hiX
    rcases hcase with ⟨h0, rfl, rfl⟩ | ⟨h0, h2, rfl, rfl⟩ | ⟨h0, h2, h6, rfl, rfl⟩
    · obtain ⟨Q, hQ, h3, h4⟩ := h _ hI
      exact ⟨Q, hQ, by omega, by omega⟩
    · omega
    · have hjF : j ∈ full n s := mem_full.2 ⟨hj, h0⟩
      have hjI : j ∉ insert i R := by simp [hjR, hij.symm]
      obtain ⟨Q, hQ, h3, h4⟩ := h _ (insert_subset hjF hI)
      rw [sum_insert hjI, sI, card_insert_of_notMem hjI, cI] at h3
      rw [card_insert_of_notMem hjI, cI] at h4
      exact ⟨Q, hQ, by omega, by omega⟩
  · have h1 := hposj hjX
    rcases hcase with ⟨h0, rfl, rfl⟩ | ⟨h0, h2, rfl, rfl⟩ | ⟨h0, h2, h6, rfl, rfl⟩
    · obtain ⟨Q, hQ, h3, h4⟩ := h _ hI
      exact ⟨Q, hQ, by omega, by omega⟩
    all_goals
      have hjF : j ∈ full n s := mem_full.2 ⟨hj, h0⟩
      have hjI : j ∉ insert i R := by simp [hjR, hij.symm]
      obtain ⟨Q, hQ, h3, h4⟩ := h _ (insert_subset hjF hI)
      rw [sum_insert hjI, sI, card_insert_of_notMem hjI, cI] at h3
      rw [card_insert_of_notMem hjI, cI] at h4
      exact ⟨Q, hQ, by omega, by omega⟩
  · obtain ⟨Q, hQ, h3, h4⟩ := h _ hRfull
    exact ⟨Q, hQ, by omega, by omega⟩

theorem inv_start (hb : ∀ x ∈ Icc 1 n, b x ≤ c x) (h0 : ∀ x ∈ Z, b x = 0) :
    Inv n c b Z b 0 0 0 0 ∅ Z where
  cap := hb
  len := by omega
  untouched := h0
  cnt := by simp
  sub := by simp
  subU := Subset.rfl
  disj := by simp
  big := by simp
  clus := fun X hX => ⟨X, hX, by omega, by omega⟩

theorem inv_step {l j m t p q : ℕ} {Y U : Finset ℕ} (h : Inv n c b Z s l j m t Y U)
    (hp : p ∈ Icc 1 n) (hq : q ∈ Icc 1 n) (hpq : p ≠ q) :
    ∃ j' m' t' Y' U', Inv n c b Z (pour c s p q) (l + 1) j' m' t' Y' U' := by
  have hsp : pour c s p q p = s p - min (s p) (c q - s q) := pour_src
  have hsq : pour c s p q q = s q + min (s p) (c q - s q) := pour_tgt hpq
  have hcq := h.cap q hq
  have hcp := h.cap p hp
  have hoth : ∀ x, x ≠ p → x ≠ q → pour c s p q x = s x := fun x h1 h2 => pour_other h1 h2
  have hlen := h.len
  have hcnt := h.cnt
  by_cases hd : min (s p) (c q - s q) = 0
  · -- nothing moves
    have : pour c s p q = s := by
      funext x
      by_cases h1 : x = p
      · subst h1; omega
      · by_cases h2 : x = q
        · subst h2; omega
        · exact hoth x h1 h2
    rw [this]
    exact ⟨j, m, t, Y, U, { h with len := by omega }⟩
  have hp0 : 0 < s p := by omega
  have hq0 : s q < c q := by omega
  have hE := empties_pour (c := c) (s := s) hp hq hpq
  have hsum : pour c s p q p + pour c s p q q = s p + s q := by omega
  have hcap : ∀ x ∈ Icc 1 n, pour c s p q x ≤ c x := by
    intro x hx
    by_cases h1 : x = p
    · subst h1; omega
    · by_cases h2 : x = q
      · subst h2; omega
      · rw [hoth x h1 h2]; exact h.cap x hx
  have hpU : p ∉ U := fun h1 => by have := h.untouched p h1; omega
  have hunt : ∀ U' ⊆ U, q ∉ U' → ∀ x ∈ U', pour c s p q x = 0 := by
    intro U' hU' hqU x hx
    rw [hoth x (fun h1 => hpU (h1 ▸ hU' hx)) (fun h1 => hqU (h1 ▸ hx))]
    exact h.untouched x (hU' hx)
  have hbig : ∀ dj dt, ∀ x ∈ Y, ∃ Q ⊆ full n b,
      c x + #Q ≤ (j + dj) + ∑ i ∈ Q, b i ∧ #Q ≤ 1 + (j + dj) + (t + dt) := by
    intro dj dt x hx
    obtain ⟨Q, hQ, h1, h2⟩ := h.big x hx
    exact ⟨Q, hQ, by omega, by omega⟩
  by_cases hq1 : s q = 0
  · have hclus := clus_step (b := b) (J := j) (T := t) (dj := 0) (dt := 0) hpq hp hq hoth hp0 hsum
      (Or.inl ⟨hq1, rfl, rfl⟩) h.clus
    have hq2 : pour c s p q q ≠ 0 := by omega
    by_cases hle : s p ≤ c q
    · -- move
      have hp2 : pour c s p q p = 0 := by omega
      simp only [hq1, hp2, hq2, hp0.ne', ite_true, ite_false] at hE
      have hcard : #U ≤ #(U.erase q) + 1 := by
        have := pred_card_le_card_erase (s := U) (a := q); omega
      exact ⟨j, m + 1, t, Y, U.erase q,
        { cap := hcap
          len := by omega
          untouched := hunt _ (erase_subset _ _) (by simp)
          cnt := by omega
          sub := h.sub
          subU := (erase_subset _ _).trans h.subU
          disj := h.disj.mono_left (erase_subset _ _)
          big := h.big
          clus := hclus }⟩
    · -- fill
      have hp2 : pour c s p q p ≠ 0 := by omega
      simp only [hq1, hp2, hq2, hp0.ne', ite_true, ite_false] at hE
      by_cases hqU : q ∈ U
      · have hqY : q ∉ Y := disjoint_left.1 h.disj hqU
        have hcard : #(U.erase q) + 1 = #U := card_erase_add_one hqU
        have hcard' : #(insert q Y) = #Y + 1 := card_insert_of_notMem hqY
        refine ⟨j, m, t, insert q Y, U.erase q,
          { cap := hcap
            len := by omega
            untouched := hunt _ (erase_subset _ _) (by simp)
            cnt := by omega
            sub := insert_subset (h.subU hqU) h.sub
            subU := (erase_subset _ _).trans h.subU
            disj := ?_
            big := ?_
            clus := hclus }⟩
        · rw [disjoint_insert_right]
          exact ⟨by simp, h.disj.mono_left (erase_subset _ _)⟩
        · intro x hx
          rcases mem_insert.1 hx with rfl | hx
          · obtain ⟨Q, hQ, h1, h2⟩ := h.clus {p} (by simpa [mem_full] using ⟨mem_Icc.1 hp, hp0⟩)
            simp only [sum_singleton, card_singleton] at h1 h2
            exact ⟨Q, hQ, by omega, by omega⟩
          · exact h.big x hx
      · exact ⟨j, m, t, Y, U,
          { cap := hcap
            len := by omega
            untouched := hunt _ Subset.rfl hqU
            cnt := by omega
            sub := h.sub
            subU := h.subU
            disj := h.disj
            big := h.big
            clus := hclus }⟩
  · have hqU : q ∉ U := fun h1 => hq1 (h.untouched q h1)
    have hq2 : pour c s p q q ≠ 0 := by omega
    by_cases hle : s p ≤ c q - s q
    · -- join
      have hp2 : pour c s p q p = 0 := by omega
      simp only [hq1, hp2, hq2, hp0.ne', ite_true, ite_false] at hE
      exact ⟨j + 1, m, t, Y, U,
        { cap := hcap
          len := by omega
          untouched := hunt _ Subset.rfl hqU
          cnt := by omega
          sub := h.sub
          subU := h.subU
          disj := h.disj
          big := hbig 1 0
          clus := clus_step (dj := 1) (dt := 0) hpq hp hq hoth hp0 hsum
            (Or.inr (Or.inl ⟨by omega, hp2, rfl, rfl⟩)) h.clus }⟩
    · -- top up
      have hp2 : pour c s p q p ≠ 0 := by omega
      simp only [hq1, hp2, hq2, hp0.ne', ite_false] at hE
      exact ⟨j, m, t + 1, Y, U,
        { cap := hcap
          len := by omega
          untouched := hunt _ Subset.rfl hqU
          cnt := by omega
          sub := h.sub
          subU := h.subU
          disj := h.disj
          big := hbig 0 1
          clus := clus_step (dj := 0) (dt := 1) hpq hp hq hoth hp0 hsum
            (Or.inr (Or.inr ⟨by omega, by omega, by omega, rfl, rfl⟩)) h.clus }⟩

theorem empties_goal (n : ℕ) : empties n (goal n) = 0 := by
  rw [empties, card_eq_zero, filter_eq_empty_iff]
  intro x hx
  simp [goal, hx]

theorem inv_end (hZ : Z ⊆ Icc 1 n) {l : ℕ} {s g : ℕ → ℕ} (hr : Reach n c l s g) (hg : g = goal n) :
    ∀ {l₀ j m t : ℕ} {Y U : Finset ℕ}, Inv n c b Z s l₀ j m t Y U →
    ∃ j m t : ℕ, ∃ Y ⊆ Z, empties n b + 2 * j + m + t ≤ l₀ + l ∧ #Z ≤ #Y + m ∧
      ∀ x ∈ Y, ∃ Q ⊆ full n b, c x + #Q ≤ j + ∑ i ∈ Q, b i ∧ #Q ≤ 1 + j + t := by
  induction hr with
  | refl s =>
    intro l₀ j m t Y U h
    subst hg
    have hU : U = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := h.untouched x hx
      simp only [goal, hZ (h.subU hx), ite_true] at h1
      omega
    have h1 := h.len
    have h2 := h.cnt
    rw [empties_goal] at h1
    rw [hU, card_empty] at h2
    exact ⟨j, m, t, Y, h.sub, by omega, by omega, h.big⟩
  | step hi hj hij _ ih =>
    intro l₀ j m t Y U h
    obtain ⟨j', m', t', Y', U', h'⟩ := inv_step h hi hj hij
    obtain ⟨j, m, t, Y, hY, h1, h2, h3⟩ := ih hg h'
    exact ⟨j, m, t, Y, hY, by omega, h2, h3⟩

/-- Every sequence of `l` pours from `b` to the goal gives numbers `j, m, t` and a set `Y ⊆ Z` with these properties.
Here `Z` is any set of bottles that are empty in `b`. -/
theorem lower_bound {l : ℕ} (hr : Reach n c l b (goal n)) (hZ : Z ⊆ Icc 1 n)
    (hb : ∀ x ∈ Icc 1 n, b x ≤ c x) (h0 : ∀ x ∈ Z, b x = 0) :
    ∃ j m t : ℕ, ∃ Y ⊆ Z, empties n b + 2 * j + m + t ≤ l ∧ #Z ≤ #Y + m ∧
      ∀ x ∈ Y, ∃ Q ⊆ full n b, c x + #Q ≤ j + ∑ i ∈ Q, b i ∧ #Q ≤ 1 + j + t := by
  simpa using inv_end hZ hr rfl (inv_start hb h0)

end Bottles
