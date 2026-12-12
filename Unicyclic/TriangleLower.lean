import Unicyclic.TriangleCommon

/-! A three-weight labeling fails for both families once k ≥ 3. -/

namespace LAT.Triangle

open Finset

variable {k δ : ℕ} {f : Labels (V k δ)}

/-- Complement the 2L distinct labels in the leaf pairs to obtain a lower
bound on their complements, hence an upper bound on the sum of leaf weights. -/
theorem leaf_sum_upper (h : Legal f) :
    (∑ a : Leaf k δ, wt (p k δ) f (.inr a)) ≤
      Fintype.card (Leaf k δ) * (2 * Fintype.card (V k δ) + 7) := by
  let N := 2 * Fintype.card (V k δ)
  let obj : Bool × Leaf k δ → Bool × V k δ := fun a => (a.1, .inr a.2)
  let g := f ∘ obj
  have hi : Function.Injective g := h.1.comp (by
    rintro ⟨a,b⟩ ⟨x,y⟩ he
    simpa [obj] using he)
  have hu : ∀ a, g a ≤ N := fun a => (h.2 (obj a)).2
  let r := fun a => N + 1 - g a
  have rhi : Function.Injective r := by
    intro a b he
    apply hi
    unfold r at he
    have := hu a
    have := hu b
    omega
  have rlo : ∀ a, 1 ≤ r a := by
    intro a
    unfold r
    have := hu a
    omega
  have low := sum_lower univ r rhi rlo
  have total : (∑ a, g a) + (∑ a, r a) =
      (2 * Fintype.card (Leaf k δ)) * (N + 1) := by
    have pair : ∀ a, g a + r a = N + 1 := by
      intro a
      unfold r
      have := hu a
      omega
    rw [← sum_add_distrib]
    simp [pair, Fintype.card_prod]
  have eq : (∑ a, g a) = ∑ a : Leaf k δ, wt (p k δ) f (.inr a) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [g, Function.comp_apply, obj, wt_leaf, sum_add_distrib, add_comm]
  rw [← eq]
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool] at low
  unfold N at total
  simp only [card_V, card_leaf] at low total ⊢
  nlinarith only [low, total]

private theorem base_lower (h : Legal f) (i : Fin 3) : 6 ≤ base f i := by
  have h1 := (h.2 (false, .inl i)).1
  have h2 := (h.2 (true, .inl i)).1
  have h3 := (h.2 (true, .inl (i + 2))).1
  have h12 : f (false, .inl i) ≠ f (true, .inl i) := h.1.ne (by simp)
  have h13 : f (false, .inl i) ≠ f (true, .inl (i + 2)) := h.1.ne (by simp)
  have ne : ∀ i : Fin 3, i ≠ i + 2 := by decide
  have h23 : f (true, .inl i) ≠ f (true, .inl (i + 2)) := h.1.ne (by simp [ne i])
  unfold base
  omega

/-- Two triangle vertices, all three core edges and two sets of pendant edges.
The edge between the selected vertices is represented exactly once here. -/
private noncomputable def pairObj (k δ : ℕ) (i j : Fin 3) :
    Bool ⊕ Fin 3 ⊕ Fin (count k δ i) ⊕ Fin (count k δ j) → Bool × V k δ
  | .inl a => (false, .inl (if a then i else j))
  | .inr (.inl a) => (true, .inl a)
  | .inr (.inr (.inl a)) => (true, .inr ⟨i,a⟩)
  | .inr (.inr (.inr a)) => (true, .inr ⟨j,a⟩)

private theorem pair_inj {i j : Fin 3} (hne : i ≠ j) :
    Function.Injective (pairObj k δ i j) := by
  rintro (a|a|a|a) (b|b|b|b) he <;> simp [pairObj, Sigma.mk.injEq, hne, hne.symm] at he ⊢
  · cases a <;> cases b <;> simp_all
  all_goals exact he

private theorem shared_edge (h : Legal f) {i j : Fin 3} (hne : i ≠ j) :
    (f (false, .inl i) + f (false, .inl j)) +
       (f (true, .inl 0) + f (true, .inl 1) + f (true, .inl 2)) + 1 ≤
       base f i + base f j := by
  have h0 := (h.2 (true, .inl 0)).1
  have h1 := (h.2 (true, .inl 1)).1
  have h2 := (h.2 (true, .inl 2)).1
  fin_cases i <;> fin_cases j <;> simp [base] at hne ⊢ <;> omega

theorem two_lower (h : Legal f) {i j : Fin 3} (hne : i ≠ j) :
    2 * k ^ 2 + 11 * k + 16 ≤ W f i + W f j := by
  let obj := pairObj k δ i j
  have low := sum_lower univ (f ∘ obj) (h.1.comp (pair_inj hne))
    (fun a => (h.2 (obj a)).1)
  simp only [card_univ, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin,
    Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_three,
    Function.comp_apply, obj, pairObj, if_true, Bool.false_eq_true, if_false] at low
  have hc : 2 * k + 5 ≤ 2 + (3 + (count k δ i + count k δ j)) := by
    have := (count_bounds k δ i).1
    have := (count_bounds k δ j).1
    omega
  have prod := Nat.mul_le_mul hc (Nat.add_le_add_right hc 1)
  rw [W_eq, W_eq]
  unfold arm
  nlinarith only [prod.trans low, shared_edge h hne]

/-- Necessary inequalities under the assumption of only three weights.
The selected vertices have respectively the smallest and second smallest
core weights. -/
theorem first_two (hk : 3 ≤ k) (hd : δ ≤ 1) (h : Legal f)
    (hp : Proper (p k δ) f) (hsmall : colors (p k δ) f ≤ 3) :
    ∃ i j, (∀ l, W f i ≤ W f l) ∧ i ≠ j ∧ (∀ l, l ≠ i → W f j ≤ W f l) ∧
      W f i ≤ 6*k + 14 ∧ 2*k^2 + 11*k + 16 ≤ W f i + W f j ∧
      2 * Fintype.card (V k δ) + 9 ≤ W f j ∧ ∀ a, 9 ≤ arm f i a := by
  have eq : univ.image (W f) = univ.image (wt (p k δ) f) := by
    apply eq_of_subset_of_card_le (core_subset f)
    rw [card_image_of_injective _ (core_inj hp), card_univ, Fintype.card_fin]
    exact hsmall
  have rep (a : Leaf k δ) : ∃ i, W f i = wt (p k δ) f (.inr a) := by
    have ha : wt (p k δ) f (.inr a) ∈ univ.image (W f) := by
      rw [eq]
      exact mem_image_of_mem _ (mem_univ _)
    simpa using ha
  obtain ⟨i, -, hmin⟩ := exists_min_image univ (W f) univ_nonempty
  have hn : ((univ : Finset (Fin 3)).erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ _)]
    simp
  obtain ⟨j, hj, hnext⟩ := exists_min_image _ (W f) hn
  have hpair := two_lower h (mem_erase.mp hj).1.symm
  have ci := (count_bounds k δ i).1
  have strict : (∑ _a : Leaf k δ, W f i) <
      ∑ a : Leaf k δ, wt (p k δ) f (.inr a) := by
    apply sum_lt_sum
    · intro a _
      obtain ⟨l, hl⟩ := rep a
      rw [← hl]
      exact hmin l (mem_univ _)
    · let a : Leaf k δ := ⟨i, ⟨0, by omega⟩⟩
      refine ⟨a, mem_univ _, lt_of_le_of_ne ?_ (hp (.inr a)).symm⟩
      obtain ⟨l, hl⟩ := rep a
      rw [← hl]
      exact hmin l (mem_univ _)
  rw [sum_const, card_univ, smul_eq_mul] at strict
  have cardpos : 0 < Fintype.card (Leaf k δ) := by rw [card_leaf]; omega
  have ha := (Nat.mul_lt_mul_left cardpos).mp (strict.trans_le (leaf_sum_upper h))
  rw [card_V] at ha
  have hb : 2 * Fintype.card (V k δ) + 9 ≤ W f j := by
    rw [card_V]
    nlinarith [Nat.mul_le_mul_left k hk]
  have all9 (a : Fin (count k δ i)) : 9 ≤ arm f i a := by
    obtain ⟨l, hl⟩ := rep ⟨i,a⟩
    have hli : l ≠ i := by
      rintro rfl
      exact hp (.inr ⟨l,a⟩) hl.symm
    have hjl := hnext l (mem_erase.mpr ⟨hli, mem_univ _⟩)
    rw [hl, wt_leaf] at hjl
    have hu := (h.2 (false, .inr ⟨i,a⟩)).2
    unfold arm
    omega
  exact ⟨i, j, fun l => hmin l (mem_univ _), (mem_erase.mp hj).1.symm,
    fun l e => hnext l (mem_erase.mpr ⟨e, mem_univ _⟩), by omega, hpair, hb, all9⟩

/-- Any three of the distinct pendant labels are at least 9, 10, 11
in increasing order. Subtract 8 from each and use the distinct-label bound. -/
theorem three_arms {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℕ)
    (hinj : Function.Injective v) (h9 : ∀ a, 9 ≤ v a) :
    30 ≤ ∑ a, v a := by
  let take3 : Fin 3 → Fin n := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hn⟩
  have ht : Function.Injective take3 := by
    intro a b he
    have hval : (take3 a).val = (take3 b).val := congrArg Fin.val he
    exact Fin.ext hval
  let S := univ.image take3
  have size : S.card = 3 := by
    rw [show S = univ.image take3 from rfl, card_image_of_injective _ ht]
    simp
  let g := fun a => v a - 8
  have gi : Function.Injective g := by
    intro a b he
    apply hinj
    unfold g at he
    have := h9 a
    have := h9 b
    omega
  have gp : ∀ a, 1 ≤ g a := by
    intro a
    unfold g
    have := h9 a
    omega
  have low := sum_lower S g gi gp
  rw [size] at low
  have shift : (∑ a ∈ S, g a) + 24 = ∑ a ∈ S, v a := by
    have eq : ∀ a, g a + 8 = v a := by
      intro a
      unfold g
      have := h9 a
      omega
    calc
      _ = (∑ a ∈ S, g a) + ∑ _a ∈ S, 8 := by rw [sum_const, size]; rfl
      _ = _ := by rw [← sum_add_distrib]; simp only [eq]
  have le : (∑ a ∈ S, v a) ≤ ∑ a, v a :=
    sum_le_sum_of_subset (subset_univ _)
  omega

theorem lightest_36 {f : Labels (V 3 1)} (h : Legal f) (i : Fin 3)
    (all9 : ∀ a, 9 ≤ arm f i a) : 36 ≤ W f i := by
  have hi : Function.Injective (arm f i) := by
    intro a b hab
    have eq : ((true, Sum.inr (⟨i,a⟩ : Leaf 3 1)) : Bool × V 3 1) =
        (true, Sum.inr (⟨i,b⟩ : Leaf 3 1)) := h.1 hab
    simpa using eq
  have h30 := three_arms (count_bounds 3 1 i).1 _ hi all9
  rw [W_eq]
  exact Nat.add_le_add (base_lower h i) h30

/-- The numerical chain for T(3,3,4), using the three distinct pendant
edges estimate directly, before drawing the contradiction. -/
theorem obstruction_13 {f : Labels (V 3 1)} (h : Legal f)
    (hp : Proper (p 3 1) f) (hsmall : colors (p 3 1) f ≤ 3) :
    ∃ i j, (∀ l, W f i ≤ W f l) ∧ i ≠ j ∧ (∀ l, l ≠ i → W f j ≤ W f l) ∧
      W f i ≤ 32 ∧ 67 ≤ W f i + W f j ∧ 35 ≤ W f j ∧
      (∀ a, 9 ≤ arm f i a) ∧ 36 ≤ W f i := by
  obtain ⟨i, j, hm, hn, hs, ha, hab, hb, all9⟩ :=
    first_two (by decide) (by decide) h hp hsmall
  rw [card_V] at hb
  exact ⟨i, j, hm, hn, hs, ha, hab, hb, all9, lightest_36 h i all9⟩

theorem at_least_four (hk : 3 ≤ k) (hd : δ ≤ 1) (h : Legal f)
    (hp : Proper (p k δ) f) : 4 ≤ colors (p k δ) f := by
  by_contra! hsmall
  obtain ⟨i, _, _, _, _, ha, _, _, all9⟩ :=
    first_two hk hd h hp (Nat.le_of_lt_succ hsmall)
  have ci := (count_bounds k δ i).1
  have hs : (∑ _a : Fin (count k δ i), 9) ≤ ∑ a, arm f i a :=
    sum_le_sum (fun a _ => all9 a)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  rw [W_eq] at ha
  have := base_lower h i
  omega

end LAT.Triangle
