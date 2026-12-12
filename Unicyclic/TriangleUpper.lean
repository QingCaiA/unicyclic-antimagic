import Unicyclic.TriangleCommon

/-! The four-weight labeling for both families. -/

namespace LAT.Triangle

open Finset

variable {k δ : ℕ}

private noncomputable def coreLabel (b : Bool) (i : Fin 3) : ℕ :=
  if b then (if i = 0 then 4 else if i = 1 then 6 else 5) else 1 + i.val

/-- Zero-based index of a pendant edge in parent order. -/
noncomputable def index (a : Leaf k δ) : ℕ := a.1.val * k + a.2.val

private theorem index_lt (a : Leaf k δ) : index a < 3 * k + δ := by
  obtain ⟨i, j⟩ := a
  have hj := j.isLt
  fin_cases i <;> simp [index, count] at hj ⊢ <;> omega

private theorem index_inj : Function.Injective (index (k := k) (δ := δ)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have ha := a.isLt
  have hb := b.isLt
  have hij : i = j := by
    fin_cases i <;> fin_cases j <;> simp [index, count] at ha hb he ⊢ <;> omega
  subst j
  have hab : a = b := Fin.ext (Nat.add_left_cancel he)
  rw [hab]

noncomputable def four (k δ : ℕ) : Labels (V k δ)
  | (b, .inl i) => coreLabel b i
  | (b, .inr a) => if b then 7 + index a else 2 * Fintype.card (V k δ) - index a

theorem legal_four (k δ : ℕ) : Legal (four k δ) := by
  have hb : ∀ b i, 1 ≤ coreLabel b i ∧ coreLabel b i ≤ 6 := by decide
  have hroot : ∀ b i b' i', coreLabel b i = coreLabel b' i' → b = b' ∧ i = i' := by
    decide
  constructor
  · rintro ⟨b, i | a⟩ ⟨c, j | d⟩ he
    · obtain ⟨rfl, rfl⟩ := hroot b i c j he
      rfl
    · have := (hb b i).2
      have := index_lt d
      cases c <;> simp only [four, card_V, if_true, Bool.false_eq_true, if_false] at he <;> omega
    · have := (hb c j).2
      have := index_lt a
      cases b <;> simp only [four, card_V, if_true, Bool.false_eq_true, if_false] at he <;> omega
    · have := index_lt a
      have := index_lt d
      cases b <;> cases c <;>
        simp only [four, card_V, if_true, Bool.false_eq_true, if_false] at he
      all_goals first | omega | rw [index_inj (show index a = index d by omega)]
  · rintro ⟨b, i | a⟩
    · have := hb b i
      rw [four, card_V]
      omega
    · have := index_lt a
      rw [four, card_V]
      split <;> omega

theorem four_leaf (a : Leaf k δ) :
    wt (p k δ) (four k δ) (.inr a) = 2 * Fintype.card (V k δ) + 7 := by
  have := index_lt a
  simp only [wt_leaf, four, card_V, if_true, Bool.false_eq_true, if_false]
  omega

/-- A doubled formula makes the sum of consecutive edge labels integral
without any division in the proof. -/
theorem four_weight (i : Fin 3) :
    2 * W (four k δ) i = 2 * base (four k δ) i +
      count k δ i * (13 + 2 * i.val * k + count k δ i) := by
  rw [W_eq]
  have hsum (n : ℕ) : 2 * (∑ j : Fin n, j.val) + n = n ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j), mul_comm, sum_range_id_mul_two]
    cases n <;> simp
    ring
  have he : ∀ j, arm (four k δ) i j = (7 + i.val * k) + j.val := by
    intro j
    simp [arm, four, index, add_assoc]
  simp only [he, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  nlinarith only [hsum (count k δ i)]

theorem four_order (hk : 3 ≤ k) (hd : δ ≤ 1) :
    2 * Fintype.card (V k δ) + 7 < W (four k δ) 0 ∧
    W (four k δ) 0 < W (four k δ) 1 ∧ W (four k δ) 1 < W (four k δ) 2 := by
  have hx := four_weight (k := k) (δ := δ) 0
  have hy := four_weight (k := k) (δ := δ) 1
  have hz := four_weight (k := k) (δ := δ) 2
  have bx : base (four k δ) 0 = 10 := rfl
  have by' : base (four k δ) 1 = 12 := rfl
  have bz : base (four k δ) 2 = 14 := rfl
  rw [bx] at hx
  rw [by'] at hy
  rw [bz] at hz
  simp [count] at hx hy hz
  rw [card_V]
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem four_certificate (hk : 3 ≤ k) (hd : δ ≤ 1) :
    Legal (four k δ) ∧ Proper (p k δ) (four k δ) ∧ colors (p k δ) (four k δ) ≤ 4 := by
  obtain ⟨hx, hy, hz⟩ := four_order hk hd
  refine ⟨legal_four k δ, proper_of_core _ ?_ ?_, ?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | simp at he; omega
  · intro a
    rw [four_leaf]
    rw [card_V] at hx ⊢
    generalize a.1 = i
    fin_cases i <;> simp <;> omega
  · let S := insert (2 * Fintype.card (V k δ) + 7) (univ.image (W (four k δ)))
    have hs : univ.image (wt (p k δ) (four k δ)) ⊆ S := by
      intro w hw
      obtain ⟨i | a, -, rfl⟩ := mem_image.mp hw
      · exact mem_insert_of_mem (mem_image_of_mem (W (four k δ)) (mem_univ i))
      · rw [four_leaf]
        exact mem_insert_self _ _
    exact (card_le_card hs).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (card_image_le.trans (by simp)) 1))

end LAT.Triangle
