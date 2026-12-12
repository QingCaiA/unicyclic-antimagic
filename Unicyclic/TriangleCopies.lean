import Unicyclic.TriangleCommon

/-! Three weights on any positive number of disjoint triangles. -/

namespace LAT.Triangle

open Finset

noncomputable def cycle (i : Fin 3) : Fin 3 := i + 1

theorem cycle_unicyclic : IsUnicyclic cycle := by
  refine ⟨0, 3, by decide, rfl, ?_, ?_⟩
  · have h : ∀ i : Fin 3, cycle^[i.val] 0 = i := by decide
    intro i j he
    simpa only [h] using he
  · intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

theorem cycle_three_chromatic : ThreeChromatic cycle := by
  refine ⟨⟨id, by decide⟩, ?_⟩
  rintro ⟨u, hu⟩
  exact no_two u hu

theorem cycle_diameter : DiamLE cycle 1 := by
  have alt : ∀ a b : Fin 3, a = b ∨ cycle a = b ∨ cycle b = a := by decide
  intro x y
  rcases alt x y with h | h | h
  · exact ⟨0, 0, by decide, h⟩
  · exact ⟨1, 0, by decide, h⟩
  · exact ⟨0, 1, by decide, h.symm⟩

/-- `j.val + 1` is the one-based copy index. -/
noncomputable def copyLabel (c : ℕ) : Labels (Fin c × Fin 3)
  | (true, j, i) =>
    if i = 0 then j.val + 1
    else if i = 1 then 4 * c + 1 - 2 * (j.val + 1)
    else c + (j.val + 1)
  | (false, j, i) =>
    if i = 0 then 4 * c + 2 - 2 * (j.val + 1)
    else if i = 1 then 4 * c + (j.val + 1)
    else 5 * c + (j.val + 1)

set_option maxHeartbeats 1000000 in
theorem copy_legal (c : ℕ) : Legal (copyLabel c) := by
  constructor
  · rintro ⟨a, j, i⟩ ⟨b, l, m⟩ h
    cases a <;> cases b <;> fin_cases i <;> fin_cases m <;>
      simp [copyLabel] at h ⊢ <;> omega
  · rintro ⟨a,j,i⟩
    cases a <;> fin_cases i <;> simp [copyLabel] <;> omega

noncomputable def copyWeight (c : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then 5*c + 2 else if i = 1 then 8*c + 1 else 10*c + 1

theorem copy_weight {c : ℕ} (j : Fin c) (i : Fin 3) :
    wt (copies cycle c) (copyLabel c) (j,i) = copyWeight c i := by
  have hp : ∀ m : Fin 3, cycle m = i ↔ m = i + 2 := by
    fin_cases i <;> decide
  have hset : univ.filter (fun y => copies cycle c y = (j,i)) = {(j, i + 2)} := by
    ext ⟨l, m⟩
    simp [copies, hp]
  unfold wt
  rw [hset, sum_singleton]
  fin_cases i <;> simp [copyLabel, copyWeight] <;> omega

theorem exact_copies (c : ℕ) (hc : 0 < c) : Exact (copies cycle c) 3 := by
  constructor
  · refine ⟨copyLabel c, copy_legal c, ?_, ?_⟩
    · rintro ⟨j, i⟩
      simp only [copies, copy_weight]
      fin_cases i <;> simp [copyWeight, cycle] <;> omega
    · have hs : univ.image (wt (copies cycle c) (copyLabel c)) ⊆
          univ.image (copyWeight c) := by
        intro w hw
        obtain ⟨⟨j,i⟩, -, rfl⟩ := mem_image.mp hw
        rw [copy_weight]
        exact mem_image_of_mem _ (mem_univ _)
      exact (card_le_card hs).trans (card_image_le.trans (by simp))
  · intro f _ hp
    let j : Fin c := ⟨0, hc⟩
    let g := fun i => wt (copies cycle c) f (j,i)
    have hi : Function.Injective g := by
      have alt : ∀ a b : Fin 3, a ≠ b → cycle a = b ∨ cycle b = a := by decide
      intro a b he
      by_contra hne
      rcases alt a b hne with h | h
      · apply hp (j,a)
        change g a = g (cycle a)
        rw [h, he]
      · apply hp (j,b)
        change g b = g (cycle b)
        rw [h, he]
    have hs : univ.image g ⊆ univ.image (wt (copies cycle c) f) := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := mem_image.mp hw
      exact mem_image_of_mem _ (mem_univ (j,i))
    have h := card_le_card hs
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin] at h
    exact h

end LAT.Triangle
