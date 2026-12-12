import Unicyclic.Separation
namespace LAT.Family
open Finset

noncomputable abbrev Class (t : ℕ) := Unit ⊕ Fin t ⊕ Fin 3

noncomputable def kind {t : ℕ} : V t → Class t
  | .inl i => .inr (.inr i)
  | .inr (.inl u) => .inr (.inl u.1)
  | .inr (.inr _) => .inl ()

theorem kind_ne {t : ℕ} (x : V t) : kind x ≠ kind (par t x) := by
  rcases x with i | u | ⟨i,j⟩ | ⟨u,j,b⟩
  · have : i ≠ i+1 := (by decide : ∀ i : Fin 3, i ≠ i+1) _
    simpa [kind, par, parent, tri] using this
  all_goals simp [kind, par, parent, tri, hub]

variable {t c : ℕ}

theorem class_count (t : ℕ) : Fintype.card (Class t) = t+4 := by
  simp [Class]
  omega

noncomputable def pick (l : ℕ) (a : Fin t → ℕ) (r : Fin 3 → ℕ) : Class t → ℕ
  | .inl _ => l
  | .inr (.inl i) => a i
  | .inr (.inr i) => r i

theorem pick_inj (c l : ℕ) (a : Fin t → ℕ) (r : Fin 3 → ℕ)
    (hl : l ≤ D t 0 * N t c)
    (ha : ∀ i : Fin t, D t i.val * N t c < a i ∧ a i ≤ D t (i.val+1) * N t c)
    (hr : ∀ i, D t t * N t c < r i)
    (hi : Function.Injective r) :
    Function.Injective (pick l a r) := by
  have le {x y} (h : x ≤ y) := Nat.mul_le_mul_right (N t c) (D_mono t h)
  have la (i) := lt_of_le_of_lt (hl.trans (le (Nat.zero_le _))) (ha i).1
  have lr (i) := lt_of_le_of_lt (hl.trans (le (Nat.zero_le _))) (hr i)
  have ar (i : Fin t) (j) := lt_of_le_of_lt ((ha i).2.trans (le i.isLt)) (hr j)
  have aa : StrictMono a := by
    intro i j hij
    exact lt_of_le_of_lt ((ha i).2.trans (le (show i.val+1 ≤ j.val from hij))) (ha j).1
  rintro (⟨⟩ | i | i) (⟨⟩ | j | j) e
  · rfl
  · exact ((la j).ne e).elim
  · exact ((lr j).ne e).elim
  · exact ((la i).ne' e).elim
  · rw [aa.injective (show a i = a j from e)]
  · exact ((ar i j).ne e).elim
  · exact ((lr i).ne' e).elim
  · exact ((ar j i).ne' e).elim
  · rw [hi (show r i = r j from e)]

set_option maxHeartbeats 1000000

/-- One representative of each role has a weight distinct from every
other representative, even if properness is only imposed on triangles. -/
theorem representatives (hc : 0 < c) (f : Labels (X t c)) (hf : Legal f)
    (hinj : ∀ j, Function.Injective (fun i => wt (P t c) f (j,core t i))) :
    ∃ rep : Class t → X t c, (∀ z, kind (rep z).2 = z) ∧
        Function.Injective (fun z => wt (P t c) f (rep z)) := by
  let j : Fin c := ⟨0,hc⟩
  choose a ha using group_high hc hf
  obtain ⟨k,hk⟩ := core_high hc hf
  let rep : Class t → X t c := Sum.elim (fun _ => (j,oneLeaf t))
      (Sum.elim (fun i => ((a i).1,spoke t i (a i).2)) (fun i => (k,core t i)))
  refine ⟨rep, ?_, ?_⟩
  · rintro (⟨⟩|i|i) <;> rfl
  · have ee : (fun z => wt (P t c) f (rep z)) =
        pick (wt (P t c) f (j,oneLeaf t))
          (fun i => wt (P t c) f ((a i).1,spoke t i (a i).2))
          (fun i => wt (P t c) f (k,core t i)) := by
      funext z
      rcases z with ⟨⟩|i|i <;> rfl
    rw [ee]
    exact pick_inj c _ _ _ (leaf_low hf j) ha hk (hinj k)

theorem lower (hc : 0 < c) (f : Labels (X t c)) (hf : Legal f) (hp : Proper (P t c) f) :
    t+4 ≤ colors (P t c) f := by
  obtain ⟨rep,_,hin⟩ := representatives hc f hf (core_inj hp)
  have hs : (univ.image (fun z => wt (P t c) f (rep z))) ⊆ univ.image (wt (P t c) f) := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_univ _)
  have e := card_le_card hs
  rwa [card_image_of_injective _ hin, card_univ, class_count] at e

theorem matching (hc : 0 < c) (f : Labels (X t c)) (hf : Legal f)
    (hinj : ∀ j, Function.Injective (fun i => wt (P t c) f (j,core t i)))
    (hsame : ∀ v w : X t c, kind v.2 = kind w.2 → wt (P t c) f v = wt (P t c) f w) :
    Proper (P t c) f ∧ colors (P t c) f = t+4 := by
  obtain ⟨rep,hr,hin⟩ := representatives hc f hf hinj
  have eq (v : X t c) := hsame v (rep (kind v.2)) (hr _).symm
  constructor
  · intro x hx
    rw [eq x, eq (P t c x)] at hx
    exact kind_ne x.2 (hin hx)
  · have e : univ.image (wt (P t c) f) = univ.image (fun z => wt (P t c) f (rep z)) := by
      ext a
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨v,rfl⟩
        exact ⟨_,(eq v).symm⟩
      · rintro ⟨z,rfl⟩
        exact ⟨rep z,rfl⟩
    rw [colors, e, card_image_of_injective _ hin, card_univ, class_count]

end LAT.Family
