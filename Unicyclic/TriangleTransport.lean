import Unicyclic.Basic

/-! Labeling certificates transport under any bijection that intertwines the
two parent maps. In particular, the choice of leaf index type is immaterial. -/

namespace LAT.Triangle

open Finset

variable {U Z : Type} [Fintype U] [DecidableEq U] [Fintype Z] [DecidableEq Z]
variable {q : U → U} {r : Z → Z}

theorem pull_certificate (e : U ≃ Z) (he : ∀ u, e (q u) = r (e u))
    {g : Labels Z} (hl : Legal g) (hp : Proper r g) :
    ∃ f : Labels U, Legal f ∧ Proper q f ∧ colors q f = colors r g := by
  let f : Labels U := fun x => g (x.1, e x.2)
  have hw : ∀ u, wt q f u = wt r g (e u) := by
    intro u
    unfold wt
    rw [sum_filter, sum_filter]
    refine congrArg (fun n => f (false,u) + f (true,u) + n) ?_
    apply Fintype.sum_equiv e
    intro a
    simp [← he, f]
  refine ⟨f, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨b,x⟩ ⟨d,y⟩ h
    have h' : (b,e x) = (d,e y) := hl.1 h
    simpa using h'
  · intro a
    rw [Fintype.card_congr e]
    exact hl.2 (a.1,e a.2)
  · intro u
    rw [hw, hw, he]
    exact hp _
  · unfold colors
    apply congrArg Finset.card
    ext n
    simp only [mem_image, mem_univ, true_and, hw]
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨e u, hu⟩
    · rintro ⟨z,hz⟩
      exact ⟨e.symm z, by simpa using hz⟩

theorem exact_relabel (e : U ≃ Z) (he : ∀ u, e (q u) = r (e u))
    {s : ℕ} (hex : Exact r s) : Exact q s := by
  constructor
  · obtain ⟨g, hl, hp, hc⟩ := hex.1
    obtain ⟨f, hf, hq, eq⟩ := pull_certificate e he hl hp
    exact ⟨f, hf, hq, eq.trans_le hc⟩
  · intro f hf hq
    have hs : ∀ z, e.symm (r z) = q (e.symm z) := by
      intro z
      apply e.injective
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
    obtain ⟨g, hl, hp, eq⟩ := pull_certificate e.symm hs hf hq
    exact (hex.2 g hl hp).trans_eq eq

end LAT.Triangle
