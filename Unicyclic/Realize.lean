import Unicyclic.Palette
import Unicyclic.Interval

namespace LAT.Family
set_option maxHeartbeats 1400000
variable {t c : ℕ}

private theorem constant_on_kind (f : Labels (V t)) (hu : Uniform (m t) (h t) f)
    {x y : V t} (he : kind x = kind y) :
    wt (par t) f x = wt (par t) f y ∧
    wt (par t) (fun _ => 1) x = wt (par t) (fun _ => 1) y := by
  obtain ⟨_,hh,l,htl,hhl⟩ := hu
  rcases x with i | ⟨i,j⟩ | ⟨i,j⟩ | ⟨u,j,b⟩ <;>
    rcases y with k | ⟨k,r⟩ | ⟨k,r⟩ | ⟨v,r,a⟩ <;> simp only [kind, Sum.inr.injEq,
      Sum.inl.injEq, reduceCtorEq] at he <;> try contradiction
  · subst k; exact ⟨rfl,rfl⟩
  · subst k
    exact ⟨hh _ _ rfl, (hub_terms t i j).trans (hub_terms t i r).symm⟩
  · refine ⟨(htl i j).trans (htl k r).symm, ?_⟩
    exact (wt_tl (m t) (h t) (fun _ => 1) i j).trans (wt_tl (m t) (h t) (fun _ => 1) k r).symm
  · refine ⟨(htl i j).trans (hhl v r a).symm, ?_⟩
    exact (wt_tl (m t) (h t) (fun _ => 1) i j).trans (wt_hl (m t) (h t) (fun _ => 1) v r a).symm
  · refine ⟨(hhl u j b).trans (htl k r).symm, ?_⟩
    exact (wt_hl (m t) (h t) (fun _ => 1) u j b).trans (wt_tl (m t) (h t) (fun _ => 1) k r).symm
  · refine ⟨(hhl u j b).trans (hhl v r a).symm, ?_⟩
    exact (wt_hl (m t) (h t) (fun _ => 1) u j b).trans (wt_hl (m t) (h t) (fun _ => 1) v r a).symm

theorem realize (hc : 0 < c) {f : Labels (V t)} (hf : Legal f) (hu : Uniform (m t) (h t) f)
    {g : Bool × V t → Bool} (hg : Balanced (par t) g) :
    Legal (expand f g c) ∧ Proper (P t c) (expand f g c) ∧
      colors (P t c) (expand f g c) = t+4 := by
  have leg := legal_expand hf g c
  refine ⟨leg, matching hc _ leg ?_ ?_⟩
  · intro j i k e
    have ei := wt_lift (par t) hf hg j (core t i)
    have ek := wt_lift (par t) hf hg j (core t k)
    change wt (copies (par t) c) _ _ = wt (copies (par t) c) _ _ at e
    rw [e,tri_terms] at ei
    rw [tri_terms] at ek
    apply hu.1
    apply Nat.eq_of_mul_eq_mul_left hc
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (ei.symm.trans ek)
  · rintro ⟨j,x⟩ ⟨k,y⟩ e
    obtain ⟨ew,ed⟩ := constant_on_kind f hu (x := x) (y := y) e
    have ex := wt_lift (par t) hf hg j x
    have ey := wt_lift (par t) hf hg k y
    rw [ew,ed] at ex
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel (ex.trans ey.symm))

theorem all_copies (t : ℕ) :
    ∃ f : Labels (V t), ∃ g : Bool × V t → Bool,
      Legal f ∧ Uniform (m t) (h t) f ∧ Balanced (par t) g ∧
      ∀ c : ℕ, 0 < c → Legal (expand f g c) ∧ Proper (P t c) (expand f g c) ∧
        colors (P t c) (expand f g c) = t+4 := by
  obtain ⟨f,hf,hu,g,hg⟩ := interval_upper t
  exact ⟨f,g,hf,hu,hg,fun _ hc => realize hc hf hu hg⟩

theorem exact (t c : ℕ) (hc : 0 < c) : Exact (P t c) (t+4) := by
  obtain ⟨f,g,_,_,_,e⟩ := all_copies t
  obtain ⟨hl,hp,hv⟩ := e c hc
  exact ⟨⟨expand f g c, hl,hp,hv.le⟩, lower hc⟩
end LAT.Family
