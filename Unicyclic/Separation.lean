import Unicyclic.Family
import Unicyclic.Lift
import Unicyclic.Average

namespace LAT.Family
open Finset
noncomputable instance (priority := high) nodeEq (t : ℕ) : DecidableEq (V t) := inferInstance
set_option maxHeartbeats 1200000
variable (t c : ℕ)
noncomputable abbrev P := copies (par t) c
noncomputable abbrev X := Fin c × V t
noncomputable abbrev core (a : Fin 3) : V t := tri (m t) (h t) a
noncomputable abbrev spoke (i : Fin t) (j : Fin (qty t i)) : V t := hub (m t) (h t) ⟨i,j⟩
noncomputable def N := 2 * Fintype.card (X t c)
theorem N_eq : N t c = 2 * c * n t := by
  simp only [N, X, Fintype.card_prod, Fintype.card_fin, n, mul_assoc]

theorem sep (k : ℕ) : 2 * (D t k * N t c) < D t (k+1) * (c * (2 * m t) + 1) := by
  have hh : 2 * N t c < b t * (c * (2 * m t) + 1) := by
    rw [N_eq]
    have hu : n t ≤ (t+3) * (2 * m t) := (size_bounds t).2
    unfold b
    nlinarith [Nat.mul_le_mul_left c hu]
  rw [D_succ, mul_assoc, mul_left_comm]
  have hp : 0 < b t := by have := b_ge t; omega
  exact Nat.mul_lt_mul_of_pos_left hh (by unfold D; positivity)

variable {t c} {f : Labels (X t c)}

theorem group_high (hc : 0 < c) (hf : Legal f) (i : Fin t) :
    ∃ a : Fin c × Fin (qty t i),
      D t i.val * N t c < wt (P t c) f (a.1,spoke t i a.2) ∧
      wt (P t c) f (a.1,spoke t i a.2) ≤ D t (i.val+1) * N t c := by
  letI : NeZero c := ⟨hc.ne'⟩
  letI : NeZero (qty t i) := ⟨by have := qty_ge t i; omega⟩
  let a : Fin c × Fin (qty t i) → X t c := fun v => (v.1,spoke t i v.2)
  have hi : Function.Injective a := by
    rintro ⟨j,y⟩ ⟨l,z⟩ e
    simpa [a, spoke, hub] using e
  have hn : ∀ v w, P t c (a v) ≠ a w := by
    intro v w
    simp [a, P, copies, par, parent, hub, tri, spoke]
  have hd : ∀ v, wt (P t c) (fun _ => 1) (a v) = D t (i.val+1) := by
    intro v
    unfold a P
    rw [wt_copy]
    exact hub_terms t i v.2
  obtain ⟨v, hv, _⟩ := average hf a hi hn _ hd
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc c, terms_product] at hv
  have hb := wt_bound hf (a v) (hn v v)
  rw [hd] at hb
  refine ⟨v, ?_, hb⟩
  exact Nat.lt_of_mul_lt_mul_left ((sep t c i.val).trans_le hv)

theorem core_high (hc : 0 < c) (hf : Legal f) :
    ∃ j : Fin c, ∀ i : Fin 3, D t t * N t c < wt (P t c) f (j,core t i) := by
  letI : NeZero c := ⟨hc.ne'⟩
  have ex (j : Fin c) : ∃ i : Fin 3, ∀ k, wt (P t c) f (j,core t i) ≤ wt (P t c) f (j,core t k) := by
    obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i => wt (P t c) f (j,core t i)) univ_nonempty
    exact ⟨i, fun k => hi _ (mem_univ k)⟩
  choose idx low using ex
  let a : Fin c → X t c := fun j => (j,core t (idx j))
  have hi : Function.Injective a := fun _ _ e => (Prod.mk.inj e).1
  have hn : ∀ v w, P t c (a v) ≠ a w := by
    intro v w he
    have : v = w := (Prod.mk.inj he).1
    subst w
    have h : idx v + 1 ≠ idx v := (by decide : ∀ i : Fin 3, i + 1 ≠ i) _
    exact h (Sum.inl.inj (Prod.mk.inj he).2)
  have hd : ∀ v, wt (P t c) (fun _ => 1) (a v) = 2 * m t := by
    intro v
    unfold a P
    rw [wt_copy]
    exact tri_terms t _
  obtain ⟨v,hv,_⟩ := average hf a hi hn _ hd
  rw [Fintype.card_fin] at hv
  have hx := sep t c t
  rw [D_top] at hx
  exact ⟨v,fun i => lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left (hx.trans_le hv)) (low v i)⟩

theorem core_inj (hp : Proper (P t c) f) (j : Fin c) :
    Function.Injective (fun i => wt (P t c) f (j,core t i)) := by
  intro i k e
  by_contra ne
  have het : ∀ x y : Fin 3, x ≠ y → x+1=y ∨ y+1=x := by decide
  rcases het i k ne with h1|h1
  · subst k; exact hp (j,core t i) e
  · subst i; exact hp (j,core t k) e.symm

noncomputable def oneLeaf (t : ℕ) : V t :=
  tl (m t) (h t) 0 ⟨0, by simp only [tc, if_true]; have := room t; omega⟩

theorem leaf_low (hf : Legal f) (j : Fin c) :
    wt (P t c) f (j,oneLeaf t) ≤ D t 0 * N t c := by
  unfold P oneLeaf
  rw [wt_copy, par, wt_tl]
  change f (false,j,oneLeaf t) + f (true,j,oneLeaf t) ≤ D t 0 * N t c
  rw [show D t 0 = 2 by simp [D], two_mul]
  exact Nat.add_le_add (hf.2 _).2 (hf.2 _).2
end LAT.Family
