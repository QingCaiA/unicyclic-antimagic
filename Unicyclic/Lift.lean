import Unicyclic.Basic

namespace LAT
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {c : ℕ}

noncomputable def slice (F : Labels (Fin c × V)) (j : Fin c) : Labels V :=
  fun a => F (a.1,j,a.2)

theorem wt_copy (p : V → V) (F : Labels (Fin c × V)) (j : Fin c) (x : V) :
    wt (copies p c) F (j,x) = wt p (slice F j) x := by
  simp only [wt, sum_filter, Fintype.sum_prod_type, copies, slice, Prod.mk.injEq]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

noncomputable def expand (f : Labels V) (g : Bool × V → Bool) (c : ℕ) : Labels (Fin c × V)
  | (b, j, x) => (f (b,x) - 1) * c + if g (b,x) then j.val + 1 else c - j.val

omit [DecidableEq V] in
theorem legal_expand {f : Labels V} (hf : Legal f) (g : Bool × V → Bool) (c : ℕ) :
    Legal (expand f g c) := by
  have bounds (b : Bool) (i : Fin c) (x : V) :
      (f (b,x) - 1) * c < expand f g c (b,i,x) ∧ expand f g c (b,i,x) ≤ f (b,x) * c := by
    have aux : (f (b,x) - 1) * c + c = f (b,x) * c := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (hf.2 _).1]
    simp only [expand]
    split <;> omega
  constructor
  · rintro ⟨b,i,x⟩ ⟨a,j,y⟩ he
    have eq : f (b,x) = f (a,y) := by
      have hi := bounds b i x
      have hj := bounds a j y
      rcases lt_trichotomy (f (b,x)) (f (a,y)) with h|h|h
      · have := Nat.mul_le_mul_right c (show f (b,x) ≤ f (a,y)-1 by omega)
        omega
      · exact h
      · have := Nat.mul_le_mul_right c (show f (a,y) ≤ f (b,x)-1 by omega)
        omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (hf.1 eq)
    simp only [expand] at he
    have : i = j := by
      apply Fin.ext
      split at he <;> omega
    subst j
    rfl
  · rintro ⟨b,i,x⟩
    have h := bounds b i x
    refine ⟨by omega, h.2.trans ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin]
    calc
      _ ≤ 2 * Fintype.card V * c := Nat.mul_le_mul_right _ (hf.2 _).2
      _ = _ := by ring

theorem wt_add (p : V → V) (a b : Labels V) (x : V) :
    wt p (fun z => a z + b z) x = wt p a x + wt p b x := by
  simp only [wt, sum_add_distrib]
  omega

theorem wt_mul (p : V → V) (a : Labels V) (k : ℕ) (x : V) :
    wt p (fun z => k * a z) x = k * wt p a x := by
  simp only [wt, mul_add, Finset.mul_sum]

theorem wt_lift (p : V → V) {f : Labels V} (hf : Legal f) {g : Bool × V → Bool}
    (hg : Balanced p g) (j : Fin c) (x : V) :
    2 * wt (copies p c) (expand f g c) (j,x) + (c-1) * wt p (fun _ => 1) x =
    2 * (c * wt p f x) := by
  let a : Labels V := fun z => if g z then 1 else 0
  let o : Labels V := fun _ => 1
  let F := slice (expand f g c) j
  have e : (fun z => F z + ((c-1) * a z + j.val * o z)) =
      fun z => c * f z + (2*j.val) * a z := by
    funext ⟨b,v⟩
    dsimp only [F, slice, expand, a, o]
    have eq : c * f (b,v) = (f (b,v)-1) * c + c := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (hf.2 _).1, mul_comm]
    split <;> simp only [mul_one, mul_zero] <;> omega
  have he := congrArg (fun l => wt p l x) e
  dsimp only at he
  rw [wt_add, wt_add, wt_mul, wt_mul, wt_add, wt_mul, wt_mul] at he
  have h : 2 * wt p a x = wt p o x := hg x
  rw [wt_copy]
  change 2 * wt p F x + (c - 1) * wt p o x = _
  rw [← h] at he ⊢
  linarith
end LAT
