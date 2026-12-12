import Unicyclic.Basic
namespace LAT
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
noncomputable def terms (p : V → V) (v : V) : Finset (Bool × V) :=
  insert (false, v) (insert (true, v)
    ((univ.filter (fun y => p y = v)).image (fun y => (true,y))))

theorem wt_terms (p : V → V) (f : Labels V) (v : V) (hne : p v ≠ v) :
    wt p f v = ∑ a ∈ terms p v, f a := by
  unfold terms wt
  rw [sum_insert (by simp), sum_insert (by simp [hne])]
  rw [sum_image (by intro x _ y _ h; exact (Prod.mk.inj h).2)]
  simp only [add_assoc]

theorem terms_card (p : V → V) (v : V) (hne : p v ≠ v) :
    (terms p v).card = wt p (fun _ => 1) v := by
  rw [wt_terms p _ v hne]
  simp

theorem wt_bound {p : V → V} {f : Labels V} (hf : Legal f) (v : V) (hne : p v ≠ v) :
    wt p f v ≤ wt p (fun _ => 1) v * (2 * Fintype.card V) := by
  rw [wt_terms p _ v hne, ← terms_card p v hne]
  exact sum_le_card_nsmul _ _ _ fun a _ => (hf.2 a).2

theorem disj_terms {p : V → V} {x y : V} (ne : x ≠ y) (h : p x ≠ y) (h' : p y ≠ x) :
    Disjoint (terms p x) (terms p y) := by
  apply disjoint_left.mpr
  rintro ⟨b,z⟩
  cases b <;> simp [terms] <;> aesop

/-- The maximum of an independent block is at least the mean of its
distinct positive label terms. No properness assumption is needed. -/
theorem average {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {p : V → V} {f : Labels V} (hf : Legal f) (a : I → V)
    (hi : Function.Injective a) (hn : ∀ i j, p (a i) ≠ a j)
    (d : ℕ) (hd : ∀ i, wt p (fun _ => 1) (a i) = d) :
    ∃ i, d * (Fintype.card I * d + 1) ≤ 2 * wt p f (a i) ∧
      ∀ j, wt p f (a j) ≤ wt p f (a i) := by
  have dis : (univ : Finset I).toSet.PairwiseDisjoint (fun i => terms p (a i)) := by
    intro i _ j _ hij
    exact disj_terms (hi.ne hij) (hn i j) (hn j i)
  let S := univ.biUnion (fun i => terms p (a i))
  have card : S.card = Fintype.card I * d := by
    rw [show S = _ from rfl, card_biUnion dis]
    simp only [terms_card p (a _) (hn _ _), hd, sum_const, card_univ, smul_eq_mul]
  obtain ⟨i, _, hi'⟩ := exists_max_image (univ : Finset I) (fun i => wt p f (a i)) univ_nonempty
  refine ⟨i, ?_, fun j => hi' j (mem_univ _)⟩
  have e : ∑ z ∈ S, f z ≤ Fintype.card I * wt p f (a i) := by
    unfold S
    rw [sum_biUnion dis]
    have hh : ∀ j, (∑ z ∈ terms p (a j), f z) ≤ wt p f (a i) :=
      fun j => by rw [← wt_terms p f (a j) (hn j j)]; exact hi' _ (mem_univ _)
    simpa using sum_le_sum (s := (univ : Finset I)) (fun j _ => hh j)
  have h := sum_lower S f hf.1 (fun a => (hf.2 a).1)
  rw [card] at h
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := I))
  linarith

omit [DecidableEq V] in
theorem Legal.exhausts {f : Labels V} (hf : Legal f) :
    (univ.image f) = Icc 1 (2 * Fintype.card V) := by
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact mem_Icc.mpr (hf.2 x)
  · rw [card_image_of_injective _ hf.1]
    simp [Fintype.card_prod]
end LAT
