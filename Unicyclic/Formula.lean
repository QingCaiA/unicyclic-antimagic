import Unicyclic.Basic

namespace LAT
open Finset
variable {U : Type} [Fintype U] [DecidableEq U] (m : ℕ) (h : U → ℕ)
    (f : Labels (Node m h))

theorem wt_tri (i : Fin 3) :
    wt (parent m h) f (tri m h i) =
      f (false, tri m h i) + f (true, tri m h i) + f (true, tri m h (i+2)) +
      (if i=0 then ∑ u, f (true, hub m h u) else 0) + ∑ j, f (true, tl m h i j) := by
  have hj : ∀ j : Fin 3, j+1 = i ↔ j = i+2 := by
    revert i
    decide
  have he : (∑ u : U, if (0 : Fin 3) = i then f (true,hub m h u) else 0) =
      (if i=0 then ∑ u, f (true, hub m h u) else 0) := by
    by_cases hi : i = 0
    · simp [hi]
    · simp [Ne.symm hi, hi]
  simp only [wt, sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, parent,
    tri, hub, tl, hl, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, hj,
    if_false, sum_const_zero, add_zero, sum_ite_eq', mem_univ, if_true]
  simp only [hub] at he
  rw [he]
  simp only [add_assoc]
  congr 1
  congr 1
  congr 1
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj'
    simp [hj']
  · simp

theorem wt_hub (u : U) :
    wt (parent m h) f (hub m h u) =
      f (false, hub m h u) + f (true, hub m h u) +
       ∑ j, ∑ b : Bool, f (true,hl m h u j b) := by
  simp only [wt, sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, parent,
    tri, hub, tl, hl, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
    if_false, sum_const_zero, zero_add, Fintype.sum_prod_type]
  congr 1
  rw [Finset.sum_eq_single u]
  · simp
  · intro v _ hv
    simp [hv]
  · simp

theorem wt_tl (i : Fin 3) (j : Fin (tc U m i)) :
    wt (parent m h) f (tl m h i j) = f (false, tl m h i j) + f (true, tl m h i j) := by
  simp [wt, sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, parent, tri, hub, tl]

theorem wt_hl (u : U) (j : Fin (h u)) (b : Bool) :
    wt (parent m h) f (hl m h u j b) = f (false, hl m h u j b) + f (true, hl m h u j b) := by
  simp [wt, sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma, parent, tri, hub, hl]
end LAT
