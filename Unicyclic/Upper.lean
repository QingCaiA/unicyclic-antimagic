import Unicyclic.Formula
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A balanced labeling of one component

All paired pendant edges at the hubs share a single block. Pairing across
the entire block gives a constant pair sum even between different groups.
Reflecting the edge block gives distinct vertex labels. Only the three
triangle labels need to be reordered.
-/

namespace LAT

noncomputable section
namespace Upper

open Fintype

/-! Number the two sides of each pendant pair from opposite ends of a block.
    All remaining edges occupy the next block. -/
private noncomputable def code {X Y : Type} [Fintype X] [Fintype Y] : X ⊕ (Y × Bool) → ℕ
  | .inl x => 2 * card Y + (equivFin X x).val + 1
  | .inr (y, false) => (equivFin Y y).val + 1
  | .inr (y, true) => 2 * card Y - (equivFin Y y).val

private theorem code_inj {X Y : Type} [Fintype X] [Fintype Y] :
    Function.Injective (code (X := X) (Y := Y)) := by
  rintro (x | ⟨y, _ | _⟩) (x' | ⟨y', _ | _⟩) he <;>
    simp only [code, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true] at he ⊢ <;>
    try omega
  · apply (equivFin X).injective
    apply Fin.ext
    omega
  all_goals
    apply (equivFin Y).injective
    apply Fin.ext
    omega

private theorem code_bounds {X Y : Type} [Fintype X] [Fintype Y]
    (a : X ⊕ (Y × Bool)) : 1 ≤ code a ∧ code a ≤ card (X ⊕ (Y × Bool)) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  rcases a with x | ⟨y, _ | _⟩ <;> simp only [code] <;> omega

private theorem code_pair {X Y : Type} [Fintype X] [Fintype Y] (y : Y) :
    (∑ b : Bool, code (X := X) (.inr (y, b))) = 2 * card Y + 1 := by
  rw [Fintype.sum_bool]
  simp only [code]
  omega

private theorem count_initial {a b : ℕ} (h : a ≤ b) :
    (∑ j : Fin b, if j.val < a then 1 else 0 : ℕ) = a := by
  rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype]
  exact Fintype.card_fin_lt_of_le h

variable {U : Type} [Fintype U] (m : ℕ) (h : U → ℕ)

private noncomputable abbrev Other (U : Type) [Fintype U] (m : ℕ) :=
  Fin 3 ⊕ U ⊕ (Σ i : Fin 3, Fin (tc U m i))
private noncomputable abbrev Pairs (h : U → ℕ) := Σ u : U, Fin (h u)

/-- Partition the oriented edges into ordinary edges and hub pendant pairs. -/
private noncomputable def pack : Node m h ≃ Other U m ⊕ (Pairs h × Bool) where
  toFun
    | .inl i => .inl (.inl i)
    | .inr (.inl u) => .inl (.inr (.inl u))
    | .inr (.inr (.inl x)) => .inl (.inr (.inr x))
    | .inr (.inr (.inr ⟨u,j,b⟩)) => .inr (⟨u,j⟩, b)
  invFun
    | .inl (.inl i) => tri m h i
    | .inl (.inr (.inl u)) => hub m h u
    | .inl (.inr (.inr ⟨i,j⟩)) => tl m h i j
    | .inr (⟨u,j⟩, b) => hl m h u j b
  left_inv := by rintro (i | u | ⟨i,j⟩ | ⟨u,j,b⟩) <;> rfl
  right_inv := by rintro ((i | u | ⟨i,j⟩) | ⟨⟨u,j⟩,b⟩) <;> rfl

private noncomputable def edge (v : Node m h) : ℕ := code (pack m h v)
private theorem edge_inj : Function.Injective (edge m h) :=
  code_inj.comp (pack m h).injective
private theorem edge_bounds (v : Node m h) :
    1 ≤ edge m h v ∧ edge m h v ≤ card (Node m h) := by
  rw [card_congr (pack m h)]
  exact code_bounds _

private theorem edge_pair (u : U) (j : Fin (h u)) :
    (∑ b : Bool, edge m h (hl m h u j b)) = 2 * card (Pairs h) + 1 :=
  code_pair (X := Other U m) (Y := Pairs h) ⟨u, j⟩

/-- Vertices occupy the reflected block. At the triangle we may permute
    these three labels without changing any incident edge sum. -/
private noncomputable def reflected (v : Node m h) : ℕ := 2 * card (Node m h) + 1 - edge m h v

private theorem refl_pair (v : Node m h) :
    reflected m h v + edge m h v = 2 * card (Node m h) + 1 := by
  have := edge_bounds m h v
  unfold reflected
  omega

private theorem reflected_inj : Function.Injective (reflected m h) := by
  intro u v e
  have := refl_pair m h u
  have := refl_pair m h v
  apply edge_inj m h
  omega

private noncomputable def relabel (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Node m h) :=
  Equiv.sumCongr σ (Equiv.refl _)

private noncomputable def label (σ : Equiv.Perm (Fin 3)) : Labels (Node m h)
  | (false, v) => reflected m h (relabel m h σ v)
  | (true, v) => edge m h v

private theorem legal (σ : Equiv.Perm (Fin 3)) : Legal (label m h σ) := by
  have hb : ∀ v, card (Node m h) < reflected m h v ∧
                   reflected m h v ≤ 2 * card (Node m h) := by
    intro v
    have := edge_bounds m h v
    have := refl_pair m h v
    omega
  constructor
  · rintro ⟨_ | _, u⟩ ⟨_ | _, v⟩ e <;> simp only [label] at e
    · exact congrArg (Prod.mk false) ((relabel m h σ).injective (reflected_inj m h e))
    · exact False.elim ((lt_of_le_of_lt (edge_bounds m h v).2 (hb _).1).ne e.symm)
    · exact False.elim ((lt_of_le_of_lt (edge_bounds m h u).2 (hb _).1).ne e)
    · exact congrArg (Prod.mk true) (edge_inj m h e)
  · rintro ⟨_ | _, v⟩
    · have := hb (relabel m h σ v)
      simp only [label]
      omega
    · have := edge_bounds m h v
      simp only [label]
      omega

/-- Assign distinct labels in the order of the incident sums, breaking ties
    arbitrarily. A larger label then forces a strictly larger total. -/
private theorem sorted_totals {n : ℕ} (s v : Fin n → ℕ) (hv : Function.Injective v) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => v (σ i) + s i) := by
  let q := Tuple.sort s
  let r := Tuple.sort v
  have mon : StrictMono (fun i => v (r i) + s (q i)) := by
    intro i j hij
    have hs : s (q i) ≤ s (q j) := Tuple.monotone_sort s hij.le
    have he : v (r i) ≤ v (r j) := Tuple.monotone_sort v hij.le
    have hn : v (r i) ≠ v (r j) := hv.ne (r.injective.ne hij.ne)
    exact Nat.add_lt_add_of_lt_of_le (lt_of_le_of_ne he hn) hs
  refine ⟨q.symm.trans r, ?_⟩
  intro i j e
  apply q.symm.injective
  apply mon.injective
  simpa only [Equiv.apply_symm_apply, Equiv.trans_apply] using e

variable [DecidableEq U]

private theorem distinct :
    ∃ σ : Equiv.Perm (Fin 3),
      Function.Injective (fun i => wt (parent m h) (label m h σ) (tri m h i)) := by
  let s (i : Fin 3) := edge m h (tri m h i) +
    ∑ y ∈ Finset.univ.filter (fun y => parent m h y = tri m h i), edge m h y
  let v (i : Fin 3) := reflected m h (tri m h i)
  have hv : Function.Injective v := by
    intro i j e
    exact Sum.inl.inj (reflected_inj m h e)
  obtain ⟨σ, hj⟩ := sorted_totals s v hv
  refine ⟨σ, ?_⟩
  intro i j e
  apply hj
  simpa only [wt, label, add_assoc] using e

private theorem uniform_label :
    ∃ f : Labels (Node m h), Legal f ∧ Uniform m h f := by
  obtain ⟨σ, hσ⟩ := distinct m h
  refine ⟨label m h σ, legal m h σ, hσ, ?_, 2 * card (Node m h) + 1, ?_, ?_⟩
  · have hub_weight (u : U) :
        wt (parent m h) (label m h σ) (hub m h u) =
          2 * card (Node m h) + 1 + h u * (2 * card (Pairs h) + 1) := by
      rw [wt_hub]
      change reflected m h (hub m h u) + edge m h (hub m h u) +
        (∑ j, ∑ b, edge m h (hl m h u j b)) = _
      rw [refl_pair]
      simp only [edge_pair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    intro u v e
    rw [hub_weight, hub_weight, e]
  · intro i j
    rw [wt_tl]
    exact refl_pair m h (tl m h i j)
  · intro u j b
    rw [wt_hl]
    exact refl_pair m h (hl m h u j b)

/-- Count fixed positive terms at a triangle vertex. -/
private noncomputable def fixed (U : Type) [Fintype U] (i : Fin 3) : ℕ :=
  if i = 0 then card U + 3 else 3

/-- Hub pairs have opposite signs. Triangle pendant edges fill exactly
    the remaining positive slots. Every leaf reverses its edge sign. -/
noncomputable def sign : Bool × Node m h → Bool
  | (_, .inl _) => true
  | (e, .inr (.inl _)) => e
  | (e, .inr (.inr (.inl ⟨i,j⟩))) =>
    if e then decide (j.val < m - fixed U i) else !decide (j.val < m - fixed U i)
  | (e, .inr (.inr (.inr ⟨_,_,b⟩))) => if e then b else !b

theorem balanced (hm : card U + 3 ≤ m) :
    Balanced (parent m h) (sign m h) := by
  rintro (i | u | ⟨i,j⟩ | ⟨u,j,b⟩)
  · rw [wt_tri, wt_tri]
    have hk : m - fixed U i ≤ tc U m i := by
      change m - fixed U i ≤ 2*m - fixed U i
      omega
    simp only [sign, tri, hub, tl, ↓reduceIte, decide_eq_true_eq,
      count_initial hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    unfold tc fixed
    split <;> omega
  · rw [wt_hub, wt_hub]
    simp [sign, hub, hl, Fintype.sum_bool]
    omega
  · rw [wt_tl, wt_tl]
    by_cases hlt : j.val < m - fixed U i <;> simp [sign, tl, hlt]
  · rw [wt_hl, wt_hl]
    cases b <;> rfl

end Upper

/-- A single labeling and a choice of signs supporting the balanced lift. -/
theorem upper {U : Type} [Fintype U] [DecidableEq U] (m : ℕ) (h : U → ℕ)
    (hm : Fintype.card U + 3 ≤ m) :
    ∃ f : Labels (Node m h), Legal f ∧ Uniform m h f ∧ ∃ g, Balanced (parent m h) g := by
  obtain ⟨f, hf, hu⟩ := Upper.uniform_label m h
  exact ⟨f, hf, hu, _, Upper.balanced m h hm⟩

end
end LAT
