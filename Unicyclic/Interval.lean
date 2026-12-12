import Unicyclic.Family
import Unicyclic.Upper

/-!
# A separate interval for each hub group

The first block contains the paired pendant edges of the hubs, in group order.
The triangle pendant edges, spokes, and three cycle edges follow in that order.
We use the reflected numbers on vertices, reordering only the triangle vertices.
-/

namespace LAT
noncomputable section
namespace Interval

open Family Fintype

private noncomputable abbrev nodeEq {U : Type} [Fintype U] [DecidableEq U]
    (m : ℕ) (h : U → ℕ) : DecidableEq (Node m h) := inferInstance
set_option synthInstance.maxSize 512
noncomputable local instance (priority := 3000) familyEq (t : ℕ) : DecidableEq (V t) := nodeEq (m t) (h t)
set_option maxHeartbeats 900000

/-- A numbering starting at one with no repetitions. -/
private noncomputable def Numbered {X : Type} [Fintype X] (e : X → ℕ) : Prop :=
  Function.Injective e ∧ ∀ x, 1 ≤ e x ∧ e x ≤ card X

/-- Reserve the next contiguous interval for the left summand. -/
private noncomputable def appendBlock {X Y : Type} [Fintype X] [Fintype Y] (e : Y → ℕ) :
    X ⊕ Y → ℕ
  | .inl x => card Y + (equivFin X x).val + 1
  | .inr y => e y

private theorem append_numbered {X Y : Type} [Fintype X] [Fintype Y] {e : Y → ℕ}
    (he : Numbered e) : Numbered (appendBlock (X := X) e) := by
  constructor
  · rintro (x | y) (x' | y') h <;> simp only [appendBlock] at h
    · apply congrArg Sum.inl
      apply (equivFin X).injective
      apply Fin.ext
      omega
    · have := he.2 y'
      omega
    · have := he.2 y
      omega
    · exact congrArg Sum.inr (he.1 h)
  · rintro (x | y) <;> rw [card_sum] <;> simp only [appendBlock]
    · omega
    · have := he.2 y
      omega

variable (t : ℕ)

/-- Number of pendant pairs at a single hub of group `i`. -/
noncomputable def perHub (i : Fin t) := b t ^ (i.val + 1) - 1
noncomputable abbrev Grid (i : Fin t) := Fin (qty t i) × Fin (perHub t i)
noncomputable abbrev HubLeaves := Σ u : U t, Fin (h t u) × Bool
noncomputable abbrev TriLeaves := Σ i : Fin 3, Fin (tc (U t) (m t) i)
noncomputable def leaves := card (HubLeaves t) + card (TriLeaves t)
noncomputable def width (i : Fin t) := 2 * card (Grid t i)
noncomputable def offset (i : Fin t) := ∑ j ∈ Finset.Iio i, width t j

theorem width_eq (i : Fin t) : width t i = 2 * (qty t i * perHub t i) := by
  simp only [width, Grid, card_prod, card_fin]

theorem blocks_total : card (HubLeaves t) = ∑ i, width t i := by
  unfold HubLeaves
  rw [card_sigma, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp only [h, width_eq, perHub, card_prod, card_fin, card_bool,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

theorem block_end_le (i : Fin t) (S : Finset (Fin t))
    (hs : insert i (Finset.Iio i) ⊆ S) :
    offset t i + width t i ≤ ∑ j ∈ S, width t j := by
  rw [offset, add_comm, ← Finset.sum_insert (by simp : i ∉ Finset.Iio i)]
  exact Finset.sum_le_sum_of_subset hs

theorem ordered_blocks {i j : Fin t} (hij : i < j) :
    offset t i + width t i ≤ offset t j := by
  apply block_end_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_Iio.mpr hij
  · exact Finset.mem_Iio.mpr ((Finset.mem_Iio.mp h).trans hij)

/-- Within each group's interval, a pair occupies mirror positions. -/
private noncomputable def paired (i : Fin t) (p : Grid t i) (side : Bool) : ℕ :=
  let r := (equivFin (Grid t i) p).val
  if side then offset t i + width t i - r else offset t i + r + 1

private theorem pair_bounds (i : Fin t) (p : Grid t i) (side : Bool) :
    offset t i < paired t i p side ∧ paired t i p side ≤ offset t i + width t i := by
  unfold paired width
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem pair_sum (i : Fin t) (p : Grid t i) :
    (∑ side : Bool, paired t i p side) = 2 * offset t i + width t i + 1 := by
  rw [sum_bool]
  simp only [paired, width, Bool.false_eq_true, ↓reduceIte]
  omega

private theorem paired_inj (i : Fin t) (p q : Grid t i) (a b : Bool)
    (he : paired t i p a = paired t i q b) : p = q ∧ a = b := by
  cases a <;> cases b <;> simp only [paired, width, Bool.false_eq_true, ↓reduceIte] at he <;> try omega
  all_goals
    refine ⟨(equivFin (Grid t i)).injective ?_, rfl⟩
    apply Fin.ext
    omega

private noncomputable def blockCode : HubLeaves t → ℕ
  | ⟨⟨i,j⟩,r,s⟩ => paired t i (j,r) s

private theorem block_numbered : Numbered (blockCode t) := by
  constructor
  · rintro ⟨⟨i,j⟩,r,s⟩ ⟨⟨i',j'⟩,r',s'⟩ he
    change paired t i (j,r) s = paired t i' (j',r') s' at he
    have hi : i = i' := by
      have h₁ := pair_bounds t i (j,r) s
      have h₂ := pair_bounds t i' (j',r') s'
      rcases lt_trichotomy i i' with h | h | h
      · have := ordered_blocks t h
        omega
      · exact h
      · have := ordered_blocks t h
        omega
    subst i'
    obtain ⟨e, es⟩ := paired_inj t i _ _ _ _ he
    obtain ⟨ej, er⟩ := Prod.mk.inj e
    subst j' r' s'
    rfl
  · rintro ⟨⟨i,j⟩,r,s⟩
    change 1 ≤ paired t i (j,r) s ∧ paired t i (j,r) s ≤ card (HubLeaves t)
    have hb := pair_bounds t i (j,r) s
    exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hb.1),
      hb.2.trans ((block_end_le t i _ (Finset.subset_univ _)).trans_eq (blocks_total t).symm)⟩

private noncomputable def edge : V t → ℕ :=
  appendBlock (appendBlock (appendBlock (blockCode t)))

private theorem edge_numbered : Numbered (edge t) :=
  append_numbered (append_numbered (append_numbered (block_numbered t)))

private noncomputable def reflected (v : V t) := 2*n t + 1 - edge t v

private theorem reflected_pair (v : V t) :
    reflected t v + edge t v = 2*n t + 1 := by
  have := (edge_numbered t).2 v
  unfold reflected n
  omega

private theorem reflected_inj : Function.Injective (reflected t) := by
  intro v w e
  apply (edge_numbered t).1
  have := reflected_pair t v
  have := reflected_pair t w
  omega

private noncomputable def permute (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (V t) :=
  Equiv.sumCongr σ (Equiv.refl _)

private noncomputable def labeling (σ : Equiv.Perm (Fin 3)) : Labels (V t)
  | (false,v) => reflected t (permute t σ v)
  | (true,v) => edge t v

private theorem legal (σ : Equiv.Perm (Fin 3)) : Legal (labeling t σ) := by
  have hb (v : V t) : card (V t) < reflected t v ∧ reflected t v ≤ 2 * card (V t) := by
    have := (edge_numbered t).2 v
    have hr := reflected_pair t v
    unfold n at hr
    omega
  constructor
  · rintro ⟨_ | _, u⟩ ⟨_ | _, v⟩ e <;> simp only [labeling] at e
    · exact congrArg (Prod.mk false) ((permute t σ).injective (reflected_inj t e))
    · have := hb (permute t σ u)
      have := (edge_numbered t).2 v
      omega
    · have := hb (permute t σ v)
      have := (edge_numbered t).2 u
      omega
    · exact congrArg (Prod.mk true) ((edge_numbered t).1 e)
  · rintro ⟨_ | _, v⟩
    · have := hb (permute t σ v)
      simp only [labeling]
      omega
    · have := (edge_numbered t).2 v
      simp only [labeling]
      omega

private noncomputable abbrev vertex (i : Fin 3) := tri (m t) (h t) i
private noncomputable def incident (i : Fin 3) :=
  edge t (vertex t i) +
    ∑ y ∈ Finset.univ.filter (fun y => par t y = vertex t i), edge t y
private noncomputable def candidate (i : Fin 3) := reflected t (vertex t i)

/-- The triangle vertices ordered by incident sum receive the three
    candidate labels in increasing order. -/
private noncomputable def order : Equiv.Perm (Fin 3) :=
  (Tuple.sort (incident t)).symm.trans (Tuple.sort (candidate t))

private theorem distinct :
    Function.Injective (fun i => wt (par t) (labeling t (order t)) (vertex t i)) := by
  let q := Tuple.sort (incident t)
  let p := Tuple.sort (candidate t)
  have hv : Function.Injective (candidate t) :=
    fun _ _ e => Sum.inl.inj (reflected_inj t e)
  have mon : StrictMono (fun i => candidate t (p i) + incident t (q i)) := by
    intro i j hij
    have hs : incident t (q i) ≤ incident t (q j) := Tuple.monotone_sort (incident t) hij.le
    have he : candidate t (p i) ≤ candidate t (p j) := Tuple.monotone_sort (candidate t) hij.le
    have hn := hv.ne (p.injective.ne hij.ne)
    exact Nat.add_lt_add_of_lt_of_le (lt_of_le_of_ne he hn) hs
  intro i j e
  apply q.symm.injective
  apply mon.injective
  simpa only [Equiv.apply_symm_apply, wt, labeling, add_assoc, incident] using e

private theorem perHub_inj : Function.Injective (perHub t) := by
  have hb : 1 < b t := by have := b_ge t; omega
  have rise : StrictMono (perHub t) := by
    intro i j hij
    have hp := Nat.pow_pos (n := i.val+1) (show 0 < b t by omega)
    have h₁ := Nat.pow_lt_pow_right hb (show i.val+1 < j.val+1 by omega)
    unfold perHub
    omega
  exact rise.injective

private theorem hub_weight (σ : Equiv.Perm (Fin 3)) (i : Fin t) (j : Fin (qty t i)) :
    wt (par t) (labeling t σ) (hub (m t) (h t) ⟨i,j⟩) =
      2*n t + 1 + perHub t i * (2 * offset t i + width t i + 1) := by
  rw [par, wt_hub]
  change reflected t (hub (m t) (h t) ⟨i,j⟩) + edge t (hub (m t) (h t) ⟨i,j⟩) +
    (∑ r : Fin (perHub t i), ∑ s, paired t i (j,r) s) = _
  rw [reflected_pair]
  simp only [pair_sum, Finset.sum_const, Finset.card_univ, card_fin, smul_eq_mul]

/-- The explicit single-component labeling with group intervals. -/
noncomputable def assignment := labeling t (order t)

theorem assignment_legal : Legal (assignment t) := legal t (order t)

theorem assignment_uniform : Uniform (m t) (h t) (assignment t) := by
  refine ⟨distinct t, ?_, 2 * n t + 1, ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ e
    have hik : i = k := perHub_inj t e
    subst k
    exact (hub_weight t (order t) i j).trans (hub_weight t (order t) i l).symm
  · intro i j
    rw [wt_tl]
    exact reflected_pair t (tl (m t) (h t) i j)
  · intro u j s
    rw [wt_hl]
    exact reflected_pair t (hl (m t) (h t) u j s)


/-- The two pendant edges of each pair lie on opposite sides of their
    group's interval. Every allowed position on the first side occurs. -/
theorem group_pair (i : Fin t) (j : Fin (qty t i)) (r : Fin (perHub t i)) :
    let l := assignment t (true, hl (m t) (h t) ⟨i,j⟩ r false)
    let u := assignment t (true, hl (m t) (h t) ⟨i,j⟩ r true)
    offset t i < l ∧ l < u ∧ u ≤ offset t i + width t i ∧
      l + u = 2 * offset t i + width t i + 1 := by
  change offset t i < paired t i (j,r) false ∧
    paired t i (j,r) false < paired t i (j,r) true ∧
    paired t i (j,r) true ≤ offset t i + width t i ∧
    paired t i (j,r) false + paired t i (j,r) true = _
  simp only [paired, width, Bool.false_eq_true, ↓reduceIte]
  omega

theorem group_covers (i : Fin t) (a : ℕ)
    (ha : offset t i < a) (hb : a ≤ offset t i + width t i) :
    ∃ (j : Fin (qty t i)) (r : Fin (perHub t i)) (side : Bool),
      assignment t (true, hl (m t) (h t) ⟨i,j⟩ r side) = a := by
  unfold width at hb
  by_cases hlow : a ≤ offset t i + card (Grid t i)
  · let z : Fin (card (Grid t i)) := ⟨a - offset t i - 1, by omega⟩
    obtain ⟨⟨j,r⟩,e⟩ := (equivFin (Grid t i)).surjective z
    refine ⟨j,r,false,?_⟩
    change paired t i (j,r) false = a
    simp only [paired, Bool.false_eq_true, ↓reduceIte, e, z]
    omega
  · let z : Fin (card (Grid t i)) := ⟨offset t i + 2 * card (Grid t i) - a, by omega⟩
    obtain ⟨⟨j,r⟩,e⟩ := (equivFin (Grid t i)).surjective z
    refine ⟨j,r,true,?_⟩
    change paired t i (j,r) true = a
    simp only [paired, ↓reduceIte, e, z, width]
    omega

/-- The remaining leaves are the triangle leaves. -/
theorem leaf_count : leaves t + (card (U t) + 3) = n t := by
  change card (HubLeaves t) + card (TriLeaves t) + (card (U t) + 3) =
    card (Fin 3 ⊕ U t ⊕ TriLeaves t ⊕ HubLeaves t)
  rw [card_sum, card_sum, card_sum, card_fin]
  omega

theorem triangle_leaf (i : Fin 3) (j : Fin (tc (U t) (m t) i)) :
    let v := tl (m t) (h t) i j
    let e := assignment t (true,v)
    card (HubLeaves t) < e ∧ e ≤ leaves t ∧ assignment t (false,v) + e = 2*n t + 1 := by
  refine ⟨?_, ?_, reflected_pair t (tl (m t) (h t) i j)⟩
  · change card (HubLeaves t) < card (HubLeaves t) + (equivFin (TriLeaves t) ⟨i,j⟩).val + 1
    omega
  · change card (HubLeaves t) + (equivFin (TriLeaves t) ⟨i,j⟩).val + 1 ≤ leaves t
    unfold leaves
    omega

theorem hub_leaf (u : U t) (j : Fin (h t u)) (s : Bool) :
    let v := hl (m t) (h t) u j s
    let e := assignment t (true,v)
    1 ≤ e ∧ e ≤ card (HubLeaves t) ∧ assignment t (false,v) + e = 2*n t + 1 :=
  ⟨((block_numbered t).2 ⟨u,j,s⟩).1, ((block_numbered t).2 ⟨u,j,s⟩).2,
    reflected_pair t (hl (m t) (h t) u j s)⟩

theorem spoke_pair (u : U t) :
    let v := hub (m t) (h t) u
    let e := assignment t (true,v)
    leaves t < e ∧ e ≤ n t - 3 ∧ assignment t (false,v) + e = 2*n t + 1 := by
  refine ⟨?_, ?_, reflected_pair t (hub (m t) (h t) u)⟩
  · change leaves t < card (TriLeaves t ⊕ HubLeaves t) + (equivFin (U t) u).val + 1
    rw [card_sum, leaves]
    omega
  · change card (TriLeaves t ⊕ HubLeaves t) + (equivFin (U t) u).val + 1 ≤ n t - 3
    have := leaf_count t
    unfold leaves at this
    rw [card_sum]
    omega

/-- The last six labels of the central block go to the triangle. -/
theorem triangle_range (i : Fin 3) :
    let v := tri (m t) (h t) i
    let e := assignment t (true,v)
    let a := assignment t (false,v)
    n t - 3 < e ∧ e ≤ n t ∧ n t < a ∧ a ≤ n t + 3 := by
  have bound (j : Fin 3) :
      n t - 3 < edge t (vertex t j) ∧ edge t (vertex t j) ≤ n t := by
    refine ⟨?_, ((edge_numbered t).2 _).2⟩
    change n t - 3 < card (U t ⊕ TriLeaves t ⊕ HubLeaves t) + (equivFin (Fin 3) j).val + 1
    have := leaf_count t
    unfold leaves at this
    rw [card_sum,card_sum]
    omega
  refine ⟨(bound i).1, (bound i).2, ?_⟩
  change n t < reflected t (vertex t (order t i)) ∧
         reflected t (vertex t (order t i)) ≤ n t + 3
  have := bound (order t i)
  have := reflected_pair t (vertex t (order t i))
  omega


end Interval

open Family

/-- The interval construction with the same label-independent sign rule
    as in the general balanced labeling lemma. -/
theorem interval_upper (t : ℕ) [d : DecidableEq (V t)] :
    ∃ f : Labels (V t), Legal f ∧ Uniform (m t) (h t) f ∧ ∃ g, Balanced (par t) g := by
  refine ⟨Interval.assignment t, Interval.assignment_legal t, Interval.assignment_uniform t, ?_⟩
  have common {W : Type} [Fintype W] {d₁ d₂ : DecidableEq W} {p : W → W}
      {g : Bool × W → Bool} : @Balanced W _ d₁ p g → @Balanced W _ d₂ p g := by
    rw [Subsingleton.elim d₁ d₂]
    exact id
  exact ⟨_, common (LAT.Upper.balanced (m t) (h t) (room t))⟩

end
end LAT
