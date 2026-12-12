import Unicyclic.DiameterGeometry
import Mathlib.Data.Fintype.EquivFin

/-!
Give a common weight to all leaves and distinct larger weights to the other
vertices. The only arbitrary choices are tie-breaks in finite rankings.
-/

namespace LAT

variable {V : Type} [Fintype V] {p : V → V}

namespace Diameter

noncomputable section

private noncomputable def tie (x : V) : ℕ := (Fintype.equivFin V x).val

/-- Zero-based rank by score, breaking ties by a fixed enumeration of V. -/
private noncomputable def rank (s : Finset V) (k : V → ℕ) (x : V) : ℕ :=
  (s.filter fun y => k y < k x ∨ k y = k x ∧ tie y < tie x).card

variable {s : Finset V} {x y : V}

private lemma rank_bound (k : V → ℕ) (hx : x ∈ s) :
    rank s k x < s.card := by
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _, fun h => by simpa using h hx⟩

private lemma rank_lt (k : V → ℕ) (hx : x ∈ s)
    (h : k x < k y ∨ k x = k y ∧ tie x < tie y) :
    rank s k x < rank s k y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    obtain ⟨hzs, hz⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzs, by omega⟩
  · intro hs
    have hf := hs (Finset.mem_filter.mpr ⟨hx, h⟩)
    simp at hf

private lemma compare_keys (k : V → ℕ) (h : x ≠ y) :
    (k x < k y ∨ k x = k y ∧ tie x < tie y) ∨
    (k y < k x ∨ k y = k x ∧ tie y < tie x) := by
  have ht : tie x ≠ tie y :=
    fun he => h ((Fintype.equivFin V).injective (Fin.ext he))
  omega

private lemma rank_eq (k : V → ℕ) (hx : x ∈ s) (hy : y ∈ s)
    (he : rank s k x = rank s k y) : x = y := by
  by_contra h
  rcases compare_keys k h with hxy | hyx
  · exact (rank_lt k hx hxy).ne he
  · exact (rank_lt k hy hyx).ne he.symm

variable [DecidableEq V]

/-- Write `L=|sᶜ|` and `R=|s|`. The first L integers label the edges
indexed by leaves. The R edges indexed by non-leaves follow the leaf pairs. -/
private noncomputable def edge (s : Finset V) (x : V) : ℕ :=
  if x ∈ s then 2*sᶜ.card + 1 + rank s 0 x else 1 + rank sᶜ 0 x

private noncomputable def vertex (s : Finset V) (k : V → ℕ) (x : V) : ℕ :=
  if x ∈ s then 2*sᶜ.card + s.card + 1 + rank s k x else 2*sᶜ.card - rank sᶜ 0 x

private noncomputable def assign (s : Finset V) (k : V → ℕ) : Labels V
  | (false, x) => vertex s k x
  | (true, x) => edge s x

private lemma ranges (s : Finset V) (k : V → ℕ) (x : V) :
    (x ∈ s → (2*sᶜ.card < edge s x ∧ edge s x ≤ 2*sᶜ.card+s.card) ∧
      (2*sᶜ.card+s.card < vertex s k x ∧ vertex s k x ≤ 2*Fintype.card V)) ∧
    (x ∉ s → (1 ≤ edge s x ∧ edge s x ≤ sᶜ.card) ∧
      (sᶜ.card < vertex s k x ∧ vertex s k x ≤ 2*sᶜ.card)) := by
  have hc := Finset.card_compl_add_card s
  constructor
  · intro hx
    have he := rank_bound 0 hx
    have hv := rank_bound k hx
    rw [edge, vertex, if_pos hx, if_pos hx]
    omega
  · intro hx
    have he := rank_bound 0 (Finset.mem_compl.mpr hx)
    rw [edge, vertex, if_neg hx, if_neg hx]
    omega

private lemma edges_inj (s : Finset V) : Function.Injective (edge s) := by
  intro a b he
  have ha := ranges s 0 a
  have hb := ranges s 0 b
  by_cases h1 : a ∈ s
  · by_cases h2 : b ∈ s
    · rw [edge, edge, if_pos h1, if_pos h2] at he
      exact rank_eq 0 h1 h2 (by omega)
    · have := ha.1 h1
      have := hb.2 h2
      omega
  · by_cases h2 : b ∈ s
    · have := ha.2 h1
      have := hb.1 h2
      omega
    · rw [edge, edge, if_neg h1, if_neg h2] at he
      exact rank_eq 0 (Finset.mem_compl.mpr h1) (Finset.mem_compl.mpr h2) (by omega)

private lemma vertices_inj (s : Finset V) (k : V → ℕ) :
    Function.Injective (vertex s k) := by
  intro a b he
  have ha := ranges s k a
  have hb := ranges s k b
  by_cases h1 : a ∈ s
  · by_cases h2 : b ∈ s
    · rw [vertex, vertex, if_pos h1, if_pos h2] at he
      exact rank_eq k h1 h2 (by omega)
    · have := ha.1 h1
      have := hb.2 h2
      omega
  · by_cases h2 : b ∈ s
    · have := ha.2 h1
      have := hb.1 h2
      omega
    · rw [vertex, vertex, if_neg h1, if_neg h2] at he
      have h3 := rank_bound 0 (Finset.mem_compl.mpr h1)
      have h4 := rank_bound 0 (Finset.mem_compl.mpr h2)
      exact rank_eq 0 (Finset.mem_compl.mpr h1) (Finset.mem_compl.mpr h2) (by omega)

private lemma distinct_labels (s : Finset V) (k : V → ℕ) (a b : V) :
    vertex s k a ≠ edge s b := by
  have ha := ranges s k a
  have hb := ranges s k b
  have hv : (sᶜ.card < vertex s k a ∧ vertex s k a ≤ 2*sᶜ.card) ∨
      2*sᶜ.card + s.card < vertex s k a := by
    by_cases h : a ∈ s
    · exact .inr (ha.1 h).2.1
    · exact .inl (ha.2 h).2
  by_cases h : b ∈ s
  · have := (hb.1 h).1
    omega
  · have := (hb.2 h).1
    omega

private lemma assign_legal (s : Finset V) (k : V → ℕ) : Legal (assign s k) := by
  constructor
  · rintro ⟨b, x⟩ ⟨c, y⟩ he
    cases b <;> cases c
    · rw [vertices_inj s k he]
    · exact (distinct_labels s k x y he).elim
    · exact (distinct_labels s k y x he.symm).elim
    · rw [edges_inj s he]
  · rintro ⟨b, x⟩
    have hc := Finset.card_compl_add_card s
    by_cases h : x ∈ s
    · have := (ranges s k x).1 h
      cases b <;> rw [assign] <;> omega
    · have := (ranges s k x).2 h
      cases b <;> rw [assign] <;> omega

/-- The score includes the edge to the parent and all incoming edges. -/
private noncomputable def score (p : V → V) (x : V) : ℕ :=
  edge (nonleaves p) x +
    ∑ y ∈ Finset.univ.filter (fun y => p y = x), edge (nonleaves p) y

private noncomputable def labeling (p : V → V) := assign (nonleaves p) (score p)

private lemma weight (p : V → V) (x : V) :
    wt p (labeling p) x = vertex (nonleaves p) (score p) x + score p x := by
  rw [wt, Nat.add_assoc]
  rfl

private lemma leaf_weight (hx : x ∉ nonleaves p) :
    wt p (labeling p) x = 2 * (nonleaves p)ᶜ.card + 1 := by
  have hempty : Finset.univ.filter (fun y => p y = x) = ∅ := by
    ext y
    have hy : p y ≠ x := fun he => hx (mem_nonleaves.mpr ⟨y, he⟩)
    simp [hy]
  have hb := rank_bound 0 (Finset.mem_compl.mpr hx)
  rw [weight, score, hempty, Finset.sum_empty, vertex, if_neg hx, edge, if_neg hx]
  omega

private lemma larger (hx : x ∈ nonleaves p) :
    2 * (nonleaves p)ᶜ.card + 1 < wt p (labeling p) x := by
  have h := (ranges (nonleaves p) (score p) x).1 hx
  have hs : edge (nonleaves p) x ≤ score p x := Nat.le_add_right _ _
  rw [weight]
  omega

private lemma ordered_weights (hx : x ∈ nonleaves p) (hy : y ∈ nonleaves p)
    (h : score p x < score p y ∨ score p x = score p y ∧ tie x < tie y) :
    wt p (labeling p) x < wt p (labeling p) y := by
  have hr := rank_lt _ hx h
  rw [weight, weight, vertex, vertex, if_pos hx, if_pos hy]
  omega

private lemma labeling_proper (hp : ∀ x, p x ≠ x) : Proper p (labeling p) := by
  intro x
  have hy : p x ∈ nonleaves p := mem_nonleaves.mpr ⟨x, rfl⟩
  by_cases hx : x ∈ nonleaves p
  · rcases compare_keys (score p) (hp x) with h | h
    · exact (ordered_weights hy hx h).ne'
    · exact (ordered_weights hx hy h).ne
  · rw [leaf_weight hx]
    exact (larger hy).ne

private lemma color_count (p : V → V) :
    colors p (labeling p) ≤ (nonleaves p).card + 1 := by
  let w := wt p (labeling p)
  let common := 2 * (nonleaves p)ᶜ.card + 1
  have sub : Finset.univ.image w ⊆ insert common ((nonleaves p).image w) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    by_cases hx : x ∈ nonleaves p
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem w hx)
    · exact Finset.mem_insert.mpr (.inl (leaf_weight hx))
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_image_le 1))

end
end Diameter

variable [DecidableEq V]

open Diameter in
/-- The `R+1` upper bound uses one weight per non-leaf and a common leaf weight.
It works for any loopless parent map, independent of the diameter. -/
theorem labeling_le_nonleaves_succ (hp : ∀ x, p x ≠ x) :
    ∃ f : Labels V, Legal f ∧ Proper p f ∧ colors p f ≤ (nonleaves p).card + 1 :=
  ⟨labeling p, assign_legal _ _, labeling_proper hp, color_count p⟩

/-- The uniform upper bound of §3, allowing every finite unicyclic graph
of diameter at most three, regardless of cycle parity. -/
theorem diameter_three_upper (hu : IsUnicyclic p) (hd : DiamLE p 3) :
    ∃ f : Labels V, Legal f ∧ Proper p f ∧ colors p f ≤ 8 := by
  obtain ⟨f, hf, hproper, hcolors⟩ := labeling_le_nonleaves_succ
    (fun x => (unicyclic_no_short_cycles hu x).1)
  exact ⟨f, hf, hproper, hcolors.trans (Nat.add_le_add_right (nonleaves_le_seven hu hd) 1)⟩

end LAT
