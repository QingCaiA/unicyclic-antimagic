import Unicyclic.Diameter

/-!
An ordinary finite undirected graph can be given by its symmetric adjacency
matrix, represented here by the finite set of its nonzero entries. Both
orientations of an edge occur. The usual numerical characterization of a
unicyclic graph is connectedness and |E| = |V| with a nonempty vertex set.

To recover a parent map we grow a spanning tree toward an arbitrary root.
An unused edge exists. Reroot the tree at one end of this edge and direct
the new root toward the other end. Distinct directed edges and the count
show that this recovers *all* of the original adjacency entries.
-/

namespace LAT

variable {V : Type}

/-- An ordinary walk of length exactly n using adjacency entries of E. -/
noncomputable def EdgeWalk (E : Finset (V × V)) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, (x,z) ∈ E ∧ EdgeWalk E n z y

/-- Simple, connected, nonempty and with one undirected edge per vertex. -/
noncomputable def OrdinaryUnicyclic [Fintype V] (E : Finset (V × V)) : Prop :=
  Nonempty V ∧
  (∀ x, (x,x) ∉ E) ∧
  (∀ x y, (x,y) ∈ E → (y,x) ∈ E) ∧
  (∀ x y, ∃ n, EdgeWalk E n x y) ∧
  E.card = 2 * Fintype.card V

/-- Distance upper bound stated without a parent function. -/
noncomputable def OrdinaryDiamLE (E : Finset (V × V)) (d : ℕ) : Prop :=
  ∀ x y, ∃ n ≤ d, EdgeWalk E n x y

namespace Representation

variable {E : Finset (V × V)} {a b c r : V} {p q : V → V} {n m : ℕ}

private lemma concatenate (h₁ : EdgeWalk E n a b) (h₂ : EdgeWalk E m b c) :
    EdgeWalk E (n+m) a c := by
  induction n generalizing a with
  | zero =>
    change a = b at h₁
    rwa [h₁, Nat.zero_add]
  | succ n ih =>
    obtain ⟨x, hx, ht⟩ := h₁
    rw [Nat.succ_add, EdgeWalk]
    exact ⟨x, hx, ih ht⟩

private lemma reverse_walk (hs : ∀ x y, (x,y) ∈ E → (y,x) ∈ E)
    (hw : EdgeWalk E n a b) : EdgeWalk E n b a := by
  induction n generalizing a with
  | zero =>
    change a = b at hw
    exact hw.symm
  | succ n ih =>
    obtain ⟨x, hx, ht⟩ := hw
    exact concatenate (ih ht) (m := 1) (by rw [EdgeWalk]; exact ⟨a, hs _ _ hx, rfl⟩)

/-- Every non-root points to a neighbor strictly closer to the chosen root. -/
private lemma orient (E : Finset (V × V)) (r : V)
    (conn : ∀ x, ∃ n, EdgeWalk E n x r) :
    ∃ q : V → V, (∀ x, x ≠ r → (x,q x) ∈ E) ∧
      (∀ x, ∃ k : ℕ, q^[k] x = r) ∧
      (∀ x, x ≠ r → q x ≠ r → q (q x) ≠ x) := by
  classical
  let d := fun x => Nat.find (conn x)
  have step (x : V) : ∃ y, x ≠ r → (x,y) ∈ E ∧ d y < d x := by
    by_cases hx : x = r
    · exact ⟨r, fun h => False.elim (h hx)⟩
    have hw : EdgeWalk E (d x) x r := Nat.find_spec (conn x)
    cases he : d x with
    | zero =>
      rw [he] at hw
      exact (hx hw).elim
    | succ k =>
      rw [he, EdgeWalk] at hw
      obtain ⟨y, hy, ht⟩ := hw
      exact ⟨y, fun _ => ⟨hy, Nat.lt_succ_of_le (Nat.find_min' (conn y) ht)⟩⟩
  choose q hq using step
  refine ⟨q, fun x h => (hq x h).1, ?_, ?_⟩
  · intro x
    generalize hn : d x = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hx : x = r
      · exact ⟨0, hx⟩
      obtain ⟨k, hk⟩ := ih (d (q x)) (hn ▸ (hq x hx).2) _ rfl
      exact ⟨k+1, hk⟩
  · intro x hx hy he
    have hlt := (hq (q x) hy).2.trans (hq x hx).2
    rw [he] at hlt
    exact (lt_irrefl _ hlt)

/-- Flow to a root also gives an ordinary path to it. -/
private lemma reach (flow : ∀ x, ∃ k : ℕ, q^[k] x = r)
    (hedge : ∀ x, x ≠ r → (x,q x) ∈ E) (x : V) :
    ∃ k, EdgeWalk E k x r := by
  obtain ⟨k, hk⟩ := flow x
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases hx : x = r
    · exact ⟨0, hx⟩
    obtain ⟨n, hn⟩ := ih (q x) hk
    exact ⟨n+1, by rw [EdgeWalk]; exact ⟨q x, hedge x hx, hn⟩⟩

private lemma redirect (flow : ∀ x, ∃ k : ℕ, q^[k] x = r)
    (h : ∀ x, x ≠ r → p x = q x) (x : V) : ∃ k : ℕ, p^[k] x = r := by
  obtain ⟨k, hk⟩ := flow x
  induction k generalizing x with
  | zero => exact ⟨0, hk⟩
  | succ k ih =>
    by_cases hx : x = r
    · exact ⟨0, hx⟩
    obtain ⟨n, hn⟩ := ih (q x) hk
    exact ⟨n+1, by rw [Function.iterate_succ_apply, h x hx, hn]⟩

/-- The first return to the new root traces a simple cycle. -/
private lemma root_cycle (flow : ∀ x, ∃ k : ℕ, p^[k] x = r)
    (h₁ : p r ≠ r) (h₂ : p (p r) ≠ r) : IsUnicyclic p := by
  classical
  obtain ⟨k, hk⟩ := flow (p r)
  have ret : ∃ n : ℕ, 0 < n ∧ p^[n] r = r := ⟨k+1, by omega, hk⟩
  let n := Nat.find ret
  have hn : 0 < n ∧ p^[n] r = r := Nat.find_spec ret
  have lower : 3 ≤ n := by
    by_contra! hl
    obtain he | he : n = 1 ∨ n = 2 := by omega
    · rw [he] at hn
      exact h₁ hn.2
    · rw [he] at hn
      exact h₂ hn.2
  have separate (i j : ℕ) (hij : i < j) (hj : j < n) :
      p^[i] r ≠ p^[j] r := by
    intro he
    have short : p^[n-j+i] r = r := by
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hj.le, hn.2]
    have : n ≤ n-j+i := Nat.find_min' ret ⟨by omega, short⟩
    omega
  refine ⟨r, n, lower, hn.2, ?_, flow⟩
  intro i j he
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (separate _ _ h j.isLt he).elim
  · exact Fin.ext h
  · exact (separate _ _ h i.isLt he.symm).elim

variable [DecidableEq V]

/-- Both orientations of the edges chosen by vertices in S. -/
noncomputable def arcs (q : V → V) (S : Finset V) : Finset (V × V) :=
  S.image (fun x => (x,q x)) ∪ S.image (fun x => (q x,x))

private lemma arcs_iff {S : Finset V} :
    (a,b) ∈ arcs q S ↔ (a ∈ S ∧ q a = b) ∨ (b ∈ S ∧ q b = a) := by
  simp [arcs]

private lemma arcs_symm {S : Finset V} (a b : V) (he : (a,b) ∈ arcs q S) :
    (b,a) ∈ arcs q S := arcs_iff.mpr (arcs_iff.mp he).symm

private lemma arcs_sub {S : Finset V} (hs : ∀ x y, (x,y) ∈ E → (y,x) ∈ E)
    (hq : ∀ x ∈ S, (x,q x) ∈ E) : arcs q S ⊆ E := by
  rintro ⟨x,y⟩ he
  rcases arcs_iff.mp he with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
  · exact hq x hx
  · exact hs _ _ (hq y hy)

private lemma arcs_card {S : Finset V} (h : ∀ x ∈ S, q x ∈ S → q (q x) ≠ x) :
    (arcs q S).card = 2*S.card := by
  have left : Function.Injective (fun x => (x,q x)) := fun _ _ he => (Prod.mk.inj he).1
  have right : Function.Injective (fun x => (q x,x)) := fun _ _ he => (Prod.mk.inj he).2
  have disj : Disjoint (S.image (fun x => (x,q x))) (S.image (fun x => (q x,x))) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hb
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    subst y
    exact h x hx hy h₁
  rw [arcs, Finset.card_union_of_disjoint disj, Finset.card_image_of_injective _ left,
    Finset.card_image_of_injective _ right, two_mul]

end Representation

variable [Fintype V] [DecidableEq V] {p : V → V} {E : Finset (V × V)}

/-- Adjacency entries of the undirected graph represented by p. -/
noncomputable def edgeSetOf (p : V → V) : Finset (V × V) :=
  Representation.arcs p Finset.univ

open Representation in
theorem edgeSetOf_mem {x y : V} :
    (x,y) ∈ edgeSetOf p ↔ p x = y ∨ p y = x := by
  simp [edgeSetOf, arcs_iff]

open Representation in
theorem edgeSetOf_card (hu : IsUnicyclic p) :
    (edgeSetOf p).card = 2 * Fintype.card V := by
  rw [edgeSetOf, arcs_card (fun x _ _ => (unicyclic_no_short_cycles hu x).2),
    Finset.card_univ]

open Representation in
theorem ordinary_of_unicyclic (hu : IsUnicyclic p) : OrdinaryUnicyclic (edgeSetOf p) := by
  have hcard := edgeSetOf_card hu
  have hn := unicyclic_no_short_cycles hu
  obtain ⟨r, _, _, _, _, flow⟩ := hu
  have hreach := reach (E := edgeSetOf p) flow
    (fun _ _ => edgeSetOf_mem.mpr (.inl rfl))
  refine ⟨⟨r⟩, ?_, arcs_symm, ?_, hcard⟩
  · intro x hx
    exact (hn x).1 ((edgeSetOf_mem.mp hx).elim id id)
  · intro x y
    obtain ⟨n, hn⟩ := hreach x
    obtain ⟨m, hm⟩ := hreach y
    exact ⟨n+m, concatenate hn (reverse_walk arcs_symm hm)⟩

open Representation in
/-- Build an orientation using only ordinary adjacency, connectedness and counts. -/
theorem ordinary_to_parent (hg : OrdinaryUnicyclic E) :
    ∃ p : V → V, IsUnicyclic p ∧ edgeSetOf p = E := by
  obtain ⟨⟨r⟩, ir, hs, conn, hnum⟩ := hg
  obtain ⟨q, hq, flow, hback⟩ := orient E r (fun x => conn x r)
  let S := Finset.univ.erase r
  let T := arcs q S
  have hmem (x : V) : x ∈ S ↔ x ≠ r := by simp [S]
  have hsub : T ⊆ E := arcs_sub hs (fun x hx => hq x ((hmem x).mp hx))
  have hT : T.card = 2*S.card :=
    arcs_card (fun x hx hy => hback x ((hmem x).mp hx) ((hmem _).mp hy))
  have hsc : S.card + 1 = Fintype.card V :=
    (Finset.card_erase_add_one (Finset.mem_univ r)).trans Finset.card_univ
  have hmiss : ¬ E ⊆ T := fun h => by
    have := Finset.card_le_card h
    omega
  obtain ⟨⟨a,b⟩, hab, hnot⟩ := Finset.not_subset.mp hmiss
  have hba : b ≠ a := by
    intro he
    exact ir a (he ▸ hab)
  have tr := reach (E := T) flow
    (fun x hx => arcs_iff.mpr (.inl ⟨(hmem x).mpr hx, rfl⟩))
  have connT (x : V) : ∃ n, EdgeWalk T n x a := by
    obtain ⟨n, hn⟩ := tr x
    obtain ⟨m, hm⟩ := tr a
    exact ⟨n+m, concatenate hn (reverse_walk arcs_symm hm)⟩
  obtain ⟨q', hq', flow', _⟩ := orient T a connT
  let p := fun x => if x = a then b else q' x
  have head : p a = b := if_pos rfl
  have tail : ∀ x, x ≠ a → p x = q' x := fun _ hx => if_neg hx
  have hflow := redirect flow' tail
  have h₁ : p a ≠ a := by rw [head]; exact hba
  have h₂ : p (p a) ≠ a := by
    rw [head, tail b hba]
    intro he
    have heT := hq' b hba
    rw [he] at heT
    exact hnot (arcs_symm _ _ heT)
  have huni := root_cycle hflow h₁ h₂
  have allEdges (x : V) : (x,p x) ∈ E := by
    by_cases hx : x = a
    · rw [hx, head]; exact hab
    · rw [tail x hx]; exact hsub (hq' x hx)
  have sub : edgeSetOf p ⊆ E := arcs_sub hs (fun x _ => allEdges x)
  exact ⟨p, huni, Finset.eq_of_subset_of_card_le sub
    (by rw [edgeSetOf_card huni, hnum])⟩

theorem ordinary_unicyclic_iff :
    OrdinaryUnicyclic E ↔ ∃ p : V → V, IsUnicyclic p ∧ edgeSetOf p = E := by
  constructor
  · exact ordinary_to_parent
  · rintro ⟨p, hu, rfl⟩
    exact ordinary_of_unicyclic hu

/-- Walk lengths are preserved, with no graph orientation in the left-hand side. -/
theorem edgeWalk_iff_walkLE (p : V → V) (d : ℕ) (x y : V) :
    (∃ n ≤ d, EdgeWalk (edgeSetOf p) n x y) ↔ WalkLE p d x y := by
  induction d generalizing x with
  | zero =>
    constructor
    · rintro ⟨n, hn, hw⟩
      have : n = 0 := by omega
      subst n
      exact hw
    · exact fun h => ⟨0, le_rfl, h⟩
  | succ d ih =>
    rw [WalkLE]
    constructor
    · rintro ⟨_ | n, hn, hw⟩
      · exact .inl hw
      · obtain ⟨z, hz, ht⟩ := hw
        exact .inr ⟨z, edgeSetOf_mem.mp hz, (ih z).mp ⟨n, by omega, ht⟩⟩
    · rintro (h | ⟨z, hz, ht⟩)
      · exact ⟨0, by omega, h⟩
      obtain ⟨n, hn, hw⟩ := (ih z).mpr ht
      exact ⟨n+1, by omega, by rw [EdgeWalk]; exact ⟨z, edgeSetOf_mem.mpr hz, hw⟩⟩

theorem ordinary_diam_iff (p : V → V) (d : ℕ) :
    OrdinaryDiamLE (edgeSetOf p) d ↔ DiamLE p d := by
  simp only [OrdinaryDiamLE, edgeWalk_iff_walkLE, diamLE_iff_walkLE]

/-- The diameter-three bound applies to every ordinary graph with these
properties. The witness p indexes its actual edges by the tails of the orientation. -/
theorem ordinary_diameter_three_upper (hg : OrdinaryUnicyclic E) (hd : OrdinaryDiamLE E 3) :
    ∃ p : V → V, IsUnicyclic p ∧ edgeSetOf p = E ∧ (nonleaves p).card ≤ 7 ∧
      ∃ f : Labels V, Legal f ∧ Proper p f ∧ colors p f ≤ 8 := by
  obtain ⟨p, hu, rfl⟩ := ordinary_to_parent hg
  have h := (ordinary_diam_iff p 3).mp hd
  exact ⟨p, hu, rfl, nonleaves_le_seven hu h, diameter_three_upper hu h⟩

/-- Neighbors obtained directly from the ordinary adjacency matrix. -/
noncomputable def neighbors (E : Finset (V × V)) (x : V) :=
  Finset.univ.filter fun y => (x,y) ∈ E

/-- Non-leaves by the ordinary degree test. -/
noncomputable def ordinaryNonleaves (E : Finset (V × V)) :=
  Finset.univ.filter fun x => 2 ≤ (neighbors E x).card

theorem neighbors_edgeSetOf (p : V → V) (x : V) :
    neighbors (edgeSetOf p) x =
      insert (p x) (Finset.univ.filter fun y => p y = x) := by
  ext y
  simp [neighbors, edgeSetOf_mem, eq_comm]

theorem degree_edgeSetOf (hu : IsUnicyclic p) (x : V) :
    (neighbors (edgeSetOf p) x).card =
      (Finset.univ.filter fun y => p y = x).card + 1 := by
  rw [neighbors_edgeSetOf,
    Finset.card_insert_of_not_mem (by simp [(unicyclic_no_short_cycles hu x).2])]

theorem ordinary_nonleaves_eq (hu : IsUnicyclic p) :
    ordinaryNonleaves (edgeSetOf p) = nonleaves p := by
  ext x
  rw [ordinaryNonleaves, Finset.mem_filter, degree_edgeSetOf hu, mem_nonleaves,
    Nat.succ_le_succ_iff]
  change (x ∈ Finset.univ ∧ 0 < (Finset.univ.filter fun y => p y = x).card) ↔ _
  simp [Finset.card_pos, Finset.Nonempty]

theorem ordinary_nonleaves_le_seven (hg : OrdinaryUnicyclic E) (hd : OrdinaryDiamLE E 3) :
    (ordinaryNonleaves E).card ≤ 7 := by
  obtain ⟨p, hu, rfl⟩ := ordinary_to_parent hg
  rw [ordinary_nonleaves_eq hu]
  exact nonleaves_le_seven hu ((ordinary_diam_iff p 3).mp hd)

/-! ### Independence of the orientation

An undirected edge has the same label on both adjacency entries. If p and q
represent the same ordinary graph, `reindex p q` rewrites a p-labeling in
q-coordinates by changing just the indices of the edge labels.
-/

variable {q : V → V}

/-- For adjacent x,y, the index of the edge joining them. -/
noncomputable def tailIndex (p : V → V) (x y : V) : V := if p x = y then x else y

theorem tailIndex_symm (hu : IsUnicyclic p) {x y : V} (he : (x,y) ∈ edgeSetOf p) :
    tailIndex p y x = tailIndex p x y := by
  rcases edgeSetOf_mem.mp he with hx | hy
  · subst y
    simp [tailIndex, (unicyclic_no_short_cycles hu x).2]
  · subst x
    simp [tailIndex, (unicyclic_no_short_cycles hu y).2]

/-- Ordinary weight equals the vertex label plus one label per neighbor. -/
theorem weight_as_neighbor_sum (hu : IsUnicyclic p) (f : Labels V) (x : V) :
    wt p f x = f (false,x) +
      ∑ y ∈ neighbors (edgeSetOf p) x, f (true,tailIndex p x y) := by
  rw [neighbors_edgeSetOf, Finset.sum_insert (by simp [(unicyclic_no_short_cycles hu x).2]),
    wt, Nat.add_assoc]
  have parentIndex : tailIndex p x (p x) = x := if_pos rfl
  rw [parentIndex]
  apply congrArg (f (false,x) + ·)
  apply congrArg (f (true,x) + ·)
  apply Finset.sum_congr rfl
  intro y hy
  have he := (Finset.mem_filter.mp hy).2
  rw [tailIndex_symm hu (edgeSetOf_mem.mpr (.inl he)), tailIndex, if_pos he]

/-- Map a q-coordinate to the corresponding p-coordinate. -/
noncomputable def objectIndex (p q : V → V) : Bool × V → Bool × V
  | (false,x) => (false,x)
  | (true,x) => (true,tailIndex p x (q x))

noncomputable def reindex (p q : V → V) (f : Labels V) : Labels V := f ∘ objectIndex p q

private lemma tail_change (hp : IsUnicyclic p) (same : edgeSetOf p = edgeSetOf q)
    {x y : V} (he : (x,y) ∈ edgeSetOf p) :
    tailIndex p (tailIndex q x y) (q (tailIndex q x y)) = tailIndex p x y := by
  by_cases h : q x = y
  · rw [show tailIndex q x y = x from if_pos h, h]
  · have hy : q y = x := (edgeSetOf_mem.mp (same ▸ he : (x,y) ∈ edgeSetOf q)).resolve_left h
    rw [show tailIndex q x y = y from if_neg h, hy, tailIndex_symm hp he]

theorem objectIndex_left_inverse (hp : IsUnicyclic p) (same : edgeSetOf p = edgeSetOf q) :
    Function.LeftInverse (objectIndex p q) (objectIndex q p) := by
  rintro ⟨_ | _, x⟩
  · rfl
  · simp only [objectIndex, tail_change hp same
      (edgeSetOf_mem.mpr (.inl (rfl : p x = p x)))]
    simp [tailIndex]

theorem reindex_inverse (hp : IsUnicyclic p) (same : edgeSetOf p = edgeSetOf q)
    (f : Labels V) : reindex q p (reindex p q f) = f := by
  funext a
  exact congrArg f (objectIndex_left_inverse hp same a)

private lemma legal_change (hq : IsUnicyclic q) (same : edgeSetOf p = edgeSetOf q)
    {f : Labels V} (hf : Legal f) : Legal (reindex p q f) :=
  ⟨hf.1.comp (objectIndex_left_inverse hq same.symm).injective,
    fun a => hf.2 (objectIndex p q a)⟩

theorem legal_reindex (hp : IsUnicyclic p) (hq : IsUnicyclic q)
    (same : edgeSetOf p = edgeSetOf q) (f : Labels V) :
    Legal (reindex p q f) ↔ Legal f := by
  refine ⟨fun h => ?_, legal_change hq same⟩
  have h' := legal_change hp same.symm h
  rwa [reindex_inverse hp same] at h'

theorem wt_reindex (hp : IsUnicyclic p) (hq : IsUnicyclic q)
    (same : edgeSetOf p = edgeSetOf q) (f : Labels V) :
    wt q (reindex p q f) = wt p f := by
  funext x
  rw [weight_as_neighbor_sum hq, weight_as_neighbor_sum hp, ← same]
  apply congrArg (f (false,x) + ·)
  apply Finset.sum_congr rfl
  intro y hy
  have he := (Finset.mem_filter.mp hy).2
  simp only [reindex, Function.comp_apply, objectIndex, tail_change hp same he]

theorem proper_iff_adjacent (p : V → V) (f : Labels V) :
    Proper p f ↔ ∀ x y, (x,y) ∈ edgeSetOf p → wt p f x ≠ wt p f y := by
  constructor
  · intro h x y he
    rcases edgeSetOf_mem.mp he with rfl | rfl
    · exact h x
    · exact (h y).symm
  · exact fun h x => h x _ (edgeSetOf_mem.mpr (.inl rfl))

theorem proper_reindex (hp : IsUnicyclic p) (hq : IsUnicyclic q)
    (same : edgeSetOf p = edgeSetOf q) (f : Labels V) :
    Proper q (reindex p q f) ↔ Proper p f := by
  simp only [proper_iff_adjacent, wt_reindex hp hq same, same]

theorem colors_reindex (hp : IsUnicyclic p) (hq : IsUnicyclic q)
    (same : edgeSetOf p = edgeSetOf q) (f : Labels V) :
    colors q (reindex p q f) = colors p f := by
  rw [colors, colors, wt_reindex hp hq same]

private lemma exact_change (hp : IsUnicyclic p) (hq : IsUnicyclic q)
    (same : edgeSetOf p = edgeSetOf q) {s : ℕ} (he : Exact p s) : Exact q s := by
  obtain ⟨⟨f, hl, hpr, hc⟩, low⟩ := he
  constructor
  · exact ⟨reindex p q f, (legal_reindex hp hq same f).mpr hl,
      (proper_reindex hp hq same f).mpr hpr, (colors_reindex hp hq same f).le.trans hc⟩
  · intro g hg hpr'
    exact (low (reindex q p g) ((legal_reindex hq hp same.symm g).mpr hg)
      ((proper_reindex hq hp same.symm g).mpr hpr')).trans
      (colors_reindex hq hp same.symm g).le

theorem exact_orientation_iff (hp : IsUnicyclic p) (hq : IsUnicyclic q)
    (same : edgeSetOf p = edgeSetOf q) (s : ℕ) : Exact p s ↔ Exact q s :=
  ⟨exact_change hp hq same, exact_change hq hp same.symm⟩

end LAT
