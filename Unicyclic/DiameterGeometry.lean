import Unicyclic.Basic
import Mathlib.Logic.Function.Iterate

/-!
This file compares the common-ancestor formulation of distance with undirected
walks. On a connected unicyclic graph every vertex points toward the cycle.
The non-leaves are precisely the vertices in the image of that parent map.
-/

namespace LAT

/-- There is an undirected walk from `x` to `y` of length at most `n`. -/
noncomputable def WalkLE {V : Type} (p : V → V) : ℕ → V → V → Prop
  | 0, x, y => x = y
  | n + 1, x, y => x = y ∨ ∃ z, (p x = z ∨ p z = x) ∧ WalkLE p n z y

variable {V : Type} {p : V → V}

theorem walkLE_iff (n : ℕ) (x y : V) :
    WalkLE p n x y ↔ ∃ i j : ℕ, i + j ≤ n ∧ p^[i] x = p^[j] y := by
  induction n generalizing x y with
  | zero =>
    constructor
    · exact fun h => ⟨0, 0, by omega, h⟩
    · rintro ⟨i, j, hij, he⟩
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst i j
      exact he
  | succ n ih =>
    rw [WalkLE]
    constructor
    · rintro (h | ⟨z, hz, hw⟩)
      · exact ⟨0, 0, by omega, h⟩
      obtain ⟨i, j, hij, he⟩ := (ih z y).mp hw
      rcases hz with rfl | rfl
      · exact ⟨i+1, j, by omega, he⟩
      · cases i with
        | zero =>
          exact ⟨0, j+1, by omega, by rw [Function.iterate_succ_apply']; exact congrArg p he⟩
        | succ i => exact ⟨i, j, by omega, he⟩
    · rintro ⟨i, j, hij, he⟩
      cases i with
      | succ i =>
        exact .inr ⟨p x, .inl rfl, (ih _ _).mpr ⟨i, j, by omega, he⟩⟩
      | zero =>
        cases j with
        | zero => exact .inl he
        | succ j =>
          rw [Function.iterate_succ_apply'] at he
          exact .inr ⟨p^[j] y, .inr he.symm, (ih _ _).mpr ⟨0, j, by omega, rfl⟩⟩

theorem diamLE_iff_walkLE (n : ℕ) :
    DiamLE p n ↔ ∀ x y, WalkLE p n x y := by
  simp only [DiamLE, walkLE_iff]

/-- The orientation has neither loops nor two-cycles. -/
theorem unicyclic_no_short_cycles (hu : IsUnicyclic p) (x : V) :
    p x ≠ x ∧ p (p x) ≠ x := by
  obtain ⟨r, n, hn, _, inj, flow⟩ := hu
  obtain ⟨k, hk⟩ := flow x
  have transfer {j : ℕ} (hj : j < n) (hpos : 0 < j) (he : p^[j] x = x) : False := by
    have hroot : p^[j] r = r := by
      rw [← hk, ← Function.iterate_add_apply, Nat.add_comm,
        Function.iterate_add_apply, he]
    have heq : (⟨j, hj⟩ : Fin n) = ⟨0, by omega⟩ := inj hroot
    exact hpos.ne' (congrArg Fin.val heq)
  exact ⟨fun h => transfer (j := 1) (by omega) (by omega) h,
    fun h => transfer (j := 2) (by omega) (by omega) h⟩

variable [Fintype V] [DecidableEq V]

/-- Every vertex has the edge to its parent. A non-leaf also has an incoming edge. -/
noncomputable def nonleaves (p : V → V) : Finset V := Finset.univ.image p

theorem mem_nonleaves {x : V} : x ∈ nonleaves p ↔ ∃ y, p y = x := by
  simp [nonleaves]

/-- For the cycle length `n`, the vertices fixed by the `n`th iterate. -/
noncomputable def cycleVertices (p : V → V) (n : ℕ) : Finset V :=
  Finset.univ.filter fun v => p^[n] v = v

namespace Diameter

variable {n : ℕ} {x y u v : V}

private lemma mem_core : x ∈ cycleVertices p n ↔ p^[n] x = x := by
  simp [cycleVertices]

private lemma forward (hx : x ∈ cycleVertices p n) (i : ℕ) : p^[i] x ∈ cycleVertices p n := by
  rw [mem_core, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
    mem_core.mp hx]

private lemma step (hx : x ∈ cycleVertices p n) : p x ∈ cycleVertices p n :=
  forward hx 1

/-- A ball of radius `d` covers at most `2*d+1` cycle vertices. Applying `p^[d]`
to the cycle is injective and sends such a ball into a forward orbit segment. -/
private lemma window {d : ℕ} (hd : d ≤ n) (u : V)
    (cover : ∀ y ∈ cycleVertices p n, ∃ i j : ℕ, i + j ≤ d ∧ p^[i] u = p^[j] y) :
    (cycleVertices p n).card ≤ 2*d+1 := by
  have recover (v : V) (hv : v ∈ cycleVertices p n) :
      p^[n-d] (p^[d] v) = v := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hd, mem_core.mp hv]
  have inj : Set.InjOn (p^[d]) (↑(cycleVertices p n) : Set V) := by
    intro a ha b hb he
    exact (recover a ha).symm.trans ((congrArg (p^[n-d]) he).trans (recover b hb))
  have sub : (cycleVertices p n).image (p^[d]) ⊆
      (Finset.range (2*d+1)).image (fun k => p^[k] u) := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, j, hij, he⟩ := cover y hy
    refine Finset.mem_image.mpr ⟨d-j+i, Finset.mem_range.mpr (by omega), ?_⟩
    change p^[d-j+i] u = p^[d] y
    rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega : j ≤ d)]
  calc
    _ = ((cycleVertices p n).image (p^[d])).card := (Finset.card_image_iff.mpr inj).symm
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (Finset.range (2*d+1)).card := Finset.card_image_le
    _ = _ := Finset.card_range _

/-- From a child of an off-cycle vertex, the first two steps of any
common-ancestor witness to a cycle vertex must be upward. -/
private lemma strip_two (hd : DiamLE p 3) (h : p u ∉ cycleVertices p n)
    (y : V) (hy : y ∈ cycleVertices p n) :
    ∃ i j : ℕ, i + j ≤ 1 ∧ p^[i] (p (p u)) = p^[j] y := by
  obtain ⟨i, j, hij, he⟩ := hd u y
  have hc : p^[i] u ∈ cycleVertices p n := he.symm ▸ forward hy j
  cases i with
  | zero => exact (h (step hc)).elim
  | succ i =>
    cases i with
    | zero => exact (h hc).elim
    | succ i => exact ⟨i, j, by omega, he⟩

/-- Every off-cycle non-leaf points to the cycle. Otherwise all cycle
vertices would be the same next parent. -/
private lemma attaches (hd : DiamLE p 3) {r : V} (hr : r ∈ cycleVertices p n)
    (hne : p r ≠ r) (h : p u ∉ cycleVertices p n) : p (p u) ∈ cycleVertices p n := by
  by_contra hout
  have single (y : V) (hy : y ∈ cycleVertices p n) : p (p (p u)) = y := by
    obtain ⟨i, j, hij, he⟩ := strip_two hd h y hy
    have hpos : 0 < i := by
      by_contra! hzero
      have hi : i = 0 := by omega
      subst i
      change p (p u) = p^[j] y at he
      exact hout (he.symm ▸ forward hy j)
    have hi : i = 1 := by omega
    have hj : j = 0 := by omega
    subst i j
    exact he
  exact hne ((single _ (step hr)).symm.trans (single r hr))

private lemma short_arms (hd : DiamLE p 3) {r : V} (hr : r ∈ cycleVertices p n)
    (hne : p r ≠ r) (hu : p u ∉ cycleVertices p n) (hv : p v ∉ cycleVertices p n)
    {i j : ℕ} (hij : i + j ≤ 3) (he : p^[i] u = p^[j] v) : i ≤ 1 := by
  by_contra! hi
  have hc : p^[i] u ∈ cycleVertices p n := by
    have hstep := forward (attaches hd hr hne hu) (i-2)
    change p^[i-2+2] u ∈ cycleVertices p n at hstep
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ i)] at hstep
  rw [he] at hc
  obtain hj | hj : j = 0 ∨ j = 1 := by omega
  · subst j
    exact hv (step hc)
  · subst j
    exact hv hc

/-- Two distinct off-cycle non-leaves would have children at distance at least four. -/
private lemma unique_parent (hd : DiamLE p 3) {r : V} (hr : r ∈ cycleVertices p n)
    (hne : p r ≠ r) (hu : p u ∉ cycleVertices p n) (hv : p v ∉ cycleVertices p n) :
    p u = p v := by
  obtain ⟨i, j, hij, he⟩ := hd u v
  have hi := short_arms hd hr hne hu hv hij he
  have hj := short_arms hd hr hne hv hu (by omega : j+i ≤ 3) he.symm
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact congrArg p he
    · exact (hu ((congrArg p he).symm ▸ attaches hd hr hne hv)).elim
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact (hv (congrArg p he ▸ attaches hd hr hne hu)).elim
    · exact he

end Diameter

open Diameter in
/-- At most seven vertices of a diameter-three unicyclic graph are non-leaves.
If there is an off-cycle non-leaf, the sharper bound is four. -/
theorem nonleaves_le_seven (hu : IsUnicyclic p) (hd : DiamLE p 3) :
    (nonleaves p).card ≤ 7 := by
  have hnfix := unicyclic_no_short_cycles hu
  obtain ⟨r, n, hn, hr, _, _⟩ := hu
  have hroot : r ∈ cycleVertices p n := mem_core.mpr hr
  by_cases sub : nonleaves p ⊆ cycleVertices p n
  · exact (Finset.card_le_card sub).trans
      (window (d := 3) hn r (fun y _ => hd r y))
  obtain ⟨x, hx, hout⟩ := Finset.not_subset.mp sub
  obtain ⟨u, rfl⟩ := mem_nonleaves.mp hx
  have small : (cycleVertices p n).card ≤ 3 :=
    window (d := 1) (by omega) (p (p u)) (strip_two hd hout)
  have sub' : nonleaves p ⊆ insert (p u) (cycleVertices p n) := by
    intro y hy
    obtain ⟨v, rfl⟩ := mem_nonleaves.mp hy
    by_cases hv : p v ∈ cycleVertices p n
    · exact Finset.mem_insert_of_mem hv
    · exact Finset.mem_insert.mpr (.inl (unique_parent hd hroot (hnfix r).1 hv hout))
  have hcard := (Finset.card_le_card sub').trans (Finset.card_insert_le _ _)
  omega

/-- The same witness as in `IsUnicyclic`, with cycle length exposed. -/
noncomputable def HasCycleLength (p : V → V) (n : ℕ) : Prop :=
  ∃ r, 3 ≤ n ∧ p^[n] r = r ∧ Function.Injective (fun i : Fin n => p^[i.val] r) ∧
    ∀ v, ∃ k : ℕ, p^[k] v = r

omit [Fintype V] [DecidableEq V] in
theorem isUnicyclic_iff_cycle_length :
    IsUnicyclic p ↔ ∃ n, HasCycleLength p n := by
  exact ⟨fun ⟨r, n, h⟩ => ⟨n, r, h⟩, fun ⟨n, r, h⟩ => ⟨r, n, h⟩⟩

variable {n : ℕ}

open Diameter in
/-- A vertex fixed by the n-th iterate really is one of the n cycle points. -/
theorem cycle_vertices_card (hc : HasCycleLength p n) : (cycleVertices p n).card = n := by
  obtain ⟨r, hn, hr, inj, flow⟩ := hc
  have image : cycleVertices p n = Finset.univ.image (fun i : Fin n => p^[i.val] r) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := flow x
      let a := k*n-k
      have hax : p^[a] r = x := by
        rw [← hk, ← Function.iterate_add_apply,
          show a+k = k*n from Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega)),
          Nat.mul_comm, Function.iterate_mul, Function.iterate_fixed (mem_core.mp hx)]
      refine Finset.mem_image.mpr
        ⟨⟨a%n, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
      change p^[a%n] r = x
      calc
        _ = p^[a%n] ((p^[n])^[a/n] r) := by rw [Function.iterate_fixed hr]
        _ = p^[a] r := by
          rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]
        _ = x := hax
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact forward (mem_core.mpr hr) _
  rw [image, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]

open Diameter in
theorem cycle_length_le_seven (hc : HasCycleLength p n) (hd : DiamLE p 3) : n ≤ 7 := by
  have hcard := cycle_vertices_card hc
  obtain ⟨r, hn, _⟩ := hc
  exact hcard.symm.le.trans (window (d := 3) hn r (fun y _ => hd r y))

open Diameter in
/-- At depth two or greater, the first two upward steps leave only one step
to cover the cycle. This can happen only for a triangle. -/
theorem depth_one_of_long_cycle (hc : HasCycleLength p n) (hd : DiamLE p 3)
    (hlong : 4 ≤ n) (v : V) : p v ∈ cycleVertices p n := by
  by_contra hout
  have small : (cycleVertices p n).card ≤ 3 :=
    window (d := 1) (by omega) (p (p v)) (strip_two hd hout)
  rw [cycle_vertices_card hc] at small
  omega

open Diameter in
theorem depth_at_most_two (hc : HasCycleLength p n) (hd : DiamLE p 3) (v : V) :
    p (p v) ∈ cycleVertices p n := by
  have hu := isUnicyclic_iff_cycle_length.mpr ⟨n, hc⟩
  obtain ⟨r, _, hr, _⟩ := hc
  by_cases h : p v ∈ cycleVertices p n
  · exact step h
  · exact attaches hd (mem_core.mpr hr) (unicyclic_no_short_cycles hu r).1 h

open Diameter in
theorem unique_offcycle_nonleaf (hc : HasCycleLength p n) (hd : DiamLE p 3)
    {x y : V} (hx : x ∈ nonleaves p) (hy : y ∈ nonleaves p)
    (hxc : x ∉ cycleVertices p n) (hyc : y ∉ cycleVertices p n) : x = y := by
  have hu := isUnicyclic_iff_cycle_length.mpr ⟨n, hc⟩
  obtain ⟨r, _, hr, _⟩ := hc
  obtain ⟨u, rfl⟩ := mem_nonleaves.mp hx
  obtain ⟨v, rfl⟩ := mem_nonleaves.mp hy
  exact unique_parent hd (mem_core.mpr hr) (unicyclic_no_short_cycles hu r).1 hxc hyc

end LAT
