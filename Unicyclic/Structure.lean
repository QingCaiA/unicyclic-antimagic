import Unicyclic.DiameterGeometry

/-!
The graph with a triangle, spokes and pendant pairs is presented by its
parent function. The proofs here depend only on the shape of the graph,
not on any labeling or bound on the group sizes.
-/

namespace LAT

variable {U : Type} [Fintype U] (m : ℕ) (h : U → ℕ)

/-- The orbit of the first triangle vertex visits precisely the three
triangle vertices on its first trip and attracts every vertex. -/
theorem parent_triangle_cycle :
    (parent m h)^[3] (tri m h 0) = tri m h 0 ∧
    (∀ i : Fin 3, (parent m h)^[i.val] (tri m h 0) = tri m h i) ∧
    (∀ v, ∃ k : ℕ, (parent m h)^[k] v = tri m h 0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · have trav (i : Fin 3) : ∃ k : ℕ, (parent m h)^[k] (tri m h i) = tri m h 0 := by
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    rintro (i | u | ⟨i, j⟩ | ⟨u, j, b⟩)
    · exact trav i
    · exact ⟨1, rfl⟩
    · obtain ⟨k, hk⟩ := trav i
      exact ⟨k+1, hk⟩
    · exact ⟨2, rfl⟩

theorem parent_cycle_length : HasCycleLength (parent m h) 3 := by
  obtain ⟨hr, ht, flow⟩ := parent_triangle_cycle m h
  refine ⟨tri m h 0, by decide, hr, ?_, flow⟩
  intro i j he
  change (parent m h)^[i.val] (tri m h 0) = (parent m h)^[j.val] (tri m h 0) at he
  rw [ht, ht] at he
  exact Sum.inl.inj he

theorem parent_unicyclic : IsUnicyclic (parent m h) :=
  isUnicyclic_iff_cycle_length.mpr ⟨3, parent_cycle_length m h⟩

/-- Only the three triangle vertices can return to themselves. -/
theorem parent_periodic_iff (v : Node m h) :
    (∃ k : ℕ, 0 < k ∧ (parent m h)^[k] v = v) ↔ ∃ i, v = tri m h i := by
  have stable (i : Fin 3) (k : ℕ) :
      ∃ j, (parent m h)^[k] (tri m h i) = tri m h j := by
    induction k generalizing i with
    | zero => exact ⟨i, rfl⟩
    | succ k ih => exact ih (i+1)
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨t, ht⟩ := (parent_triangle_cycle m h).2.2 v
    obtain ⟨i, hi⟩ := stable 0 (t*k-t)
    rw [← ht, ← Function.iterate_add_apply, Nat.sub_add_cancel
      (Nat.le_mul_of_pos_right t hk), Nat.mul_comm, Function.iterate_mul,
      Function.iterate_fixed he] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    refine ⟨3, by decide, ?_⟩
    fin_cases i <;> rfl

theorem parent_three_chromatic : ThreeChromatic (parent m h) := by
  constructor
  · let col : Node m h → Fin 3
      | .inl i => i
      | .inr (.inl _) => 1
      | .inr (.inr (.inl ⟨i, _⟩)) => i + 1
      | .inr (.inr (.inr _)) => 0
    have ne : ∀ i : Fin 3, i ≠ i+1 := by decide
    refine ⟨col, ?_⟩
    rintro (i | u | ⟨i, j⟩ | ⟨u, j, b⟩)
    · exact ne i
    · exact (ne 0).symm
    · exact (ne i).symm
    · exact ne 0
  · rintro ⟨col, hc⟩
    have tri_ne : ∀ a b c : Fin 2, a ≠ b → b ≠ c → c ≠ a → False := by decide
    exact tri_ne (col (tri m h 0)) (col (tri m h 1)) (col (tri m h 2))
      (hc (tri m h 0)) (hc (tri m h 1)) (hc (tri m h 2))

/-- The first triangle vertex is within two undirected steps of every vertex. -/
theorem parent_radius_two (v : Node m h) :
    WalkLE (parent m h) 2 v (tri m h 0) := by
  apply (walkLE_iff _ _ _).mpr
  have near (i : Fin 3) :
      ∃ a b : ℕ, a + b ≤ 1 ∧ (parent m h)^[a] (tri m h i) = (parent m h)^[b] (tri m h 0) := by
    fin_cases i
    · exact ⟨0, 0, by decide, rfl⟩
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 0, by decide, rfl⟩
  rcases v with (i | u | ⟨i, j⟩ | ⟨u, j, b⟩)
  · obtain ⟨a, b, hab, he⟩ := near i
    exact ⟨a, b, by omega, he⟩
  · exact ⟨1, 0, by decide, rfl⟩
  · obtain ⟨a, b, hab, he⟩ := near i
    exact ⟨a+1, b, by omega, he⟩
  · exact ⟨2, 0, by decide, rfl⟩

theorem parent_diam_le_four : DiamLE (parent m h) 4 := by
  intro x y
  obtain ⟨a, b, hab, hx⟩ := (walkLE_iff _ _ _).mp (parent_radius_two m h x)
  obtain ⟨i, j, hij, hy⟩ := (walkLE_iff _ _ _).mp (parent_radius_two m h y)
  refine ⟨j+a, b+i, by omega, ?_⟩
  rw [Function.iterate_add_apply, hx, Function.iterate_add_apply _ b i,
    hy, ← Function.iterate_add_apply, Nat.add_comm j b, Function.iterate_add_apply]

/-- Two designated leaves on distinct hubs are at distance exactly four. -/
theorem parent_hub_leaves_distance {u v : U} (hne : u ≠ v)
    (a : Fin (h u)) (b : Fin (h v)) (e f : Bool) :
    WalkLE (parent m h) 4 (hl m h u a e) (hl m h v b f) ∧
    ¬ WalkLE (parent m h) 3 (hl m h u a e) (hl m h v b f) := by
  constructor
  · exact (diamLE_iff_walkLE _).mp (parent_diam_le_four m h) _ _
  rw [walkLE_iff]
  rintro ⟨i, j, hij, he⟩
  have opts : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨
      (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
      (i = 3 ∧ j = 0) := by omega
  rcases opts with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hne (congrArg Sigma.fst (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj he))))
  · cases Sum.inr.inj he
  · contradiction
  · contradiction
  · cases Sum.inr.inj he
  · exact hne (Sum.inl.inj (Sum.inr.inj he))
  all_goals contradiction

theorem parent_not_diam_le_three (hh : ∀ u, 0 < h u) (h2 : 2 ≤ Fintype.card U) :
    ¬ DiamLE (parent m h) 3 := by
  intro hd
  obtain ⟨u, v, hne⟩ := Fintype.one_lt_card_iff.mp h2
  have hfar := parent_hub_leaves_distance m h hne ⟨0, hh u⟩ ⟨0, hh v⟩ false false
  exact hfar.2 ((diamLE_iff_walkLE _).mp hd _ _)

end LAT
