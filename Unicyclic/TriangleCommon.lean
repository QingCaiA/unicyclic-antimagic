import Unicyclic.Basic

/-! Triangles whose three vertices carry k, k and k + δ pendant edges.
The core vertices are 0,1,2 in directed cyclic order. A leaf is indexed
by its parent and a local index, and points to its parent. -/

namespace LAT.Triangle

open Finset

noncomputable def count (k δ : ℕ) (i : Fin 3) : ℕ := k + if i = 2 then δ else 0

noncomputable abbrev Leaf (k δ : ℕ) := Σ i : Fin 3, Fin (count k δ i)
noncomputable abbrev V (k δ : ℕ) := Fin 3 ⊕ Leaf k δ

noncomputable def p (k δ : ℕ) : V k δ → V k δ
  | .inl i => .inl (i + 1)
  | .inr a => .inl a.1

variable {k δ : ℕ}

theorem count_bounds (k δ : ℕ) (i : Fin 3) :
    k ≤ count k δ i ∧ count k δ i ≤ k + δ := by
  unfold count
  split <;> omega

@[simp] theorem card_leaf (k δ : ℕ) : Fintype.card (Leaf k δ) = 3 * k + δ := by
  simp [Leaf, Fintype.card_sigma, Fin.sum_univ_succ, count]
  omega

@[simp] theorem card_V (k δ : ℕ) : Fintype.card (V k δ) = 3 + (3 * k + δ) := by
  rw [Fintype.card_sum, Fintype.card_fin, card_leaf]

noncomputable def base (f : Labels (V k δ)) (i : Fin 3) : ℕ :=
  f (false, .inl i) + f (true, .inl i) + f (true, .inl (i + 2))

noncomputable def arm (f : Labels (V k δ)) (i : Fin 3) (j : Fin (count k δ i)) : ℕ :=
  f (true, .inr ⟨i,j⟩)

noncomputable def W (f : Labels (V k δ)) (i : Fin 3) : ℕ := wt (p k δ) f (.inl i)

theorem W_eq (f : Labels (V k δ)) (i : Fin 3) :
    W f i = base f i + ∑ j, arm f i j := by
  have hp : ∀ j : Fin 3, j + 1 = i ↔ j = i + 2 := by
    fin_cases i <;> decide
  unfold W wt
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [p, Sum.inl.injEq, hp, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [← Finset.ite_sum_zero, arm, base, add_assoc]

theorem wt_leaf (f : Labels (V k δ)) (a : Leaf k δ) :
    wt (p k δ) f (.inr a) = f (false, .inr a) + f (true, .inr a) := by
  simp [wt, Finset.sum_filter, Fintype.sum_sum_type, p]

theorem core_inj {f : Labels (V k δ)} (hp : Proper (p k δ) f) :
    Function.Injective (W f) := by
  intro i j hij
  by_contra hne
  have h : ∀ a b : Fin 3, a ≠ b → a + 1 = b ∨ b + 1 = a := by decide
  rcases h i j hne with he | he
  · apply hp (.inl i)
    change W f i = W f (i + 1)
    rw [he, hij]
  · apply hp (.inl j)
    change W f j = W f (j + 1)
    rw [he, hij]

theorem core_subset (f : Labels (V k δ)) :
    univ.image (W f) ⊆ univ.image (wt (p k δ) f) := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact mem_image.mpr ⟨.inl i, mem_univ _, rfl⟩

theorem at_least_three (f : Labels (V k δ)) (hp : Proper (p k δ) f) :
    3 ≤ colors (p k δ) f := by
  have h := card_le_card (core_subset f)
  rw [card_image_of_injective _ (core_inj hp), card_univ, Fintype.card_fin] at h
  exact h

theorem proper_of_core (f : Labels (V k δ))
    (hi : Function.Injective (W f))
    (hl : ∀ a : Leaf k δ, wt (p k δ) f (.inr a) ≠ W f a.1) :
    Proper (p k δ) f := by
  rintro (i|a)
  · have h : ∀ i : Fin 3, i ≠ i + 1 := by decide
    exact fun he => h i (hi he)
  · exact hl a

theorem at_most_three (f : Labels (V k δ))
    (hl : ∀ a : Leaf k δ, ∃ i, W f i = wt (p k δ) f (.inr a)) :
    colors (p k δ) f ≤ 3 := by
  have hs : univ.image (wt (p k δ) f) ⊆ univ.image (W f) := by
    intro w hw
    obtain ⟨i|a, -, rfl⟩ := mem_image.mp hw
    · exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    · obtain ⟨i, hi⟩ := hl a
      exact mem_image.mpr ⟨i, mem_univ _, hi⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

theorem no_two (u : Fin 3 → Fin 2) (h : ∀ i, u i ≠ u (i + 1)) : False := by
  have hj : Function.Injective u := by
    intro i j he
    by_contra hne
    have alt : ∀ a b : Fin 3, a ≠ b → a + 1 = b ∨ b + 1 = a := by decide
    rcases alt i j hne with e | e
    · exact h i (by rw [e, he])
    · exact h j (by rw [e, he])
  have absurd := Fintype.card_le_of_injective u hj
  simp at absurd

/-- Attach each leaf a to the triangle vertex r a. The structure proof
is independent of any restrictions on how the leaves are distributed. -/
noncomputable def rooted {L : Type} (r : L → Fin 3) : Fin 3 ⊕ L → Fin 3 ⊕ L
  | .inl i => .inl (i + 1)
  | .inr a => .inl (r a)

section Structure
variable {L : Type} (r : L → Fin 3)

theorem rooted_three_chromatic : ThreeChromatic (rooted r) := by
  constructor
  · refine ⟨Sum.elim id (fun a => (r a) + 1), ?_⟩
    have h : ∀ i : Fin 3, i ≠ i + 1 := by decide
    rintro (i | a)
    · exact h i
    · exact (h (r a)).symm
  · rintro ⟨u, hu⟩
    exact no_two (fun i => u (.inl i)) (fun i => hu (.inl i))

theorem rooted_unicyclic : IsUnicyclic (rooted r) := by
  refine ⟨.inl 0, 3, by decide, rfl, ?_, ?_⟩
  · have h : ∀ i : Fin 3, (rooted r)^[i.val] (.inl 0) = .inl i := by
      intro i
      fin_cases i <;> rfl
    intro i j he
    simp only [h, Sum.inl.injEq] at he
    exact he
  · have h : ∀ i : Fin 3, ∃ m : ℕ, (rooted r)^[m] (.inl i) = .inl 0 := by
      intro i
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
    rintro (i | a)
    · exact h i
    · obtain ⟨m, hm⟩ := h (r a)
      exact ⟨m + 1, hm⟩

theorem rooted_diameter : DiamLE (rooted r) 3 := by
  have core : ∀ v, ∃ n : ℕ, n ≤ 1 ∧ ∃ i : Fin 3, (rooted r)^[n] v = .inl i := by
    rintro (i | a)
    · exact ⟨0, by decide, i, rfl⟩
    · exact ⟨1, by decide, (r a), rfl⟩
  intro u v
  obtain ⟨n, hn, i, hi⟩ := core u
  obtain ⟨m, hm, j, hj⟩ := core v
  have alt : ∀ a b : Fin 3, a = b ∨ a + 1 = b ∨ b + 1 = a := by decide
  rcases alt i j with he | he | he
  · exact ⟨n, m, by omega, by rw [hi, hj, he]⟩
  · refine ⟨n + 1, m, by omega, ?_⟩
    rw [Function.iterate_succ_apply', hi, hj, rooted, he]
  · refine ⟨n, m + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', hi, hj, rooted, he]

end Structure

/-- T(a,b,d) with arbitrary nonnegative leaf counts, including zero. -/
noncomputable def T (a b d : ℕ) : Fin 3 ⊕ Fin a ⊕ Fin b ⊕ Fin d → Fin 3 ⊕ Fin a ⊕ Fin b ⊕ Fin d :=
  rooted (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2)))

theorem T_structure (a b d : ℕ) :
    IsUnicyclic (T a b d) ∧ ThreeChromatic (T a b d) ∧ DiamLE (T a b d) 3 ∧
    Fintype.card (Fin 3 ⊕ Fin a ⊕ Fin b ⊕ Fin d) = 3 + a + b + d := by
  unfold T
  refine ⟨rooted_unicyclic _, rooted_three_chromatic _, rooted_diameter _, ?_⟩
  simp [add_assoc]

theorem p_eq_rooted (k δ : ℕ) : p k δ = rooted (fun a : Leaf k δ => a.1) := by
  funext v
  cases v <;> rfl

theorem three_chromatic (k δ : ℕ) : ThreeChromatic (p k δ) := by
  rw [p_eq_rooted]
  exact rooted_three_chromatic _

theorem unicyclic (k δ : ℕ) : IsUnicyclic (p k δ) := by
  rw [p_eq_rooted]
  exact rooted_unicyclic _

theorem diameter (k δ : ℕ) : DiamLE (p k δ) 3 := by
  rw [p_eq_rooted]
  exact rooted_diameter _

end LAT.Triangle
