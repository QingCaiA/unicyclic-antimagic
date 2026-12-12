import Unicyclic.TriangleLower
import Unicyclic.TriangleUpper
import Unicyclic.TriangleSmall
import Unicyclic.TriangleCopies
import Unicyclic.TriangleTransport

/-!
The threshold on the two families, two explicit witnesses and the negation of
the connected assertion of Lau's Conjecture 3.1 (arXiv:2612.16288v1).
The independent construction for s = 3 is `LAT.Triangle.exact_copies`.
-/

namespace LAT.Triangle

/-- The block presentation T(k,k,k+δ) and the indexed presentation p(k,δ)
describe the same graph. The correspondence preserves every parent edge. -/
noncomputable def reindex (k δ : ℕ) : Fin 3 ⊕ Fin k ⊕ Fin k ⊕ Fin (k + δ) → V k δ
  | .inl i => .inl i
  | .inr (.inl a) => .inr ⟨0,a⟩
  | .inr (.inr (.inl a)) => .inr ⟨1,a⟩
  | .inr (.inr (.inr a)) => .inr ⟨2,a⟩

theorem reindex_graph (k δ : ℕ) :
    Function.Bijective (reindex k δ) ∧
    ∀ v, reindex k δ (T k k (k + δ) v) = p k δ (reindex k δ v) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (a|a|a|a) (b|b|b|b) h <;> simp [reindex] at h ⊢ <;> exact h
  · rintro (i|⟨i,a⟩)
    · exact ⟨.inl i, rfl⟩
    · fin_cases i
      · exact ⟨.inr (.inl a), rfl⟩
      · exact ⟨.inr (.inr (.inl a)), rfl⟩
      · exact ⟨.inr (.inr (.inr a)), rfl⟩
  · rintro (a|a|a|a) <;> rfl

theorem exact_family (k δ : ℕ) (hk : 0 < k) (hd : δ ≤ 1) :
    Exact (p k δ) (if k < 3 then 3 else 4) := by
  split
  · exact small_exact k δ hk (by omega) hd
  · have hk' : 3 ≤ k := by omega
    exact ⟨⟨four k δ, four_certificate hk' hd⟩, fun _ => at_least_four hk' hd⟩

theorem exact_T (k δ : ℕ) (hk : 0 < k) (hd : δ ≤ 1) :
    Exact (T k k (k + δ)) (if k < 3 then 3 else 4) := by
  obtain ⟨hb, he⟩ := reindex_graph k δ
  exact exact_relabel (Equiv.ofBijective (reindex k δ) hb) he (exact_family k δ hk hd)

/-- Structure of all the graphs in the two families, including the
two small exceptions for each choice of δ. -/
theorem classification (k δ : ℕ) (hk : 0 < k) (hd : δ ≤ 1) :
    IsUnicyclic (p k δ) ∧ ThreeChromatic (p k δ) ∧ DiamLE (p k δ) 3 ∧
      Exact (p k δ) (if k < 3 then 3 else 4) :=
  ⟨unicyclic k δ, three_chromatic k δ, diameter k δ, exact_family k δ hk hd⟩

/-- Explicit 12-vertex witness. The first three edge labels are xy, yz, xz. -/
theorem example_12 :
    Fintype.card (V 3 0) = 12 ∧ Exact (p 3 0) 4 ∧
    four 3 0 = table 3 0 [1,2,3,24,23,22,21,20,19,18,17,16]
      [4,6,5,7,8,9,10,11,12,13,14,15] ∧
    Legal (four 3 0) ∧ Proper (p 3 0) (four 3 0) ∧
    W (four 3 0) 0 = 34 ∧ W (four 3 0) 1 = 45 ∧ W (four 3 0) 2 = 56 ∧
    ∀ a, wt (p 3 0) (four 3 0) (.inr a) = 31 := by
  obtain ⟨hl,hp,-⟩ := four_certificate (k := 3) (δ := 0) (by decide) (by decide)
  refine ⟨by rw [card_V], exact_family 3 0 (by decide) (by decide),
    ?_, hl, hp, ?_, ?_, ?_, ?_⟩
  · apply funext
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a
    rw [four_leaf, card_V]

/-- Explicit 13-vertex witness in the figure. -/
theorem example_13 :
    Fintype.card (V 3 1) = 13 ∧ Exact (p 3 1) 4 ∧
    four 3 1 = table 3 1 [1,2,3,26,25,24,23,22,21,20,19,18,17]
      [4,6,5,7,8,9,10,11,12,13,14,15,16] ∧
    Legal (four 3 1) ∧ Proper (p 3 1) (four 3 1) ∧
    W (four 3 1) 0 = 34 ∧ W (four 3 1) 1 = 45 ∧ W (four 3 1) 2 = 72 ∧
    ∀ a, wt (p 3 1) (four 3 1) (.inr a) = 33 := by
  obtain ⟨hl,hp,-⟩ := four_certificate (k := 3) (δ := 1) (by decide) (by decide)
  refine ⟨by rw [card_V], exact_family 3 1 (by decide) (by decide),
    ?_, hl, hp, ?_, ?_, ?_, ?_⟩
  · apply funext
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro a
    rw [four_leaf, card_V]

theorem leaf_sum_13 {f : Labels (V 3 1)} (h : Legal f) :
    (∑ a : Leaf 3 1, wt (p 3 1) f (.inr a)) ≤ 330 := by
  have hu := leaf_sum_upper h
  rw [card_leaf, card_V] at hu
  exact hu

theorem conjecture_3_1_false :
    ¬ ∀ (U : Type) [Fintype U] [DecidableEq U] (q : U → U),
      IsUnicyclic q → ThreeChromatic q → Exact q 3 := by
  intro claim
  obtain ⟨f, hl, hp, hc⟩ :=
    (claim (V 3 1) (p 3 1) (unicyclic 3 1) (three_chromatic 3 1)).1
  obtain ⟨i, _, _, _, _, h32, _, _, _, h36⟩ := obstruction_13 hl hp hc
  omega

/-- Even the special case of equally sized identical components would
imply the connected assertion by taking one copy. -/
theorem conjecture_unions_false :
    ¬ ∀ (U : Type) [Fintype U] [DecidableEq U] (q : U → U),
      IsUnicyclic q → ThreeChromatic q → ∀ c : ℕ, 0 < c → Exact (copies q c) 3 := by
  intro claim
  apply conjecture_3_1_false
  intro U _ _ q hq hc
  let e : U ≃ Fin 1 × U :=
    { toFun := fun u => (0, u)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨i,u⟩
        fin_cases i
        rfl }
  exact exact_relabel e (fun _ => rfl) (claim U q hq hc 1 (by decide))

end LAT.Triangle
