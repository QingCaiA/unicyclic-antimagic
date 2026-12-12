import Unicyclic.TriangleCommon

/-! The four small cases, checked by reduction in the Lean kernel. -/

namespace LAT.Triangle

/-- The first three entries correspond to the triangle. The remaining
entries are in parent order. The outgoing edge order is xy, yz, xz. -/
noncomputable def table (k δ : ℕ) (vs es : List ℕ) : Labels (V k δ)
  | (b, .inl i) => (if b then es else vs).getD i.val 0
  | (b, .inr a) => (if b then es else vs).getD (3 + a.1.val * k + a.2.val) 0

noncomputable def f10 := table 1 0 [4,5,6,11,12,8] [1,3,2,7,9,10]
noncomputable def f11 := table 1 1 [1,2,14,12,6,11,7] [3,5,4,8,10,9,13]
noncomputable def f20 := table 2 0 [2,4,18,17,15,16,14,12,13] [1,5,3,7,9,6,8,10,11]
noncomputable def f21 := table 2 1 [2,8,16,20,19,18,17,10,11,12] [1,9,7,5,6,3,4,15,14,13]

noncomputable def Certificate {k δ : ℕ} (f : Labels (V k δ)) (x y z : ℕ) : Prop :=
  Legal f ∧ Proper (p k δ) f ∧ colors (p k δ) f ≤ 3 ∧
  W f 0 = x ∧ W f 1 = y ∧ W f 2 = z

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem small_10 : Certificate f10 14 18 21 := by
  unfold Certificate Legal Proper Function.Injective
  decide +kernel

theorem small_11 : Certificate f11 16 20 45 := by
  unfold Certificate Legal Proper Function.Injective
  decide +kernel

theorem small_20 : Certificate f20 22 24 47 := by
  unfold Certificate Legal Proper Function.Injective
  decide +kernel

theorem small_21 : Certificate f21 21 25 74 := by
  unfold Certificate Legal Proper Function.Injective
  decide +kernel

theorem Certificate.exact_three {k δ x y z : ℕ} {f : Labels (V k δ)}
    (h : Certificate f x y z) : Exact (p k δ) 3 :=
  ⟨⟨f, h.1, h.2.1, h.2.2.1⟩, fun g _ hg => at_least_three g hg⟩

theorem small_exact (k δ : ℕ) (hk : 0 < k) (hk' : k < 3) (hd : δ ≤ 1) :
    Exact (p k δ) 3 := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl <;>
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl
  · exact small_10.exact_three
  · exact small_11.exact_three
  · exact small_20.exact_three
  · exact small_21.exact_three

end LAT.Triangle
