import Unicyclic.Results

namespace LAT

/-- Disjoint union, with different finite vertex types allowed for the components. -/
noncomputable def unionParent {c : ℕ} {V : Fin c → Type}
    (p : ∀ i, V i → V i) (x : Σ i, V i) : Σ i, V i := ⟨x.1,p x.1 x.2⟩

/-- At each positive component count, negate the universal union claim with
the same quantification over arbitrary finite families as in the paper. -/
theorem general_union_false (c : ℕ) (hc : 0 < c) :
    ¬ ∀ (V : Fin c → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
        (p : ∀ i, V i → V i),
        (∀ i, IsUnicyclic (p i) ∧ ThreeChromatic (p i)) → Exact (unionParent p) 3 := by
  intro hall
  obtain ⟨A,ft,de,p,hu,ht,_,hne⟩ := refute_for_each_count c hc
  let e : (Fin c × A) ≃ (Σ _ : Fin c, A) :=
    ⟨fun x => ⟨x.1,x.2⟩, fun y => (y.1,y.2), fun _ => rfl, fun _ => rfl⟩
  have h := hall (fun _ => A) (fun _ => p) (fun _ => ⟨hu,ht⟩)
  exact hne (Triangle.exact_relabel e (fun _ => rfl) h)

theorem Triangle.T_cycle (a b d : ℕ) : HasCycleLength (T a b d) 3 := by
  let r : Fin a ⊕ Fin b ⊕ Fin d → Fin 3 :=
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
  change HasCycleLength (rooted r) 3
  refine ⟨.inl 0, by decide, rfl, ?_, ?_⟩
  · have he (i : Fin 3) : (rooted r)^[i.val] (.inl 0) = .inl i := by fin_cases i <;> rfl
    intro i j hij
    simpa only [he, Sum.inl.injEq] using hij
  · have back (i : Fin 3) : ∃ k, (rooted r)^[k] (.inl i) = .inl 0 := by
      fin_cases i
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨1,rfl⟩
    rintro (i|y)
    · exact back i
    · obtain ⟨k,hk⟩ := back (r y)
      exact ⟨k+1,hk⟩

namespace Family
open Finset

theorem nonleaf_count (t : ℕ) :
    (nonleaves (par t)).card = Fintype.card (U t) + 3 := by
  let e : Fin 3 ⊕ U t → V t := Sum.elim (core t) (hub (m t) (h t))
  have hin : Function.Injective e := by
    rintro (a|a) (b|b) he <;> simp [e,core,tri,hub] at he ⊢ <;> exact he
  have eq : nonleaves (par t) = univ.image e := by
    ext x
    rw [mem_nonleaves,mem_image]
    constructor
    · rintro ⟨i|u|⟨i,j⟩|⟨u,j,b⟩,rfl⟩
      · exact ⟨.inl (i+1), mem_univ _,rfl⟩
      · exact ⟨.inl 0, mem_univ _,rfl⟩
      · exact ⟨.inl i, mem_univ _,rfl⟩
      · exact ⟨.inr u, mem_univ _,rfl⟩
    · rintro ⟨i|u,_,rfl⟩
      · refine ⟨core t (i+2),?_⟩
        have he : ∀ k : Fin 3, k+2+1=k := by decide
        change tri (m t) (h t) (i+2+1) = tri (m t) (h t) i
        rw [he]
      · exact ⟨hl (m t) (h t) u ⟨0,h_pos t u⟩ false,rfl⟩
  rw [eq, card_image_of_injective _ hin, card_univ, Fintype.card_sum, Fintype.card_fin, add_comm]

theorem label_count (t c : ℕ) (hc : 0 < c) :
    N t c = 2 * c * n t ∧ N t c < 2 * c * ((t+3)*(2*m t)) := by
  rw [N_eq]
  exact ⟨rfl, Nat.mul_lt_mul_of_pos_left (by have := size t; omega) (by omega)⟩
end Family
end LAT
