import Unicyclic.Realize
import Unicyclic.Structure
import Unicyclic.Triangle
import Unicyclic.Representation

/-! Global statements. The order of the quantifiers in spectrum is important:
the finite graph is chosen before the number of copies. -/

namespace LAT

theorem Exact.attained {V : Type} [Fintype V] [DecidableEq V] {p : V → V} {s : ℕ}
    (h : Exact p s) : ∃ f, Legal f ∧ Proper p f ∧ colors p f = s := by
  obtain ⟨f,hl,hp,hc⟩ := h.1
  exact ⟨f,hl,hp,le_antisymm hc (h.2 f hl hp)⟩

theorem Exact.unique {V : Type} [Fintype V] [DecidableEq V] {p : V → V} {s r : ℕ}
    (hs : Exact p s) (hr : Exact p r) : s = r := by
  obtain ⟨f,hf,hp,hc⟩ := hs.1
  obtain ⟨g,hg,hq,hd⟩ := hr.1
  exact le_antisymm ((hs.2 g hg hq).trans hd) ((hr.2 f hf hp).trans hc)

theorem single {V : Type} [Fintype V] [DecidableEq V] {p : V → V} {s : ℕ}
    (h : Exact (copies p 1) s) : Exact p s := by
  let e : V ≃ Fin 1 × V := ⟨fun v => (0,v), Prod.snd, fun _ => rfl, by
    rintro ⟨i,v⟩; fin_cases i; rfl⟩
  exact Triangle.exact_relabel e (fun _ => rfl) h

theorem Family.graph (t : ℕ) :
    IsUnicyclic (Family.par t) ∧ HasCycleLength (Family.par t) 3 ∧
    ThreeChromatic (Family.par t) ∧ DiamLE (Family.par t) 4 ∧
    (1 ≤ t → ¬ DiamLE (Family.par t) 3) ∧
    Exact (Family.par t) (t+4) ∧
    ∀ c : ℕ, 0 < c → Exact (copies (Family.par t) c) (t+4) :=
  ⟨parent_unicyclic _ _, parent_cycle_length _ _, parent_three_chromatic _ _,
   parent_diam_le_four _ _, fun ht => parent_not_diam_le_three _ _ (Family.h_pos t)
     (Family.two_hubs t ht), single (Family.exact t 1 (by decide)), Family.exact t⟩

/-- Theorem 2 of the note. The sole cycle has length three. -/
theorem spectrum (s : ℕ) (hs : 3 ≤ s) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (p : V → V),
      IsUnicyclic p ∧ HasCycleLength p 3 ∧ ThreeChromatic p ∧ DiamLE p 4 ∧
      Exact p s ∧ ∀ c : ℕ, 0 < c → Exact (copies p c) s := by
  by_cases e : s = 3
  · subst s
    refine ⟨Fin 3, inferInstance, inferInstance, Triangle.cycle, Triangle.cycle_unicyclic,
      ⟨0,by decide,rfl,?_,?_⟩,Triangle.cycle_three_chromatic, ?_,
      single (Triangle.exact_copies 1 (by decide)), Triangle.exact_copies⟩
    · have h : ∀ i : Fin 3, Triangle.cycle^[i.val] 0 = i := by decide
      intro i j he
      simpa only [h] using he
    · intro i
      fin_cases i
      · exact ⟨0,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨1,rfl⟩
    · intro x y
      obtain ⟨i,j,hij,he⟩ := Triangle.cycle_diameter x y
      exact ⟨i,j,by omega,he⟩
  · obtain ⟨t,rfl⟩ : ∃ t, s = t+4 := ⟨s-4,by omega⟩
    obtain ⟨hu,ht,hc,hd,_,he,ha⟩ := Family.graph t
    exact ⟨Family.V t,inferInstance,inferInstance,Family.par t,hu,ht,hc,hd,he,ha⟩

/-- Even fixing the number of components in advance cannot save the proposed value. -/
theorem refute_for_each_count (c : ℕ) (hc : 0 < c) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (p : V → V),
      IsUnicyclic p ∧ ThreeChromatic p ∧ Exact (copies p c) 4 ∧ ¬ Exact (copies p c) 3 := by
  obtain ⟨V,ft,de,p,hu,_,ht,_,_,ha⟩ := spectrum 4 (by decide)
  exact ⟨V,ft,de,p,hu,ht,ha c hc,fun h => (by decide : 4 ≠ 3) ((ha c hc).unique h)⟩

/-- For diameter bound d there is no single finite palette size working for
every finite connected unicyclic graph in the given class. -/
noncomputable def UnboundedAt (d : ℕ) : Prop :=
  ∀ B : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (p : V → V) (s : ℕ),
    IsUnicyclic p ∧ DiamLE p d ∧ Exact p s ∧ B < s

theorem unbounded_diameter_four (B : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (p : V → V) (s : ℕ),
      IsUnicyclic p ∧ ThreeChromatic p ∧ DiamLE p 4 ∧ ¬ DiamLE p 3 ∧
      Exact p s ∧ B < s := by
  obtain ⟨hu,_,hc,hd,hn,he,_⟩ := Family.graph (B+1)
  exact ⟨Family.V (B+1),inferInstance,inferInstance,Family.par (B+1),B+1+4,hu,hc,hd,
    hn (by omega),he,by omega⟩

theorem diameter_threshold (d : ℕ) : UnboundedAt d ↔ 4 ≤ d := by
  constructor
  · intro h
    obtain ⟨V,ft,de,p,s,hu,hd,he,hg⟩ := h 8
    by_contra hd'
    have h3 : DiamLE p 3 := by
      intro x y
      obtain ⟨i,j,hij,e⟩ := hd x y
      exact ⟨i,j,by omega,e⟩
    obtain ⟨f,hf,hp,hc⟩ := diameter_three_upper hu h3
    exact (Nat.not_le_of_gt hg) ((he.2 f hf hp).trans hc)
  · intro hd B
    obtain ⟨V,ft,de,p,s,hu,_,h4,_,he,hg⟩ := unbounded_diameter_four B
    refine ⟨V,ft,de,p,s,hu,?_,he,hg⟩
    intro x y
    obtain ⟨i,j,hij,e⟩ := h4 x y
    exact ⟨i,j,hij.trans hd,e⟩

end LAT
