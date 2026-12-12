import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Intervals

/-! A functional presentation of a finite unicyclic graph.
Vertex x indexes the undirected edge {x,p x}. Orient the cycle in one direction
and all remaining edges towards the cycle. There is one edge per vertex.
The zero/one Boolean tag distinguishes vertices from edges.
-/
namespace LAT
open Finset
variable {V : Type}

noncomputable abbrev Labels (V : Type) := Bool × V → ℕ
noncomputable def IsUnicyclic (p : V → V) : Prop :=
  ∃ (r : V) (n : ℕ), 3 ≤ n ∧ p^[n] r = r ∧
    Function.Injective (fun i : Fin n => p^[i.val] r) ∧ ∀ v, ∃ k : ℕ, p^[k] v = r
noncomputable def DiamLE (p : V → V) (n : ℕ) : Prop :=
  ∀ x y, ∃ i j : ℕ, i+j ≤ n ∧ p^[i] x = p^[j] y
noncomputable def ThreeChromatic (p : V → V) : Prop :=
  (∃ f : V → Fin 3, ∀ x, f x ≠ f (p x)) ∧
  ¬ ∃ f : V → Fin 2, ∀ x, f x ≠ f (p x)
noncomputable def copies (p : V → V) (c : ℕ) : Fin c × V → Fin c × V := fun x => (x.1,p x.2)
variable [Fintype V] [DecidableEq V]

noncomputable def Legal (f : Labels V) : Prop :=
  Function.Injective f ∧ ∀ a, 1 ≤ f a ∧ f a ≤ 2 * Fintype.card V
noncomputable def wt (p : V → V) (f : Labels V) (x : V) :=
  f (false,x) + f (true,x) + ∑ y ∈ univ.filter (fun y => p y = x), f (true,y)
noncomputable def Proper (p : V → V) (f : Labels V) : Prop :=
  ∀ v, wt p f v ≠ wt p f (p v)
noncomputable def colors (p : V → V) (f : Labels V) := (univ.image (wt p f)).card
noncomputable def Exact (p : V → V) (s : ℕ) : Prop :=
  (∃ f : Labels V, Legal f ∧ Proper p f ∧ colors p f ≤ s) ∧
    ∀ f : Labels V, Legal f → Proper p f → s ≤ colors p f
noncomputable def Balanced (p : V → V) (g : Bool × V → Bool) : Prop :=
  ∀ x, 2 * wt p (fun a => if g a then 1 else 0) x = wt p (fun _ => 1) x

theorem sum_lower {α : Type} (s : Finset α) (f : α → ℕ) (hi : Function.Injective f)
    (hp : ∀ a, 1 ≤ f a) : s.card * (s.card + 1) ≤ 2 * ∑ a ∈ s, f a := by
  classical
  suffices ∀ t : Finset ℕ, (∀ x ∈ t, 1 ≤ x) →
      t.card * (t.card + 1) ≤ 2 * ∑ x ∈ t, x by
    have hh := this (s.image f) (by simpa using fun x (_ : x ∈ s) => hp x)
    rwa [card_image_of_injective _ hi, sum_image hi.injOn] at hh
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    by_cases he : t.Nonempty
    · let m := t.max' he
      have hm : m ∈ t := max'_mem _ _
      have sub : t ⊆ Icc 1 m := fun a ha => mem_Icc.mpr ⟨ht a ha, le_max' _ _ ha⟩
      have le := card_le_card sub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at le
      have p := ih (t.erase m) (erase_ssubset hm) (fun x hx => ht x (mem_of_mem_erase hx))
      have e := sum_erase_add _ (fun i : ℕ => i) hm
      have ec := card_erase_add_one hm
      change (∑ x ∈ t.erase m, x) + m = ∑ x ∈ t, x at e
      rw [← ec, ← e]
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp he]

variable {U : Type} [Fintype U]
noncomputable def tc (U : Type) [Fintype U] (m : ℕ) (i : Fin 3) :=
  2*m - (if i=0 then Fintype.card U + 3 else 3)
noncomputable abbrev Node (m : ℕ) (h : U → ℕ) :=
  Fin 3 ⊕ U ⊕ (Σ i : Fin 3, Fin (tc U m i)) ⊕ (Σ u : U, Fin (h u) × Bool)
noncomputable abbrev tri (m : ℕ) (h : U → ℕ) (i : Fin 3) : Node m h := .inl i
noncomputable abbrev hub (m : ℕ) (h : U → ℕ) (u : U) : Node m h := .inr (.inl u)
noncomputable abbrev tl (m : ℕ) (h : U → ℕ) (i : Fin 3) (j : Fin (tc U m i)) : Node m h :=
  .inr (.inr (.inl ⟨i,j⟩))
noncomputable abbrev hl (m : ℕ) (h : U → ℕ) (u : U) (j : Fin (h u)) (b : Bool) : Node m h :=
  .inr (.inr (.inr ⟨u,j,b⟩))
noncomputable def parent (m : ℕ) (h : U → ℕ) : Node m h → Node m h
  | .inl i => tri m h (i+1)
  | .inr (.inl _) => tri m h 0
  | .inr (.inr (.inl ⟨i,_⟩)) => tri m h i
  | .inr (.inr (.inr ⟨u,_⟩)) => hub m h u

variable [DecidableEq U]
noncomputable def Uniform (m : ℕ) (h : U → ℕ) (f : Labels (Node m h)) : Prop :=
  Function.Injective (fun i => wt (parent m h) f (tri m h i)) ∧
  (∀ u v, h u = h v → wt (parent m h) f (hub m h u) = wt (parent m h) f (hub m h v)) ∧
  ∃ w, (∀ i j, wt (parent m h) f (tl m h i j) = w) ∧
       ∀ u j b, wt (parent m h) f (hl m h u j b) = w
end LAT
