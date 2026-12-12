import Unicyclic.Formula
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Parameters from the note. Lean group i corresponds to group i+1.
The half-size M/2 is denoted by m. -/
namespace LAT.Family
open Finset
noncomputable def b (t : ℕ) := 4 * (t+3)
noncomputable def m (t : ℕ) := b t ^ (t+1)
noncomputable def D (t k : ℕ) := 2 * b t ^ k
noncomputable def qty (t : ℕ) (i : Fin t) := b t ^ (t-i.val)
noncomputable abbrev U (t : ℕ) := Σ i : Fin t, Fin (qty t i)
noncomputable def h (t : ℕ) (u : U t) := b t ^ (u.1.val+1) - 1
noncomputable abbrev V (t : ℕ) := Node (m t) (h t)
noncomputable abbrev par (t : ℕ) : V t → V t := parent (m t) (h t)
noncomputable def n (t : ℕ) := Fintype.card (V t)

theorem b_ge (t : ℕ) : 12 ≤ b t := by unfold b; omega
theorem m_ge (t : ℕ) : b t ≤ m t := by
  unfold m
  exact Nat.le_self_pow (by omega) _
theorem D_top (t : ℕ) : D t (t+1) = 2 * m t := rfl
theorem D_succ (t k : ℕ) : D t (k+1) = D t k * b t := by
  simp [D, pow_succ, mul_assoc]
theorem D_mono (t : ℕ) : Monotone (D t) := by
  intro i j e
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by have := b_ge t; omega) e)

theorem qty_ge (t : ℕ) (i : Fin t) : 2 ≤ qty t i :=
  le_trans (show 2 ≤ b t by have := b_ge t; omega) (Nat.le_self_pow (by omega) _)

theorem terms_product (t : ℕ) (i : Fin t) :
    qty t i * D t (i.val+1) = 2 * m t := by
  unfold qty D m
  rw [mul_left_comm, ← pow_add, show t-i.val+(i.val+1) = t+1 by omega]

theorem h_pos (t : ℕ) (u : U t) : 0 < h t u := by
  have := b_ge t
  have hh : b t ≤ b t ^ (u.1.val + 1) := Nat.le_self_pow (by omega) _
  unfold h
  omega

private theorem geo (a t : ℕ) :
    (∑ i : Fin t, a ^ (t-i.val)) * a + a =
      a ^ (t+1) + ∑ i : Fin t, a ^ (t-i.val) := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub]
    rw [pow_succ a (t+1)]
    linarith

theorem geom (t : ℕ) :
    Fintype.card (U t) * (b t - 1) + b t = m t := by
  have g := geo (b t) t
  have hbm := m_ge t
  unfold m at hbm
  have := b_ge t
  simp only [U, Fintype.card_sigma, Fintype.card_fin, qty, m, Nat.mul_sub, mul_one]
  omega

theorem room (t : ℕ) : Fintype.card (U t) + 3 ≤ m t := by
  have le : Fintype.card (U t) ≤ Fintype.card (U t) * (b t - 1) :=
    Nat.le_mul_of_pos_right _ (by have := b_ge t; omega)
  have := b_ge t
  have := geom t
  omega

theorem two_hubs (t : ℕ) (ht : 1 ≤ t) : 2 ≤ Fintype.card (U t) := by
  let i : Fin t := ⟨0,ht⟩
  simp only [U, Fintype.card_sigma, Fintype.card_fin]
  exact le_trans (qty_ge t i) (single_le_sum (f := qty t) (fun _ _ => Nat.zero_le _) (mem_univ i))

theorem tri_terms (t : ℕ) (i : Fin 3) :
    wt (par t) (fun _ => 1) (tri (m t) (h t) i) = 2 * m t := by
  rw [par, wt_tri]
  simp [tc]
  have hr := room t
  simp only [U, Fintype.card_sigma, Fintype.card_fin] at hr
  split <;> omega

theorem hub_terms (t : ℕ) (i : Fin t) (j : Fin (qty t i)) :
    wt (par t) (fun _ => 1) (hub (m t) (h t) ⟨i,j⟩) = D t (i.val+1) := by
  rw [par, wt_hub]
  have hh := h_pos t ⟨i,j⟩
  simp only [h,D, sum_const, card_univ, Fintype.card_bool, Fintype.card_fin, smul_eq_mul, mul_one] at hh ⊢
  omega

theorem hl_terms (t : ℕ) :
    (∑ u : U t, h t u * 2) + 2 * Fintype.card (U t) = t * (2 * m t) := by
  have e : (∑ u : U t, (h t u * 2 + 2)) = t * (2 * m t) := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ _i : Fin t, 2 * m t := by
        refine sum_congr rfl fun i _ => ?_
        rw [← terms_product t i]
        have h1 : b t ≤ b t ^ (i.val+1) := Nat.le_self_pow (by omega) _
        have h2 := b_ge t
        have : (b t ^ (i.val+1)-1) * 2 + 2 = D t (i.val+1) := by unfold D; omega
        simp [h, this]
      _ = _ := by simp
  rw [sum_add_distrib] at e
  simpa [mul_comm] using e

theorem size (t : ℕ) :
    n t + 2 * (Fintype.card (U t) + 3) = (t+3) * (2 * m t) := by
  have ht : ∑ i : Fin 3, tc (U t) (m t) i =
      6 * m t - Fintype.card (U t) - 9 := by
    have hr := room t
    simp only [U, Fintype.card_sigma, Fintype.card_fin] at hr
    simp [Fin.sum_univ_succ, tc]
    omega
  have hh := hl_terms t
  have hr := room t
  unfold n V Node
  have c1 : Fintype.card (Σ i : Fin 3, Fin (tc (U t) (m t) i)) = 6 * m t - Fintype.card (U t) - 9 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, ht]
  have c2 : Fintype.card (Σ u : U t, Fin (h t u) × Bool) = ∑ u : U t, h t u * 2 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, c1, c2]
  rw [add_mul]
  omega

theorem size_bounds (t : ℕ) :
    (t+2) * (2 * (4*(t+3))^(t+1)) ≤ n t ∧ n t ≤ (t+3) * (2 * (4*(t+3))^(t+1)) := by
  change (t+2) * (2 * m t) ≤ n t ∧ n t ≤ (t+3) * (2 * m t)
  have hh := size t
  have hr := room t
  constructor <;> nlinarith

end LAT.Family
