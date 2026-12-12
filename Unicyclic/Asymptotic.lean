import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LAT

open Filter Topology Real

/-!
# Growth of the realizing family

The estimates apply to any order sequence between the two explicit bounds.
The copy count is fixed before the limit is taken.
-/

private theorem pow_bounds {n t c : ℕ}
    (hn : (t+2)*(2*(4*(t+3))^(t+1)) ≤ n ∧ n ≤ (t+3)*(2*(4*(t+3))^(t+1)))
    (hc : 0 < c) (ht : 3 ≤ t) (hct : c ≤ t) :
    t^t ≤ c * n ∧ c * n ≤ (8*t)^(t+3) := by
  constructor
  · calc
      t^t ≤ (4*(t+3))^t := Nat.pow_le_pow_left (by omega) _
      _ ≤ (4*(t+3))^(t+1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2*(4*(t+3))^(t+1) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (t+2)*(2*(4*(t+3))^(t+1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ n := hn.1
      _ ≤ c*n := Nat.le_mul_of_pos_left _ hc
  · calc
      c*n ≤ c*((t+3)*(2*(4*(t+3))^(t+1))) := Nat.mul_le_mul_left _ hn.2
      _ = (2*c)*(t+3)*(4*(t+3))^(t+1) := by ring
      _ ≤ (8*t)*(8*t)*(8*t)^(t+1) := Nat.mul_le_mul
        (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left (by omega) _)
      _ = (8*t)^(t+3) := by ring

private theorem log_bounds {n t c : ℕ}
    (hn : (t+2)*(2*(4*(t+3))^(t+1)) ≤ n ∧ n ≤ (t+3)*(2*(4*(t+3))^(t+1)))
    (hc : 0 < c) (ht : 3 ≤ t) (hct : c ≤ t) :
    (t : ℝ) * log t ≤ log (↑(c * n) : ℝ) ∧
    log (↑(c * n) : ℝ) ≤ ((t : ℝ) + 3) * (log 8 + log t) := by
  obtain ⟨h₁, h₂⟩ := pow_bounds hn hc ht hct
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hl : (t : ℝ)^t ≤ (↑(c*n) : ℝ) := by exact_mod_cast h₁
  have hu : (↑(c*n) : ℝ) ≤ (8*(t : ℝ))^(t+3) := by exact_mod_cast h₂
  have hlogl := log_le_log (pow_pos ht' t) hl
  have hlogu := log_le_log (lt_of_lt_of_le (pow_pos ht' t) hl) hu
  rw [log_pow] at hlogl
  rw [log_pow, log_mul (by norm_num) ht'.ne'] at hlogu
  rw [Nat.cast_add, Nat.cast_ofNat] at hlogu
  exact ⟨hlogl, hlogu⟩

private theorem one_add_ratio {f : ℕ → ℝ} (a : ℝ) (hf : Tendsto f atTop atTop) :
    Tendsto (fun t => 1 + a / f t) atTop (𝓝 1) := by
  simpa only [add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := a)).div_atTop hf)


/-- For every fixed copy count, the logarithm of the order is asymptotic to
    `t * log t`, and the exact number of weights is asymptotic to the
    logarithm of the order divided by its iterated logarithm. -/
theorem growth (n : ℕ → ℕ)
    (hn : ∀ t, (t+2)*(2*(4*(t+3))^(t+1)) ≤ n t ∧ n t ≤ (t+3)*(2*(4*(t+3))^(t+1)))
    (c : ℕ) (hc : 0 < c) :
    Tendsto (fun t : ℕ => log (↑(c * n t) : ℝ) / ((t : ℝ) * log t)) atTop (𝓝 1) ∧
    Tendsto (fun t : ℕ => ((t : ℝ) + 4) /
      (log (↑(c * n t) : ℝ) / log (log (↑(c * n t) : ℝ)))) atTop (𝓝 1) := by
  let L (t : ℕ) := log (↑(c * n t) : ℝ)
  let r (t : ℕ) := L t / ((t : ℝ) * log t)
  have ht : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop := tendsto_log_atTop.comp ht
  have hb : ∀ᶠ t : ℕ in atTop,
      0 < (t : ℝ) ∧ 0 < log t ∧ (t : ℝ)*log t ≤ L t ∧
      L t ≤ ((t : ℝ)+3)*(log 8 + log t) := by
    filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop c] with t ht₃ htc
    have h : 1 < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
    exact ⟨zero_lt_one.trans h, log_pos h, log_bounds (hn t) hc ht₃ htc⟩
  -- The two error factors are 1 + 3/t and 1 + log 8 / log t.
  have hr : Tendsto r atTop (𝓝 1) := by
    have hu := (one_add_ratio 3 ht).mul (one_add_ratio (log 8) hl)
    rw [one_mul] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hb] with t h
      exact (one_le_div (mul_pos h.1 h.2.1)).mpr h.2.2.1
    · filter_upwards [hb] with t h
      have hp := h.1
      have hq := h.2.1
      calc
        r t ≤ ((t : ℝ)+3)*(log 8 + log t) / ((t : ℝ) * log t) :=
          div_le_div_of_nonneg_right h.2.2.2 (mul_pos hp hq).le
        _ = _ := by
          rw [add_comm (log 8), ← div_mul_div_comm, add_div, div_self hp.ne',
            add_div, div_self hq.ne']
  refine ⟨hr, ?_⟩
  -- Taking another logarithm adds log(log t) and log r(t) to log t.
  have hll : Tendsto (fun t => log (L t) / log t) atTop (𝓝 1) := by
    have h₁ : Tendsto (fun t : ℕ => log (log t) / log t) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
    have h₂ := (hr.log one_ne_zero).div_atTop hl
    have h₃ := ((tendsto_const_nhds (x := (1 : ℝ))).add h₁).add h₂
    rw [add_zero, add_zero] at h₃
    apply h₃.congr'
    filter_upwards [hb] with t h
    have hp := h.1
    have hq := h.2.1
    have hn' := lt_of_lt_of_le (mul_pos hp hq) h.2.2.1
    dsimp [r]
    rw [log_div hn'.ne' (mul_pos hp hq).ne', log_mul hp.ne' hq.ne']
    field_simp
  -- Factor the desired ratio through the two limits above.
  have hfinal := ((one_add_ratio 4 ht).mul hll).div hr one_ne_zero
  rw [one_mul, div_one] at hfinal
  apply hfinal.congr'
  filter_upwards [hb] with t h
  have hp := h.1
  have hq := h.2.1
  have hn' := lt_of_lt_of_le (mul_pos hp hq) h.2.2.1
  change (1 + 4 / (t : ℝ)) * (log (L t) / log t) / r t =
    ((t : ℝ) + 4) / (L t / log (L t))
  unfold r
  rw [div_div_eq_mul_div, div_div_eq_mul_div]
  field_simp

end LAT
