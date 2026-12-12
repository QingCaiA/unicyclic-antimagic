import Unicyclic.Results
import Unicyclic.Asymptotic

namespace LAT.Family
open Filter Topology Real

/-- Quantification over any sequence of actual minima avoids assuming
that a global minimizer exists for arbitrary graphs outside this family. -/
theorem limits (c : ℕ) (hc : 0 < c) (χ : ℕ → ℕ)
    (hχ : ∀ t, Exact (copies (par t) c) (χ t)) :
    Tendsto (fun t : ℕ => log (Fintype.card (Fin c × V t) : ℝ) /
      ((t : ℝ) * log t)) atTop (𝓝 1) ∧
    Tendsto (fun t : ℕ => (χ t : ℝ) / (log (Fintype.card (Fin c × V t) : ℝ) /
      log (log (Fintype.card (Fin c × V t) : ℝ)))) atTop (𝓝 1) := by
  have hχ' : χ = fun t => t+4 := funext fun t => (hχ t).unique (Family.exact t c hc)
  have hcard (t : ℕ) : Fintype.card (Fin c × V t) = c * n t := by
    rw [Fintype.card_prod, Fintype.card_fin]; rfl
  rw [hχ']
  simpa only [hcard, Nat.cast_add, Nat.cast_ofNat] using growth n size_bounds c hc

/-- The actual orders and the actual attained minima satisfy both limits. -/
theorem attained_limits (c : ℕ) (hc : 0 < c) :
    ∃ χ : ℕ → ℕ, (∀ t, Exact (copies (par t) c) (χ t)) ∧
    Tendsto (fun t : ℕ => log (Fintype.card (Fin c × V t) : ℝ) /
      ((t : ℝ) * log t)) atTop (𝓝 1) ∧
    Tendsto (fun t : ℕ => (χ t : ℝ) / (log (Fintype.card (Fin c × V t) : ℝ) /
      log (log (Fintype.card (Fin c × V t) : ℝ)))) atTop (𝓝 1) :=
  ⟨fun t => t+4, fun t => Family.exact t c hc,
    limits c hc (fun t => t+4) (fun t => Family.exact t c hc)⟩
/-- The auxiliary order estimate stated in both READMEs, with constant one. -/
theorem R_bigO :
    Asymptotics.IsBigO atTop (fun t : ℕ => ((Fintype.card (U t) + 3 : ℕ) : ℝ))
      (fun t : ℕ => ((2 * m t : ℕ) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
  simp only [one_mul, Real.norm_natCast]
  exact_mod_cast (show Fintype.card (U t) + 3 ≤ 2 * m t by have := room t; omega)

end LAT.Family
