/- Reading edition
Proves that the Riemann zeta function does not vanish at real points strictly greater than
one half by separating points above one from the interval between one half and one.
-/

module

public import P.ZeroEstimates.L.LaplaceTransformHalfPlaneAnalyticity
public import P.ZeroEstimates.E.ExponentialTailFromStepIncrementBound
public import P.ZeroEstimates.R.RiemannZetaNonvanishingOnUnitInterval
public import P.ZeroEstimates.P.PrimeIntegralAsymptoticConvergence

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem riemannZeta_real_add_one_ne_zero {σ : ℝ} (hσ : -1 / 2 < σ) :
    riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
  rcases le_or_gt 0 σ with h0 | h0
  · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · have hc : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact riemannZeta_ne_zero_of_mem_Ioo (by linarith) (by                  linarith)

end ZeroEstimates
