/- Reading edition
Proves the series expansion of the digamma function plus the Euler–Mascheroni constant,
and bounds the real part of the logarithmic derivative of Γ_ℝ on the strip 2 ≤ σ ≤ 3 by
log(|t|+2)/2.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.D.DigammaSeriesExpansion
import P.SpecialSubvarieties.G.GammaRLogDerivRealPartBound


namespace Deduction2
namespace Core

open Complex

theorem digamma_add_euler_hasSum (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (digamma z + (Real.eulerMascheroniConstant : ℂ)) := by
  exact GammaRLogDerivBound.hasSum_digamma_series z hz

theorem re_logDeriv_gammaR_le_log2 (σ t : ℝ) (h₂ : 2 ≤ σ) (h₃ : σ ≤ 3) :
    (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re ≤ Real.log (|t| + 2) / 2 := by
  exact GammaRLogDerivBound.re_logDeriv_gammaR_le_log σ t h₂ h₃

end Core
end Deduction2
