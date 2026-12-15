/- Reading edition
Combines a sum estimate and a growth hypothesis to derive the required scalar action
statement by splitting on the existence of a finite place satisfying a valuation
condition.
-/

module
public import P.Consequences.T.TorsionLineStabilizerPrimeBound

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField

theorem scalar_action_of_sum_and_growth : LineStabilizerBoundCaseSplit := by
  intro hSum2 hGrowth9 F _ _ W p K hΔ hp hPow20 hK hMapIdentity
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (jInv2 W)
  · exact hSum2 F W p K hΔ hp hPow20 hK h hMapIdentity
  · push Not at h
    exact hGrowth9 F W p K hΔ hp hPow20 hK h hMapIdentity

end ArithmeticResults
