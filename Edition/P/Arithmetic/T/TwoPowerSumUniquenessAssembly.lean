/- Reading edition
Combines seven auxiliary results with reciprocal parameter estimates and a four-term abc
bound to prove uniqueness of ordered power sums for N ≥ K(0) + 4κ + C + 8.
-/

module
public import P.Arithmetic.E.EqualPowerSumsExplicitThreshold

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

theorem power_sum_unique_of_aux_bounds (h₁ : FermatReducesToCoprime) (h₂ : FermatExponentBoundFromRadical)
    (h₃ : EqualPowerSumsGcdReduction) (h₄ : EqualPowerSumsNoVanishingSubsum) (h₅ : PrimitiveQuadrupleGcdOne)
    (h₆ : NTermAbcExcludesEqualPowerSums) (h₇ : EqualPowerSumsUniqueFromSteps) {K : ℕ → ℕ} {κ C : ℕ}
    (hK : naturalInequalityFamily K) (hN : NTermAbcBound 4 κ C) :
    TwoPowerSumsUniqueAbove (equalPowerSumThreshold (K 0) κ C) :=
  h₇ h₁ h₂ h₃ h₄ h₅ h₆ K κ C hK hN

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
