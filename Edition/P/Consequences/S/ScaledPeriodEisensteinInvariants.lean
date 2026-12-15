/- Reading edition
Identifies the invariants of the period pair (2πτ/μ, 2π/μ) as g2 = μ⁴E4(τ)/12 and g3 =
μ⁶E6(τ)/216 for nonzero μ.
-/

module
public import P.Consequences.T.ThetaTorsionGaloisRealizationInputs
public import P.Consequences.S.ScaledPeriodsAndWeierstrassSums

@[expose] public section

namespace ArithmeticResults

open Real UpperHalfPlane

theorem scaled_period_eisenstein_invariants : scaledPeriodEisensteinInvariants := by
  intro τ μ L hμ h₁ h₂
  have hL : L = ThetaRealizationOfModularData.ScaledPeriods.scaledPeriodPair τ μ hμ := by
    obtain ⟨ω₁, ω₂, h⟩ := L
    simp only at h₁ h₂
    subst h₁ h₂
    simp only [ThetaRealizationOfModularData.ScaledPeriods.scaledPeriodPair, PeriodPair.mk.injEq, and_true]
    ring
  subst hL
  exact ⟨ThetaRealizationOfModularData.ScaledPeriods.scaled_period_g2_eq τ μ hμ,
    ThetaRealizationOfModularData.ScaledPeriods.scaled_period_g3_eq τ μ hμ⟩

end ArithmeticResults
