/- Reading edition
Bounds the Gram pairing with a bounded filtration by twice its radius times a uniform
upper bound for pairings with its centered step indicators.
-/

module

public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.PrimeCoordinates.E.EvaluationTransferPenalizedEnergy

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.CenteredIndicatorEstimates

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates

theorem gram_le_of_centered_indicator_bound {𝔏 : Type*} [CompleteValuedLattice 𝔏] {x y : Filtration2 𝔏} {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hx : IsBoundedBy x ρ) (hy : y.mean2 = 0) (hc : ∀ a, pairing2 y (Filtration2.indicator2 (x.step a)).center2 ≤ c) :
    pairing2 y x ≤ 2 * ρ * c := by
  have hEachStepLeC : ∀ a, pairing2 (Filtration2.indicator2 (x.step a)) y ≤ c := by
    intro a
    have h1 := hc a
    rw [Filtration2.center2, Filtration2.inner_translate_right, hy, mul_zero, add_zero] at h1
    rwa [inner_comm]
  rw [inner_comm, Filtration2.inner_eq_integral_of_step_bounds hρ hx.1 hx.2 y, hy, mul_zero, zero_add]
  have hle : (-ρ) ≤ ρ := by linarith
  calc ∫ a in -ρ..ρ, pairing2 (Filtration2.indicator2 (x.step a)) y ≤ ∫ _a in -ρ..ρ, c :=
        intervalIntegral.integral_mono_on hle (Filtration2.intervalIntegrable_inner_indicator x y (-ρ) ρ)
          intervalIntegrable_const fun a _ => hEachStepLeC a
    _ = 2 * ρ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end ZetaTheory.ScalarExtensionEquiv.CenteredIndicatorEstimates
