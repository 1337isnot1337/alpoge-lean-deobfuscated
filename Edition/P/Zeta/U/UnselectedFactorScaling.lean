/- Reading edition
Shows the unselected factor of a scaled graded family equals the scalar times the original
factor, using the cone metric's norm compatibility with nonnegative scalar multiplication.
-/

module

public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.UnselectedFactorScaling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ]

theorem unselected_factor_smul (c : ℝ≥0) (y : StructuralData w Γ) : familyNorm (y.smul c) = c * familyNorm y := by
  unfold familyNorm
  split_ifs with h
  · exact MetricCone.normOf_smul c (y.Y h.choose)
  · simp

end ZetaTheory.DefectVanishesOn.UnselectedFactorScaling
