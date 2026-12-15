/- Reading edition
Defines a field constant and formulates bounds on the logarithmic houses of a common
integral denominator and the resulting integral numerators.
-/

import P.NumberFields.W.WittVanishingAndRuleInequalities
import P.NumberFields.L.LatticeReductionAndIdealApproximation

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module HeightElimination

def fieldConstant2 (F : Type) [Field F] [NumberField F] : ℝ :=
  1 + Real.log (finrank ℚ F) + logRootDiscriminant F

def IntegralScalingEstimates : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι)
    (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ logHouse m ≤ ∑ i ∈ s, StatementData.ht (x i) + 2 * fieldConstant2 F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ logHouse (y i) ≤ ∑ i ∈ s, StatementData.ht (x i) + 2 * fieldConstant2 F

def integralScalingOfIdealPlaceBounds : Prop := fractionalIdealPlaceBounds → IntegralScalingEstimates

end ArithmeticCore.NumberFields
