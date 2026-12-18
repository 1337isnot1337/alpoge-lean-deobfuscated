/- Reading edition
Constructs the independent input using the explicit function s ↦ s · (s · (s + 1))ˢ and
closure of computable functions under arithmetic operations.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.D.DimensionGrowthAndPolynomialRelations

set_option autoImplicit false
namespace UniformPoints2.GradedDimensionBounds
theorem computable_quotient_denominator_bound (hComputablePair : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) : UniformPoints2.ComputableQuotientDenominatorBound := by
  refine ⟨fun s => s * (s * (s + 1)) ^ s, ((hComputablePair id _).2 Computable.id ((hComputablePair _ id).2 ((hComputablePair id _).2 Computable.id Computable.succ).2.1 Computable.id).2.2.1).2.1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D coordForm hs ι _ x l u b J hTransfer y _ j hInvJNonneg t mt t' mt'
  have p := UniformBounds2.ResidueFieldSpecialization.taggedIndex_inv_iff.1 hTransfer.2.2.1
  have f := fun m => (derivation_space_properties_proof k K fg σ z D coordForm m).1
  by_cases hXbZero : x b = 0
  · exact exists_poly_valuation_mul_div_le f hs hTransfer.2.2.2 (mul_ne_zero hTransfer.2.1 one_ne_zero) (p none) (fun i => by simp [y, hXbZero]) hInvJNonneg mt mt'
  · refine exists_poly_valuation_mul_div_le f hs hTransfer.2.2.2 (mul_ne_zero hTransfer.2.1 hXbZero) (p (some b)) (fun i => ?_) hInvJNonneg mt mt'
    rw [mul_assoc, mul_div_cancel₀ _ hXbZero]
    exact p (some (J i))
end UniformPoints2.GradedDimensionBounds
