/- Reading edition
Constructs a depth index and height error from auxiliary bounds and derives the existence
of computable functions satisfying the discriminant height inequality.
-/

import P.AbelianHeights.C.ComputableEffectiveHeightBounds
import P.Arithmetic.E.EffectiveAbcFromExplicitVanishingBounds
import P.Periods.T.ThetaFrameLevelConstantsComputable
import P.AbelianHeights.D.DiagonalThetaConstantFactorization

namespace ArithmeticCore.Effective.EffectiveHeightBounds3

open ArithmeticCore.AbelianHeights2 PeriodLatticeRealization

def depthIndex (M₀ : ℕ → ℕ) : ℕ → ℕ → ℕ := genusAdjustedLevel (fun g n => 4 * heightBoundConstant2 g (n + 1)) (fun _ => 4) M₀

def heightErrorBound (S G G₁ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  genusAdjustedConstant (fun g n M d => thetaFrameHeightComparison g M (n + 1) * d)
    (abelianHeightConstant S exponentialBound2 (effectiveBound E.importedConstantZero G G₁ G))

theorem height_bound_of_cone_estimates {M₀ S G G₁ : ℕ → ℕ} (hS : Specialization12.BoundedSaturationMembership G) (hG : Specialization12.RationalToIntegralSolution G)
    (hC : FrobeniusProjectiveFiltration.Vojta.sharpWitnessExists G₁) (h : existsBoundedThetaCone S M₀) : thetaHeightBoundWith (depthIndex M₀) (heightErrorBound S G G₁) :=
  finalBound_valid uniform_integer_vanishing hS hG hC h frame_comparison_constants_admissible main_bound_four diagonal_theta_factorization

attribute [local irreducible] Computable thetaFrameHeightComparison heightBoundConstant2 in
theorem computable_height_bounds_of_inputs (h : ComputableThetaConeBounds) : computableThetaHeightBound :=
  have hB : Computable E.importedConstantZero := E.AdmissibleBounds.computable_vanishing_threshold.2 _ _ E.UniformDimensionBounds.computable_of_id_and_square E.AdmissibleBounds.computable_vanishing_threshold.1
  computable_final_assembly E.importedConstantZero hB uniform_integer_vanishing h (M₁ := fun g n => 4 * heightBoundConstant2 g (n + 1))
    (C₁ := fun g n M d => thetaFrameHeightComparison g M (n + 1) * d) (M₂ := fun _ => 4) computable_frame_level_constant
    computable_frame_height_comparison (.const 4) frame_comparison_constants_admissible main_bound_four diagonal_theta_factorization

end ArithmeticCore.Effective.EffectiveHeightBounds3
