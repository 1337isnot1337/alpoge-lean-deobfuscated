/- Reading edition
Assembles all proved reduction ingredients to establish the bundled explicit arithmetic
inequalities for the computable growth function, then applies one growth jump to deduce
the explicit height-conductor family inequality.
-/

import P.Arithmetic.E.ExplicitInequalitiesInstantiation
import P.Arithmetic.H.HeightConductorReductionProof
import P.Arithmetic.A.AbsoluteFrameConstructionProof
import P.Arithmetic.R.RationalRowBoundReductionProof
import P.Arithmetic.G.GlobalRationalRowApproximation
import P.Arithmetic.S.SpecializedTangentFrameReductionProof
import P.Arithmetic.P.ProjectiveTangentHeightReductionProof
import P.Arithmetic.S.SmallTangentFrameReductionProof
import P.Arithmetic.K.KernelExpansionSmallnessProof
import P.Arithmetic.L.LocalRowLiftReductionWrapper
import P.Arithmetic.L.LowHeightExceptionalEquivProof
import P.Arithmetic.B.BlockRowDeterminantProof
import P.Arithmetic.S.SpanningSpecializationReductionProof
import P.Arithmetic.S.SingleTangentBoundReductionProof
import P.Arithmetic.M.MultilinearTangentReductionProof
import P.Arithmetic.F.FinitePlaceUniformizerExistence

namespace ArithmeticCore.TangentBounds

open ArithmeticCore.V.Vojta

theorem tangent_bound_reduction_steps : TangentBoundReductionSteps :=
  ⟨absolute_frame_reduction, block_row_det_formula, globalize_rational_row_estimates, kernel_small_reduction, ramified_place_uniformizer_bound, local_row_lift_reduction,
    rational_row_bound_reduction, spanning_specialization_reduction, specialized_tangent_frame_reduction, low_height_equiv_reduction, small_tangent_frame_reduction, single_tangent_bound_reduction,
    projective_tangent_height_reduction, local_bound_of_discriminant_and_uniformizer⟩

theorem explicit_inequalities_hold : ExplicitInequalities2 := explicit_inequalities_of_auxiliary_estimates tangent_bound_reduction_steps

theorem height_conductor_family_holds : LogHeightRadicalDiscriminantBound (jump2 const) :=
  have lift : ∀ G, Good G → Lift G (jump2 G) := fun _ h => ⟨h, h.iterate_le_of_le_ninety_nine (i := 1) (by norm_num)⟩
  height_estimate_of_lift _ _ (lift _ (ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.combined_computable_growth_bound.1.jump_iterate_step_bounded 4)) explicit_inequalities_hold.2.2.1

end ArithmeticCore.TangentBounds
