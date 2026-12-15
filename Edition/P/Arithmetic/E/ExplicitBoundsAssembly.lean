/- Reading edition
Combines the lifted inequality theorem and tower bound reduction to derive uniform, prime
selection, effective mixed, and all-degree bound forms.
-/

import P.Arithmetic.E.EmptySetBoundSpecialization
import P.Arithmetic.D.DualTangentBasisExistence
import P.Arithmetic.V.VerticalTangentRelations
import P.Arithmetic.J.JacobianRelationExtension
import P.Arithmetic.S.SimpleRelationExtraction
import P.Arithmetic.C.CoordinateSplitReindexing
import P.Arithmetic.W.WeightedCopyDualReduction
import P.Arithmetic.M.MinorKernelVector
import P.Arithmetic.L.LeadingFormJacobianVanishing
import P.Arithmetic.K.KernelReductionAssembly
import P.Arithmetic.R.RelationStateBoundAssembly
import P.Arithmetic.A.AmplifiedHeightBoundAssembly
import P.Arithmetic.E.EffectiveHomogeneousIdealMembership
import P.Arithmetic.H.HeightLowerBoundAssemblyPart2
import P.Arithmetic.P.PlaneCurveBoundAssemblyPart2
import P.Arithmetic.L.LiftedInequalityTransfer
import P.Arithmetic.C.ComputableLiftedBounds
import P.Arithmetic.U.UniformBoundViaFiniteReduction
import P.Arithmetic.B.BlockScaleInvariance
import P.Arithmetic.L.LeadFrameHeightBoundAssembly
import P.Arithmetic.F.FrameBoundRestriction
import P.Arithmetic.L.LeadChartSystemBound
import P.Vojta.W.WeightedHeightBoundsFromTransfer

noncomputable section
namespace ArithmeticCore.WeightedCopyFamily
open V V.CenteredGaussianCombinations

theorem explicit_inequalities_hold : ExplicitInequalities2 := fun baseParam 𝒟 e B C h =>
  combine_lifted_inequalities amplified_height_bound_holds (assemble_plane_curve_bound (height_lower_bound_of_homog_span effective_nullstellensatz2)) baseParam 𝒟 e B C
    (combine_relation_state_bounds finite_dual_derivations_exist vertical_tangent_properties relation_extension_holds simple_relation_exists state_bound_of_system_bound weighted_copy_reduction_holds
      (kernel_reduction_holds exists_kernel_vector_of_signed_minors exists_coeff_vanishing_of_relation) baseParam 𝒟 e B C h)

theorem explicit_tower_bounds_exist : weightedBoundFromPairBound :=
  weighted_bound_of_frame_reductions uniform_bound_of_system_bounds block_scale_reduction_holds lead_frame_height_ineq_holds frame_bound_of_general_bound lead_chart_system_bound_holds
    (specialization_cover_from_models_holds finite_generic_realizations2 exit) tuple_height_le_sum_block_heights coordinate_zero_of_missing_block

theorem uniform_of_log_jacobian_height_bound (h : LogJacobianHeightBound3 Set.univ fun C L => C * (1 + L)) : Uniform3 :=
  uniform_of_explicit_tower_bounds explicit_inequalities_hold explicit_tower_bounds_exist h

theorem sharp_inequalities_and_all_degrees (h : ∀ d, LogJacobianHeightBound3 {d} fun C L => L + C) : AbcCriteria :=
  prime_selection_of_inputs explicit_inequalities_hold explicit_tower_bounds_exist h

theorem combined_bounds_of_weighted_tangent_bound (h : HeightFunctions.IsEffective) : CombinedExplicitBoundsForm :=
  combine_explicit_coordinate_bounds explicit_inequalities_hold empty_set_bound_reduction_holds lift_computability h

theorem all_degrees_form_of_tower_bounds {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : weightedMinorHeightBound True Set.univ e (fun n _ => B n) C) :
    NumberFields :=
  all_degrees_of_weighted_bound explicit_inequalities_hold h

end ArithmeticCore.WeightedCopyFamily
