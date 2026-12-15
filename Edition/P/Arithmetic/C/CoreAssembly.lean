/- Reading edition
Assembles the main core statement from the library axioms by feeding all previously proved
component theorems, from birationality through gauge and local fill lemmas, into a single
encoding step.
-/

import P.Arithmetic.P.PairCoreAssembly
import P.Arithmetic.S.SubspaceDivisorExistence
import P.Arithmetic.B.BirationalityFromTensorExtension
import P.Arithmetic.A.ApproximateSubspaceAssembly
import P.Arithmetic.G.GradedTranslationProof
import P.Arithmetic.N.NumericalGenusBoundAndCore
import P.Arithmetic.C.CutOutInWeightFromAxioms
import P.Arithmetic.P.PairVolumeBoundViaLocalData
import P.Arithmetic.D.DualBasisConstruction
import P.Arithmetic.M.ModelPointsFromCurveHypotheses
import P.Arithmetic.Q.QuinticVanishingSubspace
import P.Arithmetic.G.GaugeNormInfimumBounds
import P.Arithmetic.R.RiemannRochProductInclusions
import P.Arithmetic.P.PairNormCovolumeFormula
import P.Arithmetic.P.PairGaugeInvariantCases
import P.Arithmetic.G.GermUniquenessForPairs
import P.Arithmetic.F.ForwardStepProof
import P.Arithmetic.B.BinomialTowerDimensionBound
import P.Arithmetic.T.TwistedHatNormConstruction
import P.Arithmetic.S.ScalarTwistedFunctionField
import P.Arithmetic.F.ForwardStepConstantBound

namespace ArithmeticCore.ValuedFunctionFields.Pair

theorem done : FunctionFieldInputs → NormMeanDegreeAxioms → MainResults → DerivationLiftProperty → HeightGrowthBounds → Count2 → Core :=
  core_of_inputs2 birational_of_tensor_extension germ_uniqueness_of_generic_roots degree_reduction_of_germ_uniqueness divisor_from_subspace_holds model_points_statement_of_axioms quintic_vanishing_statement tower_dimension_bound_holds mixed_power_rank_bound_of_pencil_bound bounded_step_from_forward_step conjugate_frame_exists asymptotic_restriction
    moving_moment_bound_of_field_facts cut_out_in_weight_of_axioms graded_translation_holds pair_gauge_statement pair_norm_covolume_formula pair_volume_bound_via_local_data dual_of_pairing twisted_hat_norm_construction core_of_auxiliary_results

end ArithmeticCore.ValuedFunctionFields.Pair
