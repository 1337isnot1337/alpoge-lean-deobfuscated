/- Reading edition
Combines subadditivity and algebraicity properties of transcendence degree to establish
the differential modular rank dichotomy for derivations over algebraically closed constant
fields.
-/

import P.AdditionalResults.D.DifferentialToolkitAssembly
import P.AdditionalResults.A.AlgebraicMatroidTranscendenceDegree
import P.AdditionalResults.D.DerivationExtensionAndConstants
import P.AdditionalResults.R.RamanujanLegendreDerivationFacts
import P.AdditionalResults.B.BracketOrbitTransferAndTangentLift

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.AlgIndependence

open ModularFiniteness.S

theorem differential_rank_dichotomy_holds : ModularFiniteness.DifferentialModularRankDichotomy := by
  have hModelBase := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_union_subadditive_holds
  have hModelAux6 := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_union_algebraic_holds
  have hModelData := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_tower_formula_holds
  have hModelCondition2 := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_base_extension_le_holds
  have hModelInput4 := ModularFiniteness.S.AlgebraicMatroidTrdeg.trdeg_invariant_under_relations_holds
  have hModelEstimate := ModularFiniteness.S.AlgebraicMatroidTrdeg.krull_dim_eq_trdeg_holds
  have weighted_cartan_sq_le := ModularFiniteness.S.derivation_exists_transcendental_holds
  have hStructureBase := ModularFiniteness.S.derivation_kills_algebraic_holds
  have hStructureInput := ModularFiniteness.S.derivation_rank_le_trdeg_holds
  have hStructureAux2 := ModularFiniteness.S.derivation_restricts_to_adjoin_holds
  have hStructureData := ModularFiniteness.S.derivation_preserves_alg_adjoin_holds
  have hStructureCondition := ModularFiniteness.S.constants_preserved_finite_ext_holds
  have hLocalBase := ModularFiniteness.S.RamanujanLegendreFacts.ramanujan_root_derivative_holds
  have hLocalData6 := ModularFiniteness.S.RamanujanLegendreFacts.legendre_form_from_ramanujan_holds
  have hLocalCondition4 := ModularFiniteness.S.RamanujanLegendreFacts.frame_trdeg_bound_holds
  have hLocalInput4 := ModularFiniteness.S.RamanujanLegendreFacts.derivation_projection_nonzero_holds
  have hCombinedInput4 := ModularFiniteness.S.RamanujanLegendreFacts.ramanujan_to_legendre_transfer_holds hStructureCondition hModelInput4
  have hLocalBase2 := ModularFiniteness.S.RamanujanLegendreFacts.omega_vanishes_on_frame_holds
  have hLocalAux8 := ModularFiniteness.S.RamanujanLegendreFacts.omega_bracket_identity_holds
  have hLocalEstimate10 := ModularFiniteness.S.RamanujanLegendreFacts.frame_det_half_holds
  have hLocalRelation2 := ModularFiniteness.S.RamanujanLegendreFacts.frame_quadratic_vector_holds
  have hLocalComparison := ModularFiniteness.S.RamanujanLegendreFacts.frame_derivation_formula_holds
  have hLocalHyp := ModularFiniteness.S.RamanujanLegendreFacts.omega_linear_holds
  have hFirstStep := ModularFiniteness.S.omegaSpan_ne_top_of_low_trdeg hStructureInput hLocalBase2 hLocalHyp
  have hSecondStep := ModularFiniteness.S.omegaSpan_eq_span_constants hLocalBase2 hLocalAux8 hLocalHyp
  have hThirdStep := ModularFiniteness.S.constant_part_bracket_closed_holds hLocalAux8 hLocalHyp
  have hFourthStep := ModularFiniteness.S.constants_ne_top_of_span_ne_top hFirstStep
  have hFifthStep := ModularFiniteness.S.substitution_invariance_holds weighted_cartan_sq_le hLocalEstimate10 hLocalComparison hThirdStep
  have hS := ModularFiniteness.S.orbit_closedness_holds
  have hSixthStep := ModularFiniteness.S.tangent_lift_holds weighted_cartan_sq_le hLocalEstimate10 hLocalRelation2 hLocalComparison
  exact ModularFiniteness.S.main_holds hModelBase hModelAux6 hModelData hModelCondition2 hModelInput4 hModelEstimate weighted_cartan_sq_le hStructureBase hStructureInput hStructureAux2 hStructureData hStructureCondition
    hLocalBase hLocalData6 hLocalCondition4 hLocalInput4 hCombinedInput4 hLocalBase2 hLocalAux8 hLocalEstimate10 hLocalRelation2 hLocalComparison hLocalHyp hFirstStep hSecondStep hThirdStep hFourthStep hFifthStep hS hSixthStep

end ModularFiniteness.AlgIndependence
