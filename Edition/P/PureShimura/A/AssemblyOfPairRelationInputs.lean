/- Reading edition
Combines previously established hypotheses about lifts, congruences, and Frobenius
compatibility to derive isogeny compatibility, pair relation closure and uniqueness,
forward step integrality, equivariance, and a growth statement.
-/

import P.PureShimura.H.HeightConductorBoundLevelLemmas
import P.PureShimura.A.AdelicUnitGroupMembership

set_option autoImplicit false
namespace PureShimura2.LatticeModel.X
theorem secondFactor (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) : consistentBlockSum conjugationProp := consistent_prime_gt_three.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := exists_rightInverse f; let ⟨v, u, t⟩ := B.intertwine_unipotent_of_section s f.2.1 (B.mem_localPreimage_iff.1 (B.mem_local_of_mem_levelSet h3 hAlgebra2 coordStepRel_spec m))
  ⟨v, B.U_le_G2 hkLe3 e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩
variable (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (w : boundedFiberWitnesses)
include ty nat hgZero2 fb w
theorem isogeny_compatible_of_inputs : isogenyCompatibleStructures := uniform_pullback_compatibility (codeBit_closed ty nat hgZero2 fb w)
theorem representationIdentities : RepresentationIdentities := right_independent_of_basis_change (codeBit_closed ty nat hgZero2 fb w)
theorem level3_frob_transfer_of_inputs (congruent_to_one_in_group : CongruentToOneInGroup2) : AdaptedPolynomialBasis → tubeRelationProperties → Level3FrobFrameTransfer := reduction_step3 (codeBit_closed ty nat hgZero2 fb w) (uniform_congruentToOne w congruent_to_one_in_group)
variable (power_series_lift_properties : PowerSeriesLiftProperties) (frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension) (hBase77 : congruenceTransferAlongCovers)
include power_series_lift_properties frobenius_power_series_extension hBase77
theorem pair_relation_closure_of_inputs : forwardStepStability := forward_step_stability_of_uniform (uniform_lifting_hypotheses_with_pairs (codeBit_closed ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77
variable (main_of_components5 : congruenceLiftsToTubes) (recoversCoordinates_of_inputs : StripFiltrationProperties) (den : TwistedIterateChartBound)
include main_of_components5 recoversCoordinates_of_inputs den
theorem pair_relation_unique_of_inputs : forwardStepUniqueness := equiv_scaled_of_common_source (uniform_pairDeformation_of_goodHash (uniform_lifting_hypotheses_with_pairs (codeBit_closed ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den)
theorem forward_step_integrality_of_inputs : TransitionExistenceStatement → forwardStepIntegrality := forward_step_of_pairRelation (uniform_pairDeformation_of_goodHash (uniform_lifting_hypotheses_with_pairs (codeBit_closed ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den)
theorem step_equivariance_of_inputs2 : TransitionExistenceStatement → AdaptedPolynomialBasis → tubeRelationProperties → compatibleLevelsExist → stepEquivariance := step_equivariance_of_inputs (uniform_pairDeformation_of_goodHash (uniform_lifting_hypotheses_with_pairs (codeBit_closed ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den)
theorem main_result (exs : TransitionExistenceStatement) (formRelation_main_properties : tubeRelationProperties) (congruent_to_one_in_group : CongruentToOneInGroup2) (aut : FiniteGrowthAlgebra.domainAutomorphismProperties) (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : UnipotentGeneratedTorusAction) (hkLe3 : Wiring2) : ExistsUniqueTransitionStatement :=
  tow (uniform_pairDeformation_of_goodHash (uniform_lifting_hypotheses_with_pairs (codeBit_closed ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den) exs formRelation_main_properties (uniform_congruentToOne w congruent_to_one_in_group) (evalRight (codeBit_closed ty nat hgZero2 fb w) aut) (secondFactor hAlgebra2 coordStepRel_spec hkLe3)

end PureShimura2.LatticeModel.X
