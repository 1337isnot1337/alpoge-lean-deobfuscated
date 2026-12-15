/- Reading edition
Chains earlier assemblies to derive conjugation properties from a Jordan decomposition
input, compatibility over covers, frame stability, pair witness integrality, equivariance,
and uniqueness of pair relation targets.
-/

import P.PureShimura.A.AssemblyOfPairRelationInputs
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LevelStructureCongruenceBounds
import P.PureShimura.G.GatheringStructureConsequences
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
namespace PureShimura2.LatticeModel.X
theorem conjugation_prop_of_jordan (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : EffectiveTorusFromUnipotents) (hkLe3 : EffectiveAutomorphismFiniteIndex) : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 7)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) conjugationProp := PureShimura2.LatticeModel.X.LevelledUniform.up ( levelled_prime_gt_three.mono fun e h3 _ _ _ _ _ m f =>
  let ⟨_, s⟩ := exists_rightInverse f; let ⟨v, u, t⟩ := B.intertwine_unipotent_of_section s f.2.1 (B.mem_localPreimage_iff.1 (B.mem_integral_at_three_of_level_three h3 hAlgebra2 coordStepRel_spec m))
  ⟨v, B.U_le_group_of_std hkLe3 e.hH.1 (e.hH.2.1.symm ▸ u), t.symm ▸ rfl⟩)
variable (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (w : boundedFiberWitnesses)
include ty nat hgZero2 fb w
theorem over_compatibility_holds : OverCompatibility := over_compatibility_of_structure (core_structure_of_uniqueness ty nat hgZero2 fb w)
theorem frame_stability_chain (congruent_to_one_in_group : ResidueTrivialInGroup) : IsogenyRelationAxioms → FormalNeighborRelationAxioms → FrameStability2 := frame_stability_of_structure (core_structure_of_uniqueness ty nat hgZero2 fb w) (local_membership_of_bounded_fibers w congruent_to_one_in_group)
variable (power_series_lift_properties : PowerSeriesLiftProperties) (frobenius_power_series_extension : FrobeniusDeformationUnique) (hBase77 : AdjustedDegreeOverTransfer)
include power_series_lift_properties frobenius_power_series_extension hBase77
variable (main_of_components5 : ApproximateSolutionExists) (recoversCoordinates_of_inputs : LiftFiltrationProperties) (den : PairChartExponentBound)
include main_of_components5 recoversCoordinates_of_inputs den
theorem pair_witness_integral_chain : PairWitnessExists → PairWitnessIntegral := pair_witness_integral_of_gathering (gathering_structure_of_inputs (base_structure_of_frobenius (core_structure_of_uniqueness ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den)
theorem pair_relation_equivariant_chain : PairWitnessExists → IsogenyRelationAxioms → FormalNeighborRelationAxioms → GroupStructureAndHeckeTori → PairRelationEquivariant := pair_relation_equivariant_of_gathering (gathering_structure_of_inputs (base_structure_of_frobenius (core_structure_of_uniqueness ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den)
theorem pair_relation_unique_target (exs : PairWitnessExists) (formRelation_main_properties : FormalNeighborRelationAxioms) (congruent_to_one_in_group : ResidueTrivialInGroup) (aut : FiniteGrowthAlgebra.automorphismDecompStatement) (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : EffectiveTorusFromUnipotents) (hkLe3 : EffectiveAutomorphismFiniteIndex) : PairRelationUniqueTarget :=
  box_bounds_of_gathering (gathering_structure_of_inputs (base_structure_of_frobenius (core_structure_of_uniqueness ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den) exs formRelation_main_properties (local_membership_of_bounded_fibers w congruent_to_one_in_group) (structure_with_automorphisms (core_structure_of_uniqueness ty nat hgZero2 fb w) aut) (conjugation_prop_of_jordan hAlgebra2 coordStepRel_spec hkLe3)
end PureShimura2.LatticeModel.X
