/- Reading edition
Chains structural assemblies to obtain approximate solutions, pair relation dependence and
movement properties, pair witness existence, and the final implication from all
intermediate hypotheses.
-/

import P.PureShimura.T.TopLevelAssemblyOfMainInputs
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodHashLevelCombination
import P.PureShimura.S.SplitHeightTransportAssembly
import P.PureShimura.L.LiftDataAssembly
import P.PureShimura.G.GroupTranslatesOfPairData
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
namespace PureShimura2.LatticeModel.FinalAssembly4
open X TriBits
variable (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (w : boundedFiberWitnesses)
include ty hgZero2 fb
theorem approx_solution_exists : LiftFiltrationProperties → ApproximateSolutionExists := ring_data_of_lift_filtration (leveled_axioms_of_uniqueness ty fb hgZero2)
include nat w
theorem final_implication_chain : GoodHashUniform → LiftDataExists → RoutingEqualitiesYieldPairs → FormalNeighborRelationAxioms → FrobeniusTransportCompatible → FrameStability2 → PairRelationUniqueTarget → PairRelationDependsOnData → PairRelationMovesAlong → PairRelationEquivariant → PairRelationFrobeniusTwist → CloseModelsExist → AuxiliaryFamilyExists := lift_data_assembly (core_structure_of_uniqueness ty nat hgZero2 fb w)
variable (power_series_lift_properties : PowerSeriesLiftProperties) (frobenius_power_series_extension : FrobeniusDeformationUnique)
include power_series_lift_properties frobenius_power_series_extension
theorem pair_relation_depends_on_data2 (cp : UniversalLiftExists) : TwoVariableFrobeniusLiftExists → PairRelationDependsOnData := ring_data_of_pair_axioms (frobenius_pair_axioms_of_inputs (base_structure_of_frobenius (core_structure_of_uniqueness ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) (leveled_axioms_of_uniqueness ty fb hgZero2) power_series_lift_properties cp)
theorem pair_relation_moves_along (cp : UniversalLiftExists) : FormalNeighborRelationAxioms → FormTransportPreservesThetaData → PairRelationMovesAlong := conclusion_of_pair_axioms (frobenius_pair_axioms_of_inputs (base_structure_of_frobenius (core_structure_of_uniqueness ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) (leveled_axioms_of_uniqueness ty fb hgZero2) power_series_lift_properties cp)
theorem pair_witness_exists2 (hBase77 : AdjustedDegreeOverTransfer) (main_of_components5 : ApproximateSolutionExists) (recoversCoordinates_of_inputs : LiftFiltrationProperties) (den : PairChartExponentBound) (congruent_to_one_in_group : ResidueTrivialInGroup) (aut : FiniteGrowthAlgebra.automorphismDecompStatement) : FormalNeighborRelationAxioms → LevelSubgroupEtaleReduction → GradedFamilyLiftExists → PairWitnessExists :=
  good_hash_level_combination (gathering_structure_of_inputs (base_structure_of_frobenius (core_structure_of_uniqueness ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den) (local_membership_of_bounded_fibers w congruent_to_one_in_group) (structure_with_automorphisms (core_structure_of_uniqueness ty nat hgZero2 fb w) aut)
end PureShimura2.LatticeModel.FinalAssembly4
