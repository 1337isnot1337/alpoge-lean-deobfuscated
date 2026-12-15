/- Reading edition
Combines strip filtration, lifting, congruence transfer, and Frobenius inputs to derive
tube lifting, step dependence, bounded quantifier definability, and the final chained
statement.
-/

import P.PureShimura.A.AssemblyOfPairRelationInputs
import P.PureShimura.I.IntegralCosetsAndFinitenessAssembly
import P.PureShimura.L.LocalFinitenessFromEtaleInputs
import P.PureShimura.F.FrobeniusLiftTransferAcrossDomains

set_option autoImplicit false
namespace PureShimura2.LatticeModel.FinalAssembly4
open X TriBits
variable (ty : UniqueFrobeniusLift) (nat : TransportNaturalUnderChartMaps) (hgZero2 : HasInvariantPlacementSize) (fb : factorization3) (w : boundedFiberWitnesses)
include ty hgZero2 fb
theorem lattice_model_main2 : StripFiltrationProperties → congruenceLiftsToTubes := main_of_components5 (axioms_full_lattice_of_inputs ty fb hgZero2)
include nat w
theorem final_statement_of_components : RetractionForLocalCharts → StripDataExists → transcendentalRatioDiscVariation → tubeRelationProperties → galoisConjugationProperties → Level3FrobFrameTransfer → ExistsUniqueTransitionStatement → stepDependsOnlyOnData → transferAcrossDomain → stepEquivariance → stepGaloisCompatibility → stepDiscProximity → HasModel2 := hYBox (codeBit_closed ty nat hgZero2 fb w)
variable (power_series_lift_properties : PowerSeriesLiftProperties) (frobenius_power_series_extension : UniqueFrobeniusPowerSeriesExtension)
include power_series_lift_properties frobenius_power_series_extension
theorem step_dependence_of_inputs (cp : UniversalLiftExists) : ProductCompatibility4 → stepDependsOnlyOnData := split_height_of_pair_axioms (consistentBlockSum_of_components (uniform_lifting_hypotheses_with_pairs (codeBit_closed ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) (axioms_full_lattice_of_inputs ty fb hgZero2) power_series_lift_properties cp)
theorem transfer_across_domain_assembly (cp : UniversalLiftExists) : tubeRelationProperties → FrobeniusStepPreservesCongruence → transferAcrossDomain := sigma_equivariant (consistentBlockSum_of_components (uniform_lifting_hypotheses_with_pairs (codeBit_closed ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) (axioms_full_lattice_of_inputs ty fb hgZero2) power_series_lift_properties cp)
theorem bounded_quantifier_definability_of_inputs (hBase77 : congruenceTransferAlongCovers) (main_of_components5 : congruenceLiftsToTubes) (recoversCoordinates_of_inputs : StripFiltrationProperties) (den : TwistedIterateChartBound) (congruent_to_one_in_group : CongruentToOneInGroup2) (aut : FiniteGrowthAlgebra.domainAutomorphismProperties) : tubeRelationProperties → LevelSubgroupEtaleReduction → AlgebraicChartLiftExists → TransitionExistenceStatement :=
  boundedDefinability_of_components (uniform_pairDeformation_of_goodHash (uniform_lifting_hypotheses_with_pairs (codeBit_closed ty nat hgZero2 fb w) power_series_lift_properties frobenius_power_series_extension) hBase77 main_of_components5 recoversCoordinates_of_inputs den) (uniform_congruentToOne w congruent_to_one_in_group) (evalRight (codeBit_closed ty nat hgZero2 fb w) aut)

end PureShimura2.LatticeModel.FinalAssembly4
