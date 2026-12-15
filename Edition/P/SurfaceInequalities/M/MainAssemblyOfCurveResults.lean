/- Reading edition
Combines the integrality, node identity, node count, local invariant and height comparison
results under a common hypothesis bundle. The assembled statements give the final height
bounds and finiteness conclusions for curves.
-/

import P.SurfaceInequalities.P.PermutationEdgeExpansionCorollaries
import P.SurfaceInequalities.U.UnitRatioOfNodalCharts
import P.SurfaceInequalities.L.LocalNodeInvariantComparison
import P.SurfaceInequalities.E.EtaleLocalNodeNormalForm
import P.SurfaceInequalities.M.ModelBaseChangeAndLocalNodes
import P.SurfaceInequalities.M.ModelNodeCountCharacterization
import P.SurfaceInequalities.S.StandardNodeRingXYMinusB
import P.SurfaceInequalities.E.EtaleNodeChartCriterion
import P.SurfaceInequalities.N.NodeIdentitiesForNodalModels
import P.SurfaceInequalities.N.NonSmoothPointEmbeddingIntoNodeData
import P.SurfaceInequalities.F.FinalHeightBoundDerivation
import P.SurfaceInequalities.G.GenericPointReduction
import P.SurfaceInequalities.S.SpreadGainVersusNodeThickness

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2

theorem spread_gain_iff_thickness (k : GaloisBasis) : SpreadGainIffThickness := spread_gain_iff_thickness_proof k standard_node_properties node_chart_criterion_proof

theorem node_identities (k : GaloisBasis) : NodeIdentities2 :=
  NodeIdentityProof k.toSchemeInputs2 (integral_normalization_proof k) (generic_reduction_proof k.toSchemeInputs2 (integral_normalization_proof k)) standard_node_properties (etale_node_normal_form_proof k) node_chart_criterion_proof


theorem model_node_count_criterion (k : GaloisBasis) : NodeCountModelCriterion :=
  model_node_count_proof k (integral_normalization_proof k) (ChartDifferentials k (integral_normalization_proof k)) (node_identities k) (point_bounds_proof k.toSchemeInputs2 (integral_normalization_proof k) (node_identities k))

theorem local_invariant_identities (k : GaloisBasis) : LocalInvariantIdentities := local_invariants_proof k (integral_normalization_proof k) (ChartDifferentials k (integral_normalization_proof k)) (node_identities k)
  (point_bounds_proof k.toSchemeInputs2 (integral_normalization_proof k) (node_identities k)) (LocalizedDerivations k) (spread_gain_iff_thickness k) (model_node_count_criterion k)

theorem node_sum_height_bound (k : GaloisBasis) : NodeSumHeightBound := node_sum_height_bound_proof (node_identities k) (local_invariant_identities k)
  (NodeBaseChange k.toSchemeInputs2 (integral_normalization_proof k) (generic_reduction_proof k.toSchemeInputs2 (integral_normalization_proof k)) (LocalizedDerivations k))

theorem height_bound_transfer (k : GaloisBasis) : HeightBoundTransfer := height_bound_transfer_proof (degree_formula k) (section_rank_formula k) (local_invariant_identities k) (node_sum_height_bound k)

theorem main_conclusions (k : GaloisBasis) : MainConclusions2 := main_conclusions_proof (height_bound_transfer k) (local_invariant_identities k)

end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
