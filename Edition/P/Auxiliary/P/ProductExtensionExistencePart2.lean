/- Reading edition
Combines a positively homogeneous form, a limit relation and a partition filtration model
to show a product extension exists for every pair of disjoint index sets.
-/

module

public import P.Auxiliary.B.BoostedConfigurationEstimatesPart2
public import P.Auxiliary.I.IdentityColumnDefectBoundsPart2
import P.Auxiliary.P.ProductLevelLimitsPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem nonempty_disjoint_index_witness {F : Flat} (hF : F.PositivelyHomogeneous) {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsLimitRelation F r)
    (h0 : PartitionFiltrationModel r) {I I' : Finset BinaryIndex} (hd : Disjoint I I') : Nonempty (ProductExtension r I I') := by
  obtain ⟨F', hF', hm⟩ := exists_homogeneous_reflection F hF
  exact PartitionPathLevels.ComparisonData.nonempty_disjoint_index_witness ⟨hm, hF, hF', h, h0⟩ hd

end AuxiliaryTheory.PlanarValuation
