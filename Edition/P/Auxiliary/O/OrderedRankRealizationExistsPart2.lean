/- Reading edition
Shows every ordered matrix rank function over preordered column and row types admits a
rank realization, obtained by applying a general construction of ordered rank
realizations.
-/

module

public import P.Auxiliary.O.OrderedMatrixRankRealizations
import P.Auxiliary.O.OrderedRankRealizationByPresentationsPart2
import P.Auxiliary.S.StackedSubmoduleSystemsAndUltraproducts

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem OrderedMatrixRank.nonempty_associated_structure {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) :
    Nonempty (RankRealization r) :=
  OrderedRankRealization.realization_of_finite_restrictions r fun _ _ => OrderedRankRealization.nonempty_rank_realization _

end AuxiliaryTheory.PlanarValuation
