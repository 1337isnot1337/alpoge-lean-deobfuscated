/- Reading edition
Proves every OrderedMatrixRank on preordered types C and R admits a
RankRealization by gluing realizations of all finite restrictions.
-/

module

public import P.Auxiliary.T.TaggedMatrixRanksAndRealizations
import P.Auxiliary.O.OrderedRankRealizationByPresentations
import P.Auxiliary.R.RankRealizationFromFiniteRestrictions

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

theorem OrderedMatrixRank.nonempty_realization {C R : Type} [Preorder C] [Preorder R] (r :
    OrderedMatrixRank C R) : Nonempty (RankRealization r) :=
  OrderedRankRealization.realization_of_finite_restrictions r fun _ _ => OrderedRankRealization.nonempty_rank_realization _

end AuxiliaryTheory.PlanarValuation
