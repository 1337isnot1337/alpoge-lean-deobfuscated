/- Reading edition
Proves that a point model indexed by the base index type induces a point model indexed by
natural-number pairs by transferring each structural field.
-/

module

public import P.Auxiliary.P.PartitionPathPullbackLimits
import P.Auxiliary.P.PullbackLimitFunctionals

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem PointModel.nonempty_pairIndex_of_binary (m : PointModel BinaryIndex) : Nonempty (PointModel CoordSlot) :=
  open GramFactorization in
  ⟨⟨m.M, m.mass, limitFiltration m, column_span_dimension_move m, gaussian_step_intersections_limit m, limit_filtration_add_of_disjoint m, disjoint_dimension_product_limit m,
    limitFunctional ∘ m.Δ, prime_defects_limit_functional m⟩⟩
end AuxiliaryTheory
