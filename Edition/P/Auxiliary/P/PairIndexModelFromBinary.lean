/- Reading edition
Shows Nonempty (PointModel CoordSlot) from a PointModel BinaryIndex by keeping M
and mass and transferring the filtration and Δ functionals via BinaryToPair limits.
-/

module

public import P.Auxiliary.B.BinaryPullbacksOfPartitionPathsPart2
import P.Auxiliary.S.SchemeFunctionalPullbackLimits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem PointModel.nonempty_pairIndex_of_binary (m : PointModel BinaryIndex) : Nonempty (PointModel CoordSlot) :=
  ⟨⟨m.M, m.mass, BinaryToPair.limitFiltration m, BinaryToPair.column_span_dimension_move m,
      BinaryToPair.gaussian_step_intersections_limit m, BinaryToPair.limit_filtration_add_of_disjoint m,
      BinaryToPair.disjoint_dimension_product_limit m,
    fun ℓ => BinaryToPair.limitFunctional (m.Δ ℓ), BinaryToPair.prime_defects_limit_functional m⟩⟩

end AuxiliaryTheory
