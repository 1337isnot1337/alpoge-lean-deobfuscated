/- Reading edition
Combine convergence to J, IsPartitionModel and a FunctionalRep on CoordSlot to
obtain DisjointDimensionProduct for finitely adapted paths over ℚ.
-/

module

public import P.Auxiliary.P.PartitionPathLimitGeometry
import P.Auxiliary.D.DisjointDimensionProduct

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace PointModel
variable {m : PointModel CoordSlot} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hTendsto :
    m.tendstoFunctional J) (h : IsPartitionModel PartitionPath.IsFinitelyAdapted J Δ)
  {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : FunctionalRep PartitionPath.IsFinitelyAdapted J M F)
include hTendsto h r
theorem tendstoFunctional.disjointDimensionProduct_rat : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted F := hTendsto.disjointDimensionProduct h r
end PointModel

end AuxiliaryTheory
