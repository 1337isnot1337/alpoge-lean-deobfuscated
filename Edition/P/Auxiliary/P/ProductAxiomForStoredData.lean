/- Reading edition
Records that the underlying structure satisfies the multiplicativity of dimension for
families generated on disjoint index sets, obtained directly from the stored product
hypothesis of the input data.
-/

module

public import P.Auxiliary.U.UltralimitFunctionalModelConstruction
import P.Auxiliary.T.TendstoFunctionalMultiplicativity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace PointModel
variable {m : PointModel CoordSlot} {J : Functional CoordSlot} {Δ : ℕ → Functional CoordSlot} (hIndexJ : m.tendstoFunctional J)
  (h : IsPartitionModel PartitionPath.IsFinitelyAdapted J Δ)
  {M : FiniteRankModel.{0} ℚ} {F : PartitionPath CoordSlot → M.F} (r : DegreeCompatible PartitionPath.IsFinitelyAdapted J M F)
include hIndexJ h r
theorem tendstoFunctional.abelianProd : DisjointDimensionProduct PartitionPath.IsFinitelyAdapted F :=
  hIndexJ.disjointDimensionProduct h r
end PointModel

end AuxiliaryTheory
