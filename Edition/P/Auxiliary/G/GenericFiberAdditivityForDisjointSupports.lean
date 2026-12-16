/- Reading edition
Proves that for cone input data whose filtration steps are generated from disjoint index
sets, the generic fiber of a summed configuration equals the sum of generic fibers at each
nonzero rational point.
-/

module

public import P.Auxiliary.C.ConeInputAndLocalPlaceData
public import P.Analytic.S.SingleModuleReexportJ
import P.Auxiliary.I.IndependentSystemsGenericFiberAdditivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem ArithmeticModel.genericFiber_add_of_disjoint (A : ArithmeticModel) {k} (E E' E'' : LocalModels.Data2 A.M k) (I I' : Finset CoordSlot)
    (hI : Disjoint I I')
    (h : ∀ v a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v)
    (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).eval2 p = (E.h A.mass).eval2 p ⊞₂ (E'.h A.mass).eval2 p := by
  exact LocalModels.add (fun S T hS hT => A.prod.linear_independent_of_cover hI S hS T hT) E E' E'' h h' hg hz p hp
end AuxiliaryTheory
