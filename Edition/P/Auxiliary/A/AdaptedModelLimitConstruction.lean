/- Reading edition
Builds a limit construction from adapted model data on pairs of naturals, using a
measurable representative and the finite support chain closure.
-/

module

public import P.Auxiliary.S.SpecializedBoundConsequence

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem PointModel.limitConstruction_nonempty (m : PointModel CoordSlot) : Nonempty LimitConstruction :=
  let ⟨J, Δ, hIndexJ, h⟩ := m.exists_compatible_imported_model
  let ⟨M, F, r, gen⟩ := h.exists_measurable_rep finite_support_chain_closure
  ⟨⟨J, Δ, M, F, h, r, gen, hIndexJ.abelianProd h r, hIndexJ.add h r, hIndexJ.lift h r, hIndexJ.dist_lift h r⟩⟩

end AuxiliaryTheory
