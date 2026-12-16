/- Reading edition
A coordinate-slot point model yields a compatible path model. A measurable
representative and the limiting functional then give a witness to LimitConstruction.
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
  let ⟨J, Δ, hTendstoJ, h⟩ := m.exists_compatible_path_model
  let ⟨M, F, r, gen⟩ := h.exists_functional_rep finite_support_chain_closure
  ⟨⟨J, Δ, M, F, h, r, gen, hTendstoJ.disjointDimensionProduct_rat h r, hTendstoJ.add h r, hTendstoJ.lift h r, hTendstoJ.dist_lift h r⟩⟩

end AuxiliaryTheory
