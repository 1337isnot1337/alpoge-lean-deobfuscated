/- Reading edition
Shows that a point model over pair indices yields a nonempty derived structure by
extracting its lattice, filtration and generation data.
-/

module

public import P.Auxiliary.P.ProductAxiomForStoredData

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
  let ⟨M, F, r, gen⟩ := h.exists_measurable_rep chainClosure_reachable
  ⟨⟨J, Δ, M, F, h, r, gen, hIndexJ.abelianProd h r, hIndexJ.add h r, hIndexJ.lift h r, hIndexJ.dist_lift h r⟩⟩
end AuxiliaryTheory
