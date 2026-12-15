/- Reading edition
Shows that shift data admits a real model by combining a nonempty interpretation with a
complete measured lattice realization.
-/

module
public import P.Auxiliary.R.RealizationToModelRealization
public import P.Auxiliary.R.RealizationsOfShiftData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace ShiftData
variable {T : Type} [Preorder T] (τ : ShiftData T)

theorem exists_realization4 : Nonempty τ.Real := by
  obtain ⟨P⟩ := τ.interpretation_nonempty
  obtain ⟨C, ⟨e⟩⟩ := MeasuredLattice.exists_equivalent_closed_lattice P.N P.pairModel_property
  exact P.exists_realization4 e

end ShiftData

end AuxiliaryTheory
