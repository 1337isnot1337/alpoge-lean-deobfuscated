/- Reading edition
Shows that the shift data admit a real model. It extracts a presentation from the
available construction and applies its pair-model property to produce the witness.
-/

module

public import P.Auxiliary.R.RealizationInterpretation
public import P.Auxiliary.C.ClosedShiftRealizationsAndGroupActions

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

theorem exists_realization_of_equivalence : Nonempty τ.Real :=
  let ⟨P⟩ := τ.interpretation_nonempty
  let ⟨_, ⟨e⟩⟩ := P.N.exists_equivalent_closed_lattice P.pairModel_property
  P.exists_realization_of_equivalence e

end ShiftData

end AuxiliaryTheory
