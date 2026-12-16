/- Reading edition
Every ShiftData τ admits a realization. First interpret the shift data in a lattice, then
use the chain condition to transport that interpretation to an equivalent closed lattice.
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

theorem real_nonempty : Nonempty τ.Real :=
  let ⟨P⟩ := τ.interpretation_nonempty
  let ⟨_, ⟨e⟩⟩ := P.N.exists_equivalent_closed_lattice P.shiftChainCondition
  P.exists_realization_of_equivalence e

end ShiftData

end AuxiliaryTheory
