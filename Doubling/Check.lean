import Doubling.Steps
import P.Zeta.D.DoublingStepCountLogSquareBound
import Lean

open ZetaTheory.ImportedHeightTransferSite.EqualizerDoubling

example : (type_of% Doubling.existsBudget) = (type_of% exists_doubling_steps_log_sq_bound) := rfl

open Lean in
run_cmd do
  let axioms ← collectAxioms ``Doubling.existsBudget
  unless axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms: {axioms}"
  logInfo m!"Checked doubling budget with axioms {axioms}"
