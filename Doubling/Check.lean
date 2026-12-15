import Doubling.Steps
import P.Zeta.D.DoublingStepCountLogSquareBound
import Lean

open ZetaTheory.ImportedHeightTransferSite.EqualizerDoubling

example : (type_of% @Doubling.existsBudget) = (type_of% @exists_doubling_steps_log_sq_bound) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Doubling.existsBudget, ``exists_doubling_steps_log_sq_bound] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
