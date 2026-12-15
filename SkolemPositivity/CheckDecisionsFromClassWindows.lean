import SkolemPositivity.DecisionsFromClassWindows
import Lean

/-!
Compare the exact type with project-03 P.M48845 lines 62–147. Check that the
proof reuses the list-level dichotomy, without delegating to the original
final decision theorem.
-/

open ArithmeticCore.Roth2.Positivity2 SkolemPositivityTeaching

set_option smartUnfolding false in
example : (type_of% @decideNonnegativityFromClassWindows) =
    (type_of% @dichotomy_implies_decision_holds) := rfl

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let translated := ``decideNonnegativityFromClassWindows
  let original := ``dichotomy_implies_decision_holds
  let listDichotomy := ``list_recurrence_sign_dichotomy
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms translated
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {translated}: {extra}"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[translated]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if name == original then
        throwError "Translation delegates to {original}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless seen.contains listDichotomy do
    throwError "Expected the list-level dichotomy {listDichotomy}"
  logInfo m!"Checked {translated} against {original} with axioms {axioms}"
