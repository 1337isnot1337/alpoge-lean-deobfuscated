import P.Roth.R.RecurrenceLastCoefficientZero
import SkolemZero.TrailingZeroShift
import Lean

/-!
Compare the value of the shared specification and the types of all three
theorems in the project-03 P.M49425 teaching adaptation, including its
two private theorems.
-/

open ArithmeticCore.Roth2.Subspace2

-- The specification is supplied by P.M75280; no substitute predicate is used.
set_option smartUnfolding false in
example : RecSeqTrailingZeroShiftSpec =
    (∀ (order : ℕ) (coefficients initial : Fin (order + 1) → ℤ),
      coefficients (Fin.last order) = 0 → ∀ index : ℕ,
        reverseStateRecurrenceTerm (order + 1) coefficients initial (index + 1) =
          reverseStateRecurrenceTerm order (fun i => coefficients i.castSucc)
            (fun i => initial i.succ) index) := rfl

open Lean Elab Command in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let privateNames := env.constants.fold (init := ({} : NameMap Name)) fun mapped mangled _ =>
    if let some visible := privateToUserName? mangled then mapped.insert visible mangled else mapped
  let declaredNames : List (Name × Name) := [
    (`ArithmeticCore.Roth2.Subspace2.rec_step_succ_of_last_coeff_zero,
      `SkolemZeroTeaching.suffixEntryAfterStep),
    (`ArithmeticCore.Roth2.Subspace2.iterate_rec_step_succ_of_last_zero,
      `SkolemZeroTeaching.suffixEntryAfterIterating),
    (`ArithmeticCore.Roth2.Subspace2.rec_seq_succ_of_last_coeff_zero,
      `SkolemZeroTeaching.shiftAfterDroppingZeroLastCoefficient)]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut archiveDecls : Array Name := #[]
  let mut teachingDecls : Array Name := #[]
  for (oldVisible, newVisible) in declaredNames do
    let original := (privateNames.find? oldVisible).getD oldVisible
    let teaching := (privateNames.find? newVisible).getD newVisible
    let oldInfo ← getConstInfo original
    let newInfo ← getConstInfo teaching
    unless oldInfo.isTheorem && newInfo.isTheorem do
      throwError "Expected theorems: {oldVisible}, {newVisible}"
    let typesMatch ← liftTermElabM do
      let same ← Lean.Meta.isDefEq oldInfo.type newInfo.type
      pure same
    unless typesMatch do
      throwError "Type mismatch for {oldVisible} and {newVisible}"
    let oldAxioms ← collectAxioms original
    let newAxioms ← collectAxioms teaching
    for (name, axioms) in [(oldVisible, oldAxioms), (newVisible, newAxioms)] do
      let extra := axioms.filter fun a => !(allowed.contains a)
      unless extra.isEmpty do
        throwError "Unexpected axioms in {name}: {extra}"
    logInfo m!"Compared {oldVisible} and {newVisible}: original axioms {oldAxioms}, teaching axioms {newAxioms}"
    archiveDecls := archiveDecls.push original
    teachingDecls := teachingDecls.push teaching

  -- Check proofs, not just the presence or absence of their modules as imports.
  let mut seen : NameSet := {}
  let mut pending := teachingDecls
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if archiveDecls.contains name then
        throwError "Teaching proof delegates to archive declaration {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
