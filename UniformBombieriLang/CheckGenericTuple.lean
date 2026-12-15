import P.AdditionalResults.G.GenericPointsAndCosetCovers
import UniformBombieriLang.GenericTuple
import Lean

/-!
Check the exact type of project-04 P.M95177's `gen` and reject
delegation to any declaration in its reversible module.
-/

set_option smartUnfolding false in
example :
    (type_of% @GenericTupleTeaching.existsTupleWithExactRelations) =
      (type_of% @UniformBounds2.genericPoint4.gen) := rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``GenericTupleTeaching.existsTupleWithExactRelations
  let reversible := ``UniformBounds2.genericPoint4.gen
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let some teachingModule := env.getModuleIdxFor? teaching
    | throwError "Could not locate the imported teaching module"
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible proof module"

  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  let mut usedPrimeIdeal := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some reversibleModule then
        throwError "Teaching proof depends on the reversible proof module: {name}"
      if origin == some teachingModule &&
          privateToUserName name == `GenericTupleTeaching.vanishingIdealIsPrime then
        usedPrimeIdeal := true
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless usedPrimeIdeal do
    throwError "Teaching proof did not use the prime vanishing ideal argument"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
