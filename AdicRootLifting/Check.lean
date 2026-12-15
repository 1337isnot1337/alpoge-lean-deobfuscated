import P.Arithmetic.A.AdicSimpleRootLifting
import AdicRootLifting.Newton
import Lean

/-!
Compare the exact public type, require the Newton and completion milestones,
and reject delegation to the old module or a finished Mathlib lifting theorem.
-/

universe u

set_option smartUnfolding false in
example :
    (type_of% @AdicRootLifting.existsRootOfUnitDerivativeMod.{u}) =
      (type_of% @ArithmeticCore.SearchHeights2.RealizationExistenceStep.exists_root_of_derivative_unit_mod.{u}) :=
  rfl

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let teaching := ``AdicRootLifting.existsRootOfUnitDerivativeMod
  let reversible := ``ArithmeticCore.SearchHeights2.RealizationExistenceStep.exists_root_of_derivative_unit_mod
  unless (← getConstInfo teaching).isTheorem do
    throwError "{teaching} is not a theorem"
  let some teachingModule := env.getModuleIdxFor? teaching
    | throwError "Could not locate the imported teaching module"
  let some reversibleModule := env.getModuleIdxFor? reversible
    | throwError "Could not locate the imported reversible proof module"

  let finishedLifts : List Name :=
    [`IsAdicComplete.henselianRing, `HenselianRing.is_henselian, `HenselianLocalRing.is_henselian]
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[teaching]
  let mut usedNewtonSquare := false
  let mut usedUnitLift := false
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let origin := env.getModuleIdxFor? name
      if origin == some reversibleModule || finishedLifts.contains name then
        throwError "Teaching proof delegates to an existing lifting argument: {name}"
      if origin == some teachingModule then
        if privateToUserName name == `AdicRootLifting.newtonSquaresResidual then
          usedNewtonSquare := true
        if privateToUserName name == `AdicRootLifting.unitOfUnitModulo then
          usedUnitLift := true
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  unless usedNewtonSquare && usedUnitLift && seen.contains ``IsPrecomplete.prec' &&
      seen.contains ``IsHausdorff.haus' do
    throwError "Missing the Newton, unit-lifting, completeness, or separatedness argument"

  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms teaching
  let extra := axioms.filter fun axiomName => !(allowed.contains axiomName)
  unless extra.isEmpty do
    throwError "Unexpected axioms in {teaching}: {extra}"
  logInfo m!"Checked {teaching}: unchanged type, isolated proof, axioms {axioms}"
