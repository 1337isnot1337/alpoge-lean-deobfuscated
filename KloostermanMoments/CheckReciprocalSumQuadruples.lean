module

import all P.AdditionalResults.F.FiniteFieldReciprocalSumQuadruples
import all ReciprocalSumQuadruples
meta import Lean

open ReciprocalSumTeaching

universe u

set_option smartUnfolding false in
example : (type_of% @equalSumReciprocalSumQuadruples.{u}) =
    (type_of% @equalSumInvSumQuadruples.{u}) := rfl

set_option smartUnfolding false in
example : @equalSumReciprocalSumQuadruples.{u} = @equalSumInvSumQuadruples.{u} := rfl

set_option smartUnfolding false in
example : (type_of% @cardEqualSumReciprocalSumLe.{u}) =
    (type_of% @card_equal_sum_inv_sum_le.{u}) := rfl

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let privateNames := env.constants.fold (init := ({} : NameMap Name)) fun names decl _ =>
    match privateToUserName? decl with
    | some visible => names.insert visible decl
    | none => names
  let some originalPrivate := privateNames.find? `sum_inv_sum_eq_cases
    | throwError "Cannot find the Edition private pair classification"
  let some teachingPrivate := privateNames.find? `ReciprocalSumTeaching.classifyPairs
    | throwError "Cannot find the teaching private pair classification"
  let source ← getConstInfo originalPrivate
  let teaching ← getConstInfo teachingPrivate
  let levels := source.levelParams.map Level.param
  unless teaching.levelParams.length == levels.length do
    throwError "Private classification universe parameters differ"
  let sameType ← liftTermElabM <| Meta.isDefEq
    (source.instantiateTypeLevelParams levels) (teaching.instantiateTypeLevelParams levels)
  unless sameType do
    throwError "Private classification types differ"
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let some sourceIdx := env.getModuleIdx? `P.AdditionalResults.F.FiniteFieldReciprocalSumQuadruples
    | throwError "Edition source module not loaded"
  for (translated, original) in [
      (teachingPrivate, originalPrivate),
      (``equalSumReciprocalSumQuadruples, ``equalSumInvSumQuadruples),
      (``cardEqualSumReciprocalSumLe, ``card_equal_sum_inv_sum_le)] do
    for decl in [translated, original] do
      let axs ← collectAxioms decl
      unless axs.size == allowed.length && axs.all allowed.contains do
        throwError "Unexpected axioms in {decl}: {axs}"
      logInfo m!"Checked {decl}, axioms: {axs}"
    let info ← getConstInfo translated
    if info.value? (allowOpaque := true) |>.isNone then
      throwError "Missing teaching body for {translated}"
    for dep in info.getUsedConstantsAsSet do
      if env.getModuleIdxFor? dep == some sourceIdx then
        throwError "Teaching declaration {translated} uses its Edition source: {dep}"
