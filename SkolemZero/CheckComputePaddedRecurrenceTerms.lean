import P.Roth.R.RecurrenceSequenceComputability
import SkolemZero.ComputePaddedRecurrenceTerms
import Lean

/-!
Compare all 24 declarations in the project-03 P.M65092 adaptation:
18 theorem types and six definition types and values.
-/

open ArithmeticCore.Roth2.Subspace2

set_option smartUnfolding false in
example : RecSeqListComputableSpec =
    (Computable fun input : (List ℤ × List ℤ) × ℕ =>
      paddedSkolemSequence input.1.1 input.1.2 input.2) := rfl

open Lean Elab Command in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let some originalModule := env.getModuleIdx? `P.Roth.R.RecurrenceSequenceComputability
    | throwError "Missing the original P.M65092 reading module"
  let some teachingModule := env.getModuleIdx? `SkolemZero.ComputePaddedRecurrenceTerms
    | throwError "Missing the P.M65092 teaching module"
  let privateNames := env.constants.fold (init := ({} : NameMap Name)) fun mapped mangled _ =>
    if let some visible := privateToUserName? mangled then mapped.insert visible mangled else mapped
  let declarations : List (Name × Name) := [
    (`ArithmeticCore.Roth2.Subspace2.encode_intEquivNatSumNat, `SkolemZeroTeaching.integerSignEncodingAgrees),
    (`ArithmeticCore.Roth2.Subspace2.primrec_intEquivNatSumNat, `SkolemZeroTeaching.integerSignEncodingPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.primrec_intEquivNatSumNat_symm, `SkolemZeroTeaching.integerSignDecodingPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.intSplitPosNeg, `SkolemZeroTeaching.integerParts),
    (`ArithmeticCore.Roth2.Subspace2.natPairSubInt, `SkolemZeroTeaching.integerOfParts),
    (`ArithmeticCore.Roth2.Subspace2.primrec_intSplitPosNeg, `SkolemZeroTeaching.integerPartsPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.primrec_natPairSubInt, `SkolemZeroTeaching.integerOfPartsPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.primrec2_int_add, `SkolemZeroTeaching.integerAdditionPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.primrec2_int_mul, `SkolemZeroTeaching.integerMultiplicationPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.primrec_list_int_sum, `SkolemZeroTeaching.integerListSumPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.listRecNextTerm, `SkolemZeroTeaching.nextWindowValue),
    (`ArithmeticCore.Roth2.Subspace2.listRecStep, `SkolemZeroTeaching.slideListWindow),
    (`ArithmeticCore.Roth2.Subspace2.listRecInit, `SkolemZeroTeaching.initialListWindow),
    (`ArithmeticCore.Roth2.Subspace2.listRecEval, `SkolemZeroTeaching.evaluateListWindow),
    (`ArithmeticCore.Roth2.Subspace2.listRecNextTerm_ofFn, `SkolemZeroTeaching.nextWindowValueFromFinState),
    (`ArithmeticCore.Roth2.Subspace2.ofFn_recStep_eq_listRecStep, `SkolemZeroTeaching.oneUpdateCommutesWithListWindow),
    (`ArithmeticCore.Roth2.Subspace2.listRecStep_iterate_ofFn, `SkolemZeroTeaching.iteratedWindowMatchesFinState),
    (`ArithmeticCore.Roth2.Subspace2.listRecStep_nil_iterate, `SkolemZeroTeaching.emptyCoefficientWindow),
    (`ArithmeticCore.Roth2.Subspace2.listRecEval_eq_recSeqList, `SkolemZeroTeaching.listWindowEvaluatesSpecifiedTerm),
    (`ArithmeticCore.Roth2.Subspace2.primrec2_listRecNextTerm, `SkolemZeroTeaching.nextWindowValuePrimrec),
    (`ArithmeticCore.Roth2.Subspace2.primrec2_listRecStep, `SkolemZeroTeaching.slideListWindowPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.primrec2_listRecInit, `SkolemZeroTeaching.initialListWindowPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.primrec_listRecEval, `SkolemZeroTeaching.evaluateListWindowPrimrec),
    (`ArithmeticCore.Roth2.Subspace2.computable_recSeqList, `SkolemZeroTeaching.computePaddedRecurrenceTerms)]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut teachingDecls : Array Name := #[]
  for (oldVisible, newVisible) in declarations do
    let original := (privateNames.find? oldVisible).getD oldVisible
    let teaching := (privateNames.find? newVisible).getD newVisible
    unless env.getModuleIdxFor? original == some originalModule &&
        env.getModuleIdxFor? teaching == some teachingModule do
      throwError "Unexpected declaration origin: {oldVisible}, {newVisible}"
    let oldInfo ← getConstInfo original
    let newInfo ← getConstInfo teaching
    unless oldInfo.levelParams.length == newInfo.levelParams.length do
      throwError "Universe arity mismatch: {oldVisible}, {newVisible}"
    let levels := oldInfo.levelParams.map Level.param
    let sameType ← liftTermElabM do
      Lean.Meta.isDefEq (oldInfo.instantiateTypeLevelParams levels) (newInfo.instantiateTypeLevelParams levels)
    unless sameType do
      throwError "Full type mismatch: {oldVisible}, {newVisible}"
    match oldInfo, newInfo with
    | .defnInfo _, .defnInfo _ =>
      let sameValue ← liftTermElabM do
        Lean.Meta.withTransparency .all <| Lean.Meta.isDefEq
          (oldInfo.instantiateValueLevelParams! levels) (newInfo.instantiateValueLevelParams! levels)
      unless sameValue do
        throwError "Definition value mismatch: {oldVisible}, {newVisible}"
    | .thmInfo _, .thmInfo _ => pure ()
    | _, _ => throwError "Declaration kind mismatch: {oldVisible}, {newVisible}"
    let oldAxioms ← collectAxioms original
    let newAxioms ← collectAxioms teaching
    for (name, axioms) in [(oldVisible, oldAxioms), (newVisible, newAxioms)] do
      let extra := axioms.filter fun axiomName => !(allowedAxioms.contains axiomName)
      unless extra.isEmpty do
        throwError "Unexpected axioms in {name}: {extra}"
    logInfo m!"Compared {oldVisible} and {newVisible}: original axioms {oldAxioms}, teaching axioms {newAxioms}"
    teachingDecls := teachingDecls.push teaching

  -- Follow proof bodies and types, not just import declarations.
  let mut seen : NameSet := {}
  let mut pending := teachingDecls
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if env.getModuleIdxFor? name == some originalModule then
        throwError "The teaching passage depends on the P.M65092 reading declaration {name}"
      let some info := env.find? name | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  logInfo "The teaching passage has no dependency on the P.M65092 reading module"
