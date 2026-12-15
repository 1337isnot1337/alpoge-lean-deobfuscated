import P.Roth.C.ComputablePeriodicRecurrenceZeros
import SkolemZero.DescribePeriodicZeros
import Lean

/-!
Compare all nine declarations in the project-03 P.M96593 adaptation:
seven theorem types and two definition types and values.
-/

open ArithmeticCore.Roth2.Subspace2

set_option smartUnfolding false in
example : SkolemZeroSetOfPeriodicSpec =
    (RecSeqListComputableSpec → ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ),
      Computable P → Computable₂ B → UniformZeroPeriodicity P B →
      ∃ describe : List ℤ × List ℤ → List ℕ × List (ℕ × ℕ), Computable describe ∧
        ∀ (input : List ℤ × List ℤ) (index : ℕ),
          paddedSkolemSequence input.1 input.2 index = 0 ↔
            index ∈ (describe input).1 ∨ ∃ progression ∈ (describe input).2,
              progression.1 ≤ index ∧ index % progression.2 = progression.1 % progression.2) := rfl

open Lean Elab Command in
set_option maxHeartbeats 32000000 in
run_cmd do
  let env ← getEnv
  let some originalModule := env.getModuleIdx? `P.Roth.C.ComputablePeriodicRecurrenceZeros
    | throwError "Missing the original P.M96593 reading module"
  let some teachingModule := env.getModuleIdx? `SkolemZero.DescribePeriodicZeros
    | throwError "Missing the P.M96593 teaching module"
  let privateNames := env.constants.fold (init := ({} : NameMap Name)) fun mapped mangled _ =>
    if let some visible := privateToUserName? mangled then mapped.insert visible mangled else mapped
  let declarations : List (Name × Name) := [
    (`ArithmeticCore.Roth2.Subspace2.nat_abs_le_encode, `SkolemZeroTeaching.integerMagnitudeLeCode),
    (`ArithmeticCore.Roth2.Subspace2.maxIntegerEncoding, `SkolemZeroTeaching.maximumIntegerCode),
    (`ArithmeticCore.Roth2.Subspace2.nat_abs_le_max_encoding, `SkolemZeroTeaching.entryMagnitudeLeMaximumCode),
    (`ArithmeticCore.Roth2.Subspace2.max_integer_encoding_primrec, `SkolemZeroTeaching.maximumIntegerCodePrimrec),
    (`ArithmeticCore.Roth2.Subspace2.computable_range_filter_map, `SkolemZeroTeaching.computableBoundedScan),
    (`ArithmeticCore.Roth2.Subspace2.finiteAndPeriodicZeroLists, `SkolemZeroTeaching.describeZeros),
    (`ArithmeticCore.Roth2.Subspace2.recurrence_zero_description_computable, `SkolemZeroTeaching.describeZerosComputable),
    (`ArithmeticCore.Roth2.Subspace2.recurrence_zero_iff_mem_description, `SkolemZeroTeaching.recurrenceZeroIffDescribed),
    (`ArithmeticCore.Roth2.Subspace2.computable_zeros_of_periodicity, `SkolemZeroTeaching.computableZeroSetFromTailPeriodicity)]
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
        throwError "The teaching passage depends on the P.M96593 reading declaration {name}"
      let some info := env.find? name | throwError "Could not inspect dependency {name}"
      for dependency in info.getUsedConstantsAsSet do
        unless seen.contains dependency do
          pending := pending.push dependency
  logInfo "The teaching passage has no dependency on the P.M96593 reading module"
