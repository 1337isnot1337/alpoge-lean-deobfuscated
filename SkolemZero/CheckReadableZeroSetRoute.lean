import SkolemZero.ReadableZeroSetRoute
import P.Roth.S.SkolemReductionAssembly
import Lean

open ArithmeticCore.Roth2.Subspace2

set_option smartUnfolding false in
example :
    (type_of% @SkolemZeroTeaching.describeSkolemZerosFromArithmeticBounds) =
      (type_of% @skolem_computability_reduction) := rfl

open Lean in
set_option maxHeartbeats 24000000 in
run_cmd do
  let adapted := ``SkolemZeroTeaching.describeSkolemZerosFromArithmeticBounds
  let archived := ``skolem_computability_reduction
  let bypass := ``recurrence_effective_with_columns
  let required := [``SkolemZeroTeaching.shiftAfterDroppingZeroLastCoefficient,
    ``SkolemZeroTeaching.computePaddedRecurrenceTerms,
    ``SkolemZeroTeaching.computableZeroSetFromTailPeriodicity]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for d in [adapted, archived] do
    let a ← collectAxioms d
    unless (a.filter fun n => !(allowed.contains n)).isEmpty do
      throwError "Unexpected axioms in {d}: {a}"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[adapted]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      if n == archived || n == bypass then
        throwError "Assembly delegates to an original assembly: {n}"
      -- The Edition and teaching route are the only modules that can
      -- refer back to the original assembly or contain a teaching milestone.
      let inRoute := match env.getModuleIdxFor? n with
        | none => true
        | some idx =>
          let owner := env.header.moduleNames[idx.toNat]!
          (`P.Roth).isPrefixOf owner || (`SkolemZero).isPrefixOf owner
      if inRoute then
        if let some info := env.find? n then
          for k in info.getUsedConstantsAsSet do
            unless seen.contains k do pending := pending.push k
  for d in required do
    unless seen.contains d do
      throwError "Missing teaching milestone in the assembly: {d}"
  logInfo "Exact original type, standard axioms, and all three teaching milestones checked."
