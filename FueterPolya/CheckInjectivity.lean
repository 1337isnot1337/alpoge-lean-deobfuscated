import P.Arithmetic.I.InjectivityFromRadicalBounds
import FueterPolya.Valuations
import FueterPolya.PrimitiveBound
import FueterPolya.CollisionCases
import FueterPolya.RationalInjection
import Lean

/-!
# Statement and dependency checks for the conditional injection

Project 03 · P.M15143. The ten comparisons test definitional equality of the theorem types
and preserve the radical estimate as an assumption. They do not compare
proof terms for equality or check the separate arithmetic input.

The checker deliberately has no `module` header so that the pinned Lean
loads imported proof bodies. After comparing types and auditing axioms, it
walks the kernel constants used by the teaching proofs, including private
helpers, and rejects any use of an original P.M15143 theorem.
-/

open ArithmeticCore.Deduction2.RationalValues2 FueterPolyaTeaching

-- P.M15143 · lines 8–14 · w697995
set_option smartUnfolding false in
example : (type_of% @oddPowerFixesSmallInteger) = (type_of% @odd_pow_eq_self_of_abs_le_one) := rfl

-- P.M15143 · lines 16–28 · w180286
set_option smartUnfolding false in
example : (type_of% @rightBaseZeroOfPowerEqThreeMulPower) =
    (type_of% @eq_zero_of_pow_eq_three_mul_pow) := rfl

-- P.M15143 · lines 30–45 · w915860
set_option smartUnfolding false in
example : (type_of% @threeTermSubsumNonzero) = (type_of% @three_term_proper_sum_ne_zero) := rfl

-- P.M15143 · lines 47–65 · w372530
set_option smartUnfolding false in
example : (type_of% @fourTermSubsumNonzero) = (type_of% @four_term_proper_sum_ne_zero) := rfl

-- P.M15143 · lines 67–203 · w690467
set_option smartUnfolding false in
example : (type_of% @primitiveWeightedPowerSumAbsLeOne) =
    (type_of% @primitive_power_sum_abs_le_one) := rfl

-- P.M15143 · lines 205–209 · w132494
set_option smartUnfolding false in
example : (type_of% @threeSurvivingPowersHaveAbsLeOne) =
    (type_of% @three_term_power_sum_abs_le_one) := rfl

-- P.M15143 · lines 211–300 · w450191
set_option smartUnfolding false in
example : (type_of% @primitivePowerPairIsUnique) = (type_of% @primitive_power_pair_unique) := rfl

-- P.M15143 · lines 302–331 · w372016
set_option smartUnfolding false in
example : (type_of% @integerPowerPairUniqueOfRadicalBound) = (type_of% @int_power_pair_unique) := rfl

-- P.M15143 · lines 333–338 · w242572
set_option smartUnfolding false in
example : (type_of% @existsIntegerAfterClearingDenominator) =
    (type_of% @exists_int_mul_of_den_dvd) := rfl

-- P.M15143 · lines 340–360 · w462419
set_option smartUnfolding false in
example : (type_of% @rationalPowerPairInjectiveOfRadicalBound) =
    (type_of% @rat_injective_of_radical_bound) := rfl

namespace FueterInjectionReplay

open Lean

/-- Report a dependency path to a forbidden declaration. In the pinned import
order, dependencies precede dependents; an earlier module cannot use the original
target module. Skipping those bodies avoids retraversing Mathlib. -/
private partial def forbiddenPath (env : Environment) (sourceIndex : ModuleIdx)
    (forbidden : NameSet) (pending : List (Name × List Name)) (seen : NameSet) :
    Except String (Option (List Name)) := do
  match pending with
  | [] => return none
  | (declaration, parents) :: rest =>
    if forbidden.contains declaration then
      return some (declaration :: parents).reverse
    let beforeSource := (env.getModuleIdxFor? declaration).any
      (fun owner => decide (owner.toNat < sourceIndex.toNat))
    if seen.contains declaration || beforeSource then
      return ← forbiddenPath env sourceIndex forbidden rest seen
    let some info := env.checked.get.find? declaration
      | throw s!"Missing kernel declaration during proof-use audit: {declaration}"
    let trail := declaration :: parents
    let dependencies := info.getUsedConstantsAsSet.toArray.toList.map (fun name => (name, trail))
    forbiddenPath env sourceIndex forbidden (dependencies ++ rest) (seen.insert declaration)

set_option maxHeartbeats 16000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let sourceModule := `P.Arithmetic.I.InjectivityFromRadicalBounds
  let some sourceIndex := env.getModuleIdx? sourceModule
    | throwError "Missing the reversible P.M15143 module"
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let comparison : List (Name × Name × Name) := [
    (``oddPowerFixesSmallInteger, ``odd_pow_eq_self_of_abs_le_one, `FueterPolya.Valuations),
    (``rightBaseZeroOfPowerEqThreeMulPower, ``eq_zero_of_pow_eq_three_mul_pow, `FueterPolya.Valuations),
    (``threeTermSubsumNonzero, ``three_term_proper_sum_ne_zero, `FueterPolya.Valuations),
    (``fourTermSubsumNonzero, ``four_term_proper_sum_ne_zero, `FueterPolya.Valuations),
    (``primitiveWeightedPowerSumAbsLeOne, ``primitive_power_sum_abs_le_one, `FueterPolya.PrimitiveBound),
    (``threeSurvivingPowersHaveAbsLeOne, ``three_term_power_sum_abs_le_one, `FueterPolya.CollisionCases),
    (``primitivePowerPairIsUnique, ``primitive_power_pair_unique, `FueterPolya.CollisionCases),
    (``integerPowerPairUniqueOfRadicalBound, ``int_power_pair_unique, `FueterPolya.RationalInjection),
    (``existsIntegerAfterClearingDenominator, ``exists_int_mul_of_den_dvd, `FueterPolya.RationalInjection),
    (``rationalPowerPairInjectiveOfRadicalBound, ``rat_injective_of_radical_bound, `FueterPolya.RationalInjection)]
  let mut forbidden : NameSet := {}
  let mut roots : List (Name × List Name) := []
  for (teaching, reading, teachingModule) in comparison do
    let some expectedOwner := env.getModuleIdx? teachingModule
      | throwError "Missing teaching module {teachingModule}"
    unless (env.getModuleIdxFor? teaching).any (fun owner => owner.toNat == expectedOwner.toNat) do
      throwError "{teaching} is not declared in {teachingModule}"
    unless (env.getModuleIdxFor? reading).any (fun owner => owner.toNat == sourceIndex.toNat) do
      throwError "{reading} is not declared in {sourceModule}"
    unless sourceIndex.toNat < expectedOwner.toNat do
      throwError "Import the reversible source before the teaching modules for this audit"
    for declaration in [teaching, reading] do
      let .thmInfo _ ← getConstInfo declaration
        | throwError "Expected a theorem with a proof body: {declaration}"
      let axioms ← collectAxioms declaration
      let unexpected := axioms.filter (fun axiomName => !(allowedAxioms.contains axiomName))
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {declaration}: {unexpected}"
      logInfo m!"Checked {declaration}; axioms: {axioms}"
    forbidden := forbidden.insert reading
    roots := (teaching, []) :: roots
  match forbiddenPath env sourceIndex forbidden roots {} with
  | .error message => throwError "{message}"
  | .ok (some path) => throwError "A teaching proof uses an original P.M15143 theorem: {path}"
  | .ok none => logInfo "No original P.M15143 theorem is used by the ten teaching proofs."

end FueterInjectionReplay
