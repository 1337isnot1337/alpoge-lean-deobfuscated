import ArtinHolomorphy.IntegerPowerProduct
import P.Zeta.E.EntireIntegerPowerProduct
import Lean

/-!
Compare the teaching theorem with the complete type of the reversible
P.M30959 theorem. The teaching module builds from Mathlib alone; only this
checker imports the original proof. Also inspect the dependency graph so
that a future alias or indirect call cannot silently delegate to the source.
-/

open ArtinHolomorphyTeaching

set_option smartUnfolding false in
example : (type_of% @entireExtensionOfIntegerPowerProduct) =
    (type_of% @ZetaTheory.AuxiliaryInterpolation.exists_entire_prod_zpow) := rfl

open Lean in
set_option maxHeartbeats 16000000 in
run_cmd do
  let translated := ``entireExtensionOfIntegerPowerProduct
  let original := ``ZetaTheory.AuxiliaryInterpolation.exists_entire_prod_zpow
  let archivedSpelling := `w920300.w930170.w725925
  let expected : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for declaration in [original, translated] do
    let axioms ← collectAxioms declaration
    let extra := axioms.filter fun name => !(expected.contains name)
    let missing := expected.filter fun name => !(axioms.contains name)
    unless extra.isEmpty && missing.isEmpty do
      throwError "Unexpected axiom set for {declaration}: extra {extra}; missing {missing}"
    logInfo m!"Checked exact standard axioms for {declaration}: {axioms}"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[translated]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      if name == original || name == archivedSpelling then
        throwError "Translation delegates to the original theorem {name}"
      if let some info := env.find? name then
        for dependency in info.getUsedConstantsAsSet do
          unless seen.contains dependency do
            pending := pending.push dependency
  logInfo m!"Checked exact type of {translated} against {original}; no dependency on the original"
