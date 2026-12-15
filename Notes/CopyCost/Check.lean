import Notes.CopyCost.Proof
import Lean

open CopyCost AuxiliaryTheory

example : (type_of% @copyCost) = (type_of% @TensorValuation.val_colorConstraint_le) := rfl

open Lean Elab Command in
run_cmd do
  let source := `P.Auxiliary.T.TensorDegenerationAndColorConstraints
  let original := fun name => mkPrivateNameCore source name
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let pairs := [
    (``recordColor, original `AuxiliaryTheory.colorConstraintTensor),
    (``withOverhead, original `AuxiliaryTheory.color_val_le_with_overhead),
    (``bundleCopies, original `AuxiliaryTheory.tensorPow_colorConstraintTensor),
    (``logBudget, original `AuxiliaryTheory.log_mul_pow_add_one_le),
    (``outside, original `AuxiliaryTheory.color_val_le_of_notMem),
    (``copyCost, ``TensorValuation.val_colorConstraint_le)]
  for (localName, sourceName) in pairs do
    let a ← getConstInfo localName
    let b ← getConstInfo sourceName
    let same ← liftTermElabM <| Meta.withTransparency .all <| Meta.isDefEq a.type b.type
    unless same do
      throwError "Type mismatch between {localName} and {sourceName}"
    if localName == ``recordColor then
      let some left := a.value? | throwError "Missing teaching definition"
      let some right := b.value? | throwError "Missing source definition"
      let agree ← liftTermElabM <| Meta.withTransparency .all <| Meta.isDefEq left right
      unless agree do throwError "The record tests differ"
    for name in [localName, sourceName] do
      let axioms ← collectAxioms name
      unless axioms.all (allowed.contains ·) do
        throwError "Unexpected axioms in {name}: {axioms}"
  let extra ← collectAxioms ``inside
  unless extra.all (allowed.contains ·) do throwError "Unexpected axioms in inside: {extra}"

  -- The local proof may use the earlier degeneration, but none of the six source results.
  for (name, steps) in [
      (``copyCost, [``inside, ``outside]),
      (``outside, [``withOverhead, ``bundleCopies, ``logBudget]),
      (``withOverhead, [``exists_diagonalColor_degeneration, ``TensorValuation.val_le_of_degenerates_with]),
      (``inside, [``RatRestricts.sub2]), (``bundleCopies, [``recordColor]), (``logBudget, [])] do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in steps do
      unless deps.contains step do throwError "Missing step {step} in {name}"
    for (_, orig) in pairs do
      if deps.contains orig then throwError "{name} uses {orig}"
