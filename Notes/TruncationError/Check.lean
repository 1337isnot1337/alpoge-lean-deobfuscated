import Notes.TruncationError.Proof
import P.Auxiliary.G.GridExpansionNumericalEstimates
import Lean

open TruncationError AuxiliaryTheory.FourPointObstruction.GridExpansion

example : (type_of% @source_bound) = (type_of% @truncation_error_le_exp_neg) := rfl

open Lean in
run_cmd do
  let source := ``truncation_error_le_exp_neg
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let steps := [
    (``source_bound, [``truncation_bound]),
    (``truncation_bound, [``second_le_first, ``blocks_cover]),
    (``second_le_first, []),
    (``blocks_cover, [``Real.log_two_gt_d9]),
    (``blocks_fail_at_215, [``Real.log_two_lt_d9])]
  for name in source :: steps.map Prod.fst do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, expected) in steps do
    let deps := (← getConstInfo name).getUsedConstantsAsSet
    for step in expected do
      unless deps.contains step do throwError "{name} does not use {step}"
    if deps.contains source then throwError "{name} uses the source estimate"
