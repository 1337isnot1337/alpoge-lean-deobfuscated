module

import all Notes.BooleanDiagonals.Proof
import all P.Auxiliary.S.SubmodularityOfGroupHeights
meta import Lean

open BooleanDiagonals AuxiliaryTheory

-- Project 11 · P.M00624 · lines 32–50 and 52–67
example : (type_of% @diminishing) =
    (type_of% @TensorValuation.restrictedGrade_insert_sub_antitone) := rfl
example : (type_of% @submodular) = (type_of% @TensorValuation.g_submodular) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``submodularOfDiminishing, ``agreeAfterInsert, ``diminishing, ``submodular,
      ``TensorValuation.restrictedGrade_insert_sub_antitone, ``TensorValuation.g_submodular] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
