import Notes.Centralizer2x2.Proof
import P.AdditionalResults.C.CentralizerOfNonScalar2x2Matrix
import Lean.Util.CollectAxioms

universe u

-- Project 04 · P.M13680 · lines 13–56
example : (type_of% @Centralizer2x2.eq_add_smul_of_commute_not_scalar.{u}) =
    (type_of% @Matrix.eq_add_smul_of_commute_not_scalar.{u}) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Centralizer2x2.commute_entry,
      ``Centralizer2x2.eq_add_smul_of_upper_ne_zero,
      ``Centralizer2x2.eq_add_smul_of_lower_ne_zero,
      ``Centralizer2x2.eq_add_smul_of_diagonal,
      ``Centralizer2x2.eq_add_smul_of_commute_not_scalar,
      ``Matrix.eq_add_smul_of_commute_not_scalar] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
