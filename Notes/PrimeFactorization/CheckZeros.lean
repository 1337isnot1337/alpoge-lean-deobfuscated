import Notes.PrimeFactorization.Proof
import P.Auxiliary.P.PrimeLogValuationSum
import Lean

-- The two source variants declare the same full name. Check them in separate imports.
example : (type_of% @PrimeFactorization.integerLog) =
    (type_of% @AuxiliaryTheory.hasSum_log_mul_padicValInt) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← collectAxioms ``AuxiliaryTheory.hasSum_log_mul_padicValInt
  unless axioms.all (allowed.contains ·) do
    throwError "Unexpected axioms in the alternate integer proof: {axioms}"
