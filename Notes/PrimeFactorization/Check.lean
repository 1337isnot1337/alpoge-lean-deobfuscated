import Notes.PrimeFactorization.Proof
import P.ExplicitBounds.R.RationalValuationLogSum
import Lean

open PrimeFactorization

example : (type_of% @integerLog) = (type_of% @AuxiliaryTheory.hasSum_log_mul_padicValInt) := rfl
example : (type_of% @rationalLog) = (type_of% @ArithBounds.has_sum_padic_val_mul_log) := rfl

example : (type_of% @finiteValuationSupport) = (type_of% @ArithBounds.finite_support_padic_val_rat) := rfl
example : (type_of% @commonFactor) = (type_of% @ArithBounds.finsum_padic_val_mul_common_factor) := rfl

-- No nonzero assumption can be needed for the integer theorem.
example : HasSum (fun p : Nat.Primes => Real.log p * padicValInt p 0) (0 : ℝ) := by
  simpa only [Int.cast_zero, abs_zero, Real.log_zero] using integerLog 0

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``integerLog, ``rationalLog, ``finiteValuationSupport, ``commonFactor,
      ``ArithBounds.finite_support_padic_val_rat, ``ArithBounds.finsum_padic_val_mul_common_factor,
      ``AuxiliaryTheory.hasSum_log_mul_padicValInt,
      ``ArithBounds.has_sum_padic_val_mul_log] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  let info ← getConstInfo ``rationalLog
  unless info.getUsedConstantsAsSet.contains ``integerLog do
    throwError "The rational proof no longer uses the integer formula"
  let rule ← getConstInfo ``commonFactor
  for input in [``finiteValuationSupport, ``rationalLog] do
    unless rule.getUsedConstantsAsSet.contains input do
      throwError "The common factor proof no longer uses {input}"
