import Notes.TensorPowers.Proof
import P.Auxiliary.T.TensorDegenerationByInterpolation
import P.Auxiliary.T.TensorDegenerationAndColorConstraints
import Lean

open TensorPowers AuxiliaryTheory AuxiliaryTheory.TensorDegeneration

-- Compare both definition bodies as well as all nine declaration types.
example : (type_of% @transformedEntry) = (type_of% @polynomialLocalApply2) := rfl
example : @transformedEntry = @polynomialLocalApply2 := rfl
example : (type_of% @degreeBudget) = (type_of% @degreeBound) := rfl
example : @degreeBudget = @degreeBound := rfl

example : (type_of% @entryDegree) = (type_of% @natDegree_polynomial_local_apply_le) := rfl
example : (type_of% @evaluateEntry) = (type_of% @eval_polynomial_local_apply) := rfl
example : (type_of% @firstProductCoeff) = (type_of% @coeff_prod_of_lower_coeffs_zero) := rfl
example : (type_of% @scaleOneVertex) = (type_of% @local_apply_scale_one_factor) := rfl
example : (type_of% @interpolatePower) = (type_of% @tensor_pow_eq_interpolation_sum) := rfl
example : (type_of% @sumOfRestrictions) =
    (type_of% @DegeneratesWith.tensorPow_eq_sum_localApply) := rfl
example : (type_of% @valuationMonotone) =
    (type_of% @TensorValuation.val_le_of_degenerates_with) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``entryDegree, ``evaluateEntry, ``firstProductCoeff, ``scaleOneVertex,
      ``interpolatePower, ``sumOfRestrictions, ``powerBound, ``valuationMonotone,
      ``natDegree_polynomial_local_apply_le, ``eval_polynomial_local_apply,
      ``coeff_prod_of_lower_coeffs_zero, ``local_apply_scale_one_factor,
      ``tensor_pow_eq_interpolation_sum, ``DegeneratesWith.tensorPow_eq_sum_localApply,
      ``TensorValuation.val_le_of_degenerates_with] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
  for (name, steps) in [
      (``valuationMonotone, [``sumOfRestrictions, ``powerBound]),
      (``sumOfRestrictions, [``interpolatePower, ``scaleOneVertex]),
      (``interpolatePower, [``entryDegree, ``evaluateEntry, ``firstProductCoeff])] do
    let info ← getConstInfo name
    for step in steps do
      unless info.getUsedConstantsAsSet.contains step do
        throwError "{name} no longer uses {step}"
