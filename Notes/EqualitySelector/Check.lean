import Notes.EqualitySelector.Proof
import P.Auxiliary.P.PolynomialEqualityAndDegreeFilters
import Lean.Util.CollectAxioms

open EqualitySelector AuxiliaryTheory.TensorDegeneration

-- The two constructions agree as functions of all arguments.
example : @evalKernel = @dualValuation := rfl
example : @selector = @exists_rounded_average := rfl

-- These comparisons include the hypotheses and degree bounds.
example : (type_of% @natDegree_evalKernel_le) = (type_of% @natDegree_eval_kernel_le) := rfl
example : (type_of% @coeff_mul_evalKernel) = (type_of% @coeff_mul_eval_kernel) := rfl
example : (type_of% @prod_selector) = (type_of% @prod_selector_eq_basis_mul_kernel) := rfl
example : (type_of% @natDegree_prod_basis_le) = (type_of% @natDegree_prod_lagrange_basis_le) := rfl
example : (type_of% @EqualitySelector.natDegree_prod_selector_le) =
    (type_of% @AuxiliaryTheory.TensorDegeneration.natDegree_prod_selector_le) := rfl
example : (type_of% @coeff_prod_selector) = (type_of% @coeff_prod_selector_eq_indicator) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``evalKernel, ``dualValuation, ``natDegree_evalKernel_le, ``natDegree_eval_kernel_le,
      ``coeff_mul_evalKernel, ``coeff_mul_eval_kernel, ``selector, ``exists_rounded_average,
      ``prod_selector, ``prod_selector_eq_basis_mul_kernel,
      ``natDegree_prod_basis_le, ``natDegree_prod_lagrange_basis_le,
      ``EqualitySelector.natDegree_prod_selector_le,
      ``AuxiliaryTheory.TensorDegeneration.natDegree_prod_selector_le,
      ``coeff_prod_selector, ``coeff_prod_selector_eq_indicator] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
