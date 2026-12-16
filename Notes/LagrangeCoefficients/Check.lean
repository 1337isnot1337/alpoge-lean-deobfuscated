import Notes.LagrangeCoefficients.Proof
import P.Auxiliary.L.LagrangeCoefficientExtraction
import P.Auxiliary.L.LagrangeBasisAtIntegerNodes
import Lean.Util.CollectAxioms

open AuxiliaryTheory.TensorDegeneration LagrangeCoefficients

-- Compare the two functions themselves, including the implicit number of nodes.
example : @node = @rationalNode := rfl
example : @basisPoly = @lagrangeBasis := rfl

-- Compare theorem statements, including the binders, by definitional equality.
example : (type_of% @LagrangeCoefficients.node_injective) =
    (type_of% @AuxiliaryTheory.TensorDegeneration.node_injective) := rfl
example : (type_of% @eval_basisPoly) = (type_of% @eval_lagrange_basis_node) := rfl
example : (type_of% @natDegree_basisPoly_le) = (type_of% @natDegree_lagrange_basis_le) := rfl
example : (type_of% @coeff_from_samples) = (type_of% @coeff_eq_sum_lagrange_evals) := rfl
example : (type_of% @select_power) = (type_of% @sum_basis_coeff_mul_node_pow) := rfl
example : (type_of% @le_of_constant_error) = (type_of% @le_of_linear_const_bound) := rfl
example : (type_of% @le_of_log_error) = (type_of% @le_of_mul_le_mul_add_log2) := rfl

-- The project-zeros variant has different proofs and the same specifications.
open AuxiliaryTheory

example : @node = @Interpolation2.rationalNode := rfl
example : @basisPoly = @Interpolation2.lagrangeBasis := rfl
example : (type_of% @LagrangeCoefficients.node_injective) =
    (type_of% @Interpolation2.node_injective) := rfl
example : (type_of% @eval_basisPoly) = (type_of% @Interpolation2.eval_lagrange_basis_node) := rfl
example : (type_of% @natDegree_basisPoly_le) =
    (type_of% @Interpolation2.natDegree_lagrange_basis_le) := rfl
example : (type_of% @coeff_from_samples) =
    (type_of% @Interpolation2.coeff_eq_sum_lagrange_evals) := rfl
example : (type_of% @select_power) =
    (type_of% @Interpolation2.sum_basis_coeff_mul_node_pow) := rfl
example : (type_of% @le_of_constant_error) =
    (type_of% @Interpolation2.le_of_linear_const_bound) := rfl
example : (type_of% @le_of_log_error) =
    (type_of% @Interpolation2.le_of_mul_le_mul_add_log2) := rfl

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``node, ``rationalNode, ``basisPoly, ``lagrangeBasis,
      ``LagrangeCoefficients.node_injective, ``AuxiliaryTheory.TensorDegeneration.node_injective,
      ``eval_basisPoly, ``eval_lagrange_basis_node,
      ``natDegree_basisPoly_le, ``natDegree_lagrange_basis_le,
      ``coeff_from_samples, ``coeff_eq_sum_lagrange_evals,
      ``select_power, ``sum_basis_coeff_mul_node_pow, ``select_degree,
      ``le_of_constant_error, ``le_of_linear_const_bound,
      ``le_of_log_error, ``le_of_mul_le_mul_add_log2,
      ``Interpolation2.rationalNode, ``Interpolation2.lagrangeBasis,
      ``Interpolation2.node_injective, ``Interpolation2.eval_lagrange_basis_node,
      ``Interpolation2.natDegree_lagrange_basis_le, ``Interpolation2.coeff_eq_sum_lagrange_evals,
      ``Interpolation2.sum_basis_coeff_mul_node_pow, ``Interpolation2.le_of_linear_const_bound,
      ``Interpolation2.le_of_mul_le_mul_add_log2] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
