import Notes.EqualitySelector.QuadraticFilter
import P.Auxiliary.P.PolynomialEqualityAndDegreeFilters
import Lean.Util.CollectAxioms

open EqualitySelector AuxiliaryTheory.TensorDegeneration Polynomial

example : (type_of% @degree_gap) = (type_of% @quadratic_exponent_eq) := rfl
example : (type_of% @filter_powers) = (type_of% @sum_lagrange_coeff_mul_comp) := rfl
example : (type_of% @quadratic_filter) = (type_of% @coeff_quadratic_filter) := rfl

-- In the two-site example the mismatch moves the output one degree past the cutoff.
private theorem sample_degree : (X + X ^ 2 + X ^ 3 : ℚ[X]).natDegree ≤ 3 := by
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  all_goals simp

-- Here τ = 0, so the factors involving τ disappear.
example : ∑ j : Fin 9, C ((lagrangeBasis j).coeff 2) * X ^ 4 *
    (X + X ^ 2 + X ^ 3 : ℚ[X]).comp (C (rationalNode j) * X ^ 4) = X ^ 12 := by
  have h := selected_monomial (N := 9) (τ := 0) (k := 2) (w := 2) 4 0 4
    (X + X ^ 2 + X ^ 3) (by have := sample_degree; omega) rfl
  norm_num [coeff_add, coeff_X_pow, coeff_X] at h
  simpa using h

example : ∑ j : Fin 9, C ((lagrangeBasis j).coeff 3) * X *
    (X + X ^ 2 + X ^ 3 : ℚ[X]).comp (C (rationalNode j) * X ^ 4) = X ^ 13 := by
  have h := selected_monomial (N := 9) (τ := 0) (k := 3) (w := 3) 1 0 4
    (X + X ^ 2 + X ^ 3) (by have := sample_degree; omega) rfl
  norm_num [coeff_add, coeff_X_pow, coeff_X] at h
  simpa using h

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``degree_gap, ``quadratic_exponent_eq, ``filter_powers,
      ``sum_lagrange_coeff_mul_comp, ``selected_monomial,
      ``quadratic_filter, ``coeff_quadratic_filter] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
