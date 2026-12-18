import P.Auxiliary.L.LagrangeCoefficientExtraction

/-!
# How a mismatch moves a coefficient

First interpolate in the rational node. At most one index w survives.
Its degree in X exceeds the cutoff by exactly the square of the label difference.
-/

open Finset Polynomial
open AuxiliaryTheory.TensorDegeneration (rationalNode lagrangeBasis sum_basis_coeff_mul_node_pow)

namespace EqualitySelector

-- Project 11 · P.M36926 · lines 53–59
theorem degree_gap {M D τ h w : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (hw : h + D = τ + w) :
    (((M - h) ^ 2 + τ * (M + 2 * D + (M - τ)) + 2 * (M - τ) * w : ℕ) : ℤ) =
      (2 * M * D + M ^ 2 : ℕ) + ((h : ℤ) - τ) ^ 2 := by
  have index : (w : ℤ) = h + D - τ := by omega
  push_cast [Nat.cast_sub hτ, Nat.cast_sub hh]
  rw [index]
  ring

-- Project 11 · P.M36926 · lines 61–73 · adapted
/-- For fixed w the dependence on the node is just its (τ + w)-th power. -/
theorem filter_powers {N τ : ℕ} (k a b m : ℕ) (Q : ℚ[X]) (hQ : τ + Q.natDegree < N) :
    ∑ j : Fin N, C ((lagrangeBasis j).coeff k) * X ^ a *
        (C (rationalNode j ^ τ) * X ^ b * Q.comp (C (rationalNode j) * X ^ m)) =
      ∑ w ∈ range (Q.natDegree + 1),
        if k = τ + w then C (Q.coeff w) * X ^ (a + b + m * w) else 0 := by
  simp only [comp_eq_sum_left, sum_over_range Q (f := fun e c => C c * _ ^ e) (by simp), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  have hnode : τ + w < N := by have := mem_range.mp hw; omega
  -- Sum the scalar weights before multiplying by the common polynomial.
  calc
    _ = C (∑ j : Fin N, (lagrangeBasis j).coeff k * rationalNode j ^ (τ + w)) *
        (C (Q.coeff w) * X ^ (a + b + m * w)) := by
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_pow, mul_pow, pow_add, ← pow_mul]
      ring
    _ = _ := by
      rw [sum_basis_coeff_mul_node_pow hnode]
      split <;> simp

/-- A surviving index gives the entire polynomial, even if w is past the degree of Q. -/
theorem selected_monomial {N τ k w : ℕ} (a b m : ℕ) (Q : ℚ[X])
    (hQ : τ + Q.natDegree < N) (hw : k = τ + w) :
    ∑ j : Fin N, C ((lagrangeBasis j).coeff k) * X ^ a *
        (C (rationalNode j ^ τ) * X ^ b * Q.comp (C (rationalNode j) * X ^ m)) =
      C (Q.coeff w) * X ^ (a + b + m * w) := by
  rw [filter_powers _ _ _ _ Q hQ, sum_eq_single w, ite_eq_left hw]
  · intro v _ hv
    exact ite_eq_right (by omega)
  · intro h
    rw [ite_eq_left hw, coeff_eq_zero_of_natDegree_lt (p := Q) (by simpa using h)]
    simp

-- Project 11 · P.M36926 · lines 75–97 · adapted
theorem quadratic_filter {N M D τ h : ℕ} (hτ : τ ≤ M) (hh : h ≤ M) (Q : ℚ[X])
    (hQ : τ + Q.natDegree < N) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ j : Fin N, C ((lagrangeBasis j).coeff (h + D)) * X ^ (M - h) ^ 2 *
        (C (rationalNode j ^ τ) * X ^ (τ * (M + 2 * D + (M - τ))) *
          Q.comp (C (rationalNode j) * X ^ (2 * (M - τ))))).coeff i =
      if i = 2 * M * D + M ^ 2 then if τ = h then Q.coeff D else 0 else 0 := by
  by_cases hmatch : τ = h
  · subst h
    have degree := degree_gap hτ hτ (rfl : τ + D = τ + D)
    rw [sub_self, zero_pow two_ne_zero, add_zero, Nat.cast_inj] at degree
    rw [selected_monomial _ _ _ Q hQ (rfl : τ + D = τ + D), degree, coeff_C_mul_X_pow,
      ite_eq_left rfl]
  rw [ite_eq_right hmatch, ite_self]
  by_cases hindex : τ ≤ h + D
  · have hw : h + D = τ + (h + D - τ) := by omega
    have degree := degree_gap hτ hh hw
    have gap : 0 < ((h : ℤ) - τ) ^ 2 := sq_pos_of_ne_zero (by omega)
    rw [selected_monomial _ _ _ Q hQ hw, coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · -- Subtraction in ℕ would truncate here. There is no surviving index.
    rw [filter_powers _ _ _ _ Q hQ, sum_eq_zero, coeff_zero]
    intro w _
    exact ite_eq_right (by omega)

end EqualitySelector
