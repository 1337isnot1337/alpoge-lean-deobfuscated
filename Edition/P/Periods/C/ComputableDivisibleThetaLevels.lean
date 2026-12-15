/- Reading edition
Combines weighted tangent height bounds with a factorial level multiplier to obtain
computable theta height bounds at levels satisfying prescribed divisibility.
-/

import P.Periods.C.ComputableLevelsFromTangentHeights
import P.Periods.P.PeriodLatticeClassificationPredicates

namespace PeriodLatticeRealization

open HeightFunctions HeightConstants

def finalBound5 (e : ℕ → ℕ) (g : ℕ) : ℕ := scaledDegreeFactorial e g * twiceFactorialPeriodBound g

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem rigidity_level_dvd_scaled_level (e : ℕ → ℕ) (g : ℕ) : twiceFactorialPeriodBound g ∣ finalBound5 e g := dvd_mul_left _ _

theorem theta_bounds_of_weighted_tangent (h : EliminationBound e C) :
    UniformThetaHeightBound (finalBound5 e) fun g => parameterizedHeightSumBound e C g (finalBound5 e g) := fun g =>
  have z : finalBound5 e g ≠ 0 :=
    mul_ne_zero (scaled_degree_factorial_ne_zero e g) (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _))
  ⟨z, ((eight_dvd_base_level g).mul_right _).mul_right _, level_height_of_weighted_tangent h z (dvd_mul_right _ _)⟩

theorem computable_scaled_theta_level (he : Computable e) : Computable (finalBound5 e) := by
  have h : Computable fun g => projectionBoundConstant g 2 := computable_projectionBound.comp .id (.const 2)
  have h' : Computable twiceFactorialPeriodBound := by
    unfold twiceFactorialPeriodBound
    exact Computable2.tailComplementSum.mul (.const 2) (Computable2.tailComplementSum.factorial2 (Computable2.tailComplementSum.mul (by fun_prop) h))
  unfold finalBound5
  exact Computable2.tailComplementSum.mul (computable_scaled_degree_factorial he) h'

theorem computable_parameterized_height_sum (he : Computable e) (hC : Computable₂ C) {M : ℕ → ℕ} (hM : Computable M) :
    Computable₂ fun g => parameterizedHeightSumBound e C g (M g) := by
  have h₁ : Computable fun x : ℕ × ℕ => systemBound e x.1 := (computable_dimension_iteration_bound he).comp .fst
  have h₂ : Computable fun g => logHeightComparisonConstant (combinedCoordinateBound g (M g) (4 * (g + 1).factorial)) :=
    computable_log_height_comparison.comp (computable_combinedCoordinateBound .id hM (by fun_prop))
  exact Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.mul h₁ (Computable2.tailComplementSum.add (h₂.comp .fst) (.const 1))) .snd)
    (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (Computable2.tailComplementSum.computable_list_range4 h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

theorem exists_computable_divisible_levels (h : IsEffective) :
    ∃ M C', Computable M ∧ Computable₂ C' ∧ UniformThetaHeightBound M C' ∧ ∀ g, twiceFactorialPeriodBound g ∣ M g :=
  have ⟨e, _, he, hC, h⟩ := h
  ⟨_, _, computable_scaled_theta_level he, computable_parameterized_height_sum he hC (computable_scaled_theta_level he), theta_bounds_of_weighted_tangent h,
    rigidity_level_dvd_scaled_level e⟩

end PeriodLatticeRealization
