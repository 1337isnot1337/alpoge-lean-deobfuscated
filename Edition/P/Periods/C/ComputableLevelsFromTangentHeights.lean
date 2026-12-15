/- Reading edition
Combines weighted tangent height bounds with iterated degree estimates to produce level
height bounds and proves computability of the chosen levels and height functions.
-/

import P.Periods.Q.QuantitativeThetaMatrixDescent
import P.Periods.S.SmallHeightThetaRelations
import P.Periods.C.ComputableThetaHeightComparisonLevels
import P.Periods.S.SimultaneousThetaTorsionNonvanishing
import P.Periods.T.ThetaRelationsAnnihilateJets
import P.Periods.T.ThetaHeightAtDivisionPoints

namespace PeriodLatticeRealization

open HeightFunctions HeightConstants

def scaledDegreeFactorial (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  reductionConstant g * (degree3 e (projectionBoundConstant g (reductionConstant g)) g (reductionConstant g)).factorial

def systemBound (e : ℕ → ℕ) (g : ℕ) : ℕ :=
  Bound3.bound e (size (projectionBoundConstant g (reductionConstant g)) g (reductionConstant g))

def parameterizedHeightSumBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g M d : ℕ) : ℕ :=
  systemBound e g * (logHeightComparisonConstant (combinedCoordinateBound g M (4 * (g + 1).factorial)) + 1) * d +
    ∑ n ∈ Finset.range (systemBound e g), C n d

def specializedHeightSumBound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := parameterizedHeightSumBound e C g (scaledDegreeFactorial e g) d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem base_level_ne_zero (g : ℕ) : reductionConstant g ≠ 0 := by
  unfold reductionConstant
  positivity

theorem eight_dvd_base_level (g : ℕ) : 8 ∣ reductionConstant g :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _

theorem scaled_degree_factorial_ne_zero (e : ℕ → ℕ) (g : ℕ) : scaledDegreeFactorial e g ≠ 0 :=
  mul_ne_zero (base_level_ne_zero g) (Nat.factorial_ne_zero _)

theorem level_height_of_weighted_tangent (h : EliminationBound e C) {g M : ℕ} (hM : M ≠ 0) (hd : scaledDegreeFactorial e g ∣ M) :
    ThetaHeightBound2 g M (parameterizedHeightSumBound e C g M) :=
  matrix_descent_of_tangent_bounds h relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing (projective_chart_bounds_hold relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing)
    (even_iff_two_dvd.2 ((show 2 ∣ 8 by norm_num).trans (eight_dvd_base_level g)))
    ((theta_reduction_domain_explicit g).theta_nonvanishing_of_reduction theta_first_jet_translation_law exists_change_of_forward_steps (base_level_ne_zero g)) hM hd
    ((theta_reduction_domain_explicit g).height_comparison_of_reduction_domain theta_first_jet_translation_law exists_change_of_forward_steps exists_nonzero_theta_level_two jet_norm_le_of_reduced bounded_theta_coordinate_expansion (by positivity) hM
      ((show 4 ∣ 8 by norm_num).trans (eight_dvd_base_level g)) ((dvd_mul_right _ _).trans hd))

theorem level_bounds_of_weighted_tangent2 (h : EliminationBound e C) : UniformThetaHeightBound (scaledDegreeFactorial e) (specializedHeightSumBound e C) := fun g =>
  ⟨scaled_degree_factorial_ne_zero e g, (eight_dvd_base_level g).mul_right _, level_height_of_weighted_tangent h (scaled_degree_factorial_ne_zero e g) dvd_rfl⟩

theorem computable_base_level_and_degree :
    Computable reductionConstant ∧ Computable fun g => projectionBoundConstant g (reductionConstant g) :=
  have h : Computable reductionConstant := by
    unfold reductionConstant
    fun_prop
  ⟨h, computable_projectionBound.comp .id h⟩

theorem computable_dimension_iteration_bound (he : Computable e) : Computable (systemBound e) := by
  have h := (Bound3.computable_bound6 he).comp
    ((computable_degree_and_size computable_projectionBound).2.comp (Computable.id.pair computable_base_level_and_degree.1))
  unfold systemBound
  simpa only [id] using h

theorem computable_scaled_degree_factorial (he : Computable e) : Computable (scaledDegreeFactorial e) := by
  have ⟨h₁, h₂⟩ := computable_base_level_and_degree
  have h₃ := (computable_degree_and_size computable_projectionBound).1.comp (Computable.id.pair h₁)
  have h := Computable2.tailComplementSum.mul h₁ (Computable2.tailComplementSum.factorial2 (Computable2.tailComplementSum.add (Computable2.tailComplementSum.add (computable_dimension_iteration_bound he)
    (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.mul h₃ (Computable2.tailComplementSum.pow h₁ (Computable2.tailComplementSum.mul (.const 2) .id))) h₂)) h₂))
  unfold scaledDegreeFactorial degree3
  simpa only [id, systemBound] using h

theorem computable_specialized_height_sum (he : Computable e) (hC : Computable₂ C) : Computable₂ (specializedHeightSumBound e C) := by
  have h₁ : Computable fun x : ℕ × ℕ => systemBound e x.1 := (computable_dimension_iteration_bound he).comp .fst
  have h₂ : Computable fun g => logHeightComparisonConstant (combinedCoordinateBound g (scaledDegreeFactorial e g) (4 * (g + 1).factorial)) :=
    computable_log_height_comparison.comp (computable_combinedCoordinateBound .id (computable_scaled_degree_factorial he) (by fun_prop))
  exact Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.mul h₁ (Computable2.tailComplementSum.add (h₂.comp .fst) (.const 1))) .snd)
    (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (Computable2.tailComplementSum.computable_list_range4 h₁) (h := fun x n => C n x.2) (hC.comp .snd (Computable.snd.comp .fst))))

end PeriodLatticeRealization
