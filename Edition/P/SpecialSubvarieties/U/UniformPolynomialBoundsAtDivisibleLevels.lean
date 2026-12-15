/- Reading edition
Derives polynomial bounds with a common exponent for all nonzero multiples of a suitable
level divisible by eight from weighted tangent height estimates.
-/

import P.SpecialSubvarieties.E.ExplicitWeightedTangentHeightBounds
import P.Periods.W.WeightedTangentHeightCorollaries

set_option autoImplicit false

namespace PolynomialHeightBounds
open PeriodLatticeRealization NumberField Module

def UniformPolynomialLevelBounds : Prop :=
  ∀ g, ∃ M₀ B : ℕ, M₀ ≠ 0 ∧ 8 ∣ M₀ ∧ ∀ M, M ≠ 0 → M₀ ∣ M → ∃ A : ℕ, ThetaHeightBound2 g M fun d => A * d ^ B

theorem level_bounds_of_weighted_tangent {G : ℕ → ℕ} (h : HeightFunctions.EliminationBound G fun n d => G n * d ^ (G n + 1)) : UniformPolynomialLevelBounds := fun g => by
  obtain ⟨N, c, -, -, hN⟩ := exists_computable_height_comparison
  obtain ⟨hNPos, hNDvd, hI, hH⟩ := hN g
  obtain ⟨m, s, k⟩ : ∃ m s : ℕ, ∀ M, M ≠ 0 → N g * m.factorial ∣ M → ThetaHeightBound2 g M fun d =>
      s * (c g M + 1) * d + ∑ n ∈ Finset.range s, G n * d ^ (G n + 1) :=
    ⟨_, _, fun M M0 hM => matrix_descent_of_tangent_bounds h relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing
      (projective_chart_bounds_hold relation_gradient_kernel theta_height_at_division_points simultaneous_torsion_nonvanishing) (even_iff_two_dvd.2 (dvd_trans (by norm_num) hNDvd)) hI M0
      hM (hH M M0 ((dvd_mul_right _ _).trans hM))⟩
  refine ⟨_, ∑ n ∈ Finset.range s, G n + 1, mul_ne_zero hNPos m.factorial_ne_zero, hNDvd.mul_right _, fun M M0 hM =>
    ⟨s * (c g M + 1) + ∑ n ∈ Finset.range s, G n, fun L _ _ z => (k M M0 hM L z).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) (add_nonneg zero_le_one
        (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L)))))⟩⟩
  beta_reduce
  rw [add_mul, Finset.sum_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.succ_ne_zero _) _))
    (Finset.sum_le_sum fun n hn => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right finrank_pos
      (Nat.succ_le_succ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hn))))

theorem uniform_polynomial_level_bounds : UniformPolynomialLevelBounds := level_bounds_of_weighted_tangent polynomial_weighted_tangent_bound

end PolynomialHeightBounds
