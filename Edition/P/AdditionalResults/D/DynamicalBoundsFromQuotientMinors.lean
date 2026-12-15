/- Reading edition
Uses a quotient minor height bound to derive explicit counts for small points, preperiodic
points, and elliptic torsion, together with a nonpreperiodic height lower bound.
-/

import P.AdditionalResults.E.ExceptionalPolynomialDegreeBounds
import P.AdditionalResults.E.ExplicitDynamicalConstantEstimates
import P.AdditionalResults.D.DynamicalHeightAndTorsionBounds

set_option autoImplicit false

namespace DynamicalHeightBounds
open TwoEmbeddingInterpolation ArithmeticCore.PointBounds2

variable (hQ : QuotientMinorHeightBound fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1)
include hQ

theorem exists_restriction {de : ℕ} (hde : 2 ≤ de) : ∃ c, 0 < c ∧ 2 * c ≤ const de ∧ SmallPointBoundWithConstant de c := by
  obtain ⟨N, hN⟩ : ∃ N, N = 832 * ((2 * de + 2) * (de + 1)) * (4 * transferCost de) + 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, de ^ (Nat.log de N + 1) = e := ⟨_, rfl⟩
  have e₁ : N < e := he ▸ Nat.lt_pow_succ_log_self (by omega) _
  have e₂ : e ≤ de * N := by
    rw [← he, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have e₃ : 3 * e ≤ (16 * de) ^ 5 := (Nat.mul_le_mul_left 3 e₂).trans (by rw [hN]; exact dyadic_scale_le_of_threshold_le hde)
  have e₄ : 4 ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have n₁ : de ≤ e := he ▸ Nat.le_self_pow (Nat.succ_ne_zero _) _
  have n₂ : transferCost de ≤ e := by
    have := Nat.le_mul_of_pos_left (4 * transferCost de) (show 0 < 832 * ((2 * de + 2) * (de + 1)) by positivity)
    omega
  obtain ⟨m, hm⟩ : ∃ m, e ^ 2 + e ^ 2 = m + 3 := ⟨e ^ 2 + e ^ 2 - 3, by omega⟩
  have hT := normalized_bound_of_quotient_minor hQ (m := m) (by omega) rfl
  obtain ⟨b₁, b₂⟩ := enlarged_size_le_seventh_power e₃ hm (by omega)
  beta_reduce at hT
  generalize 10 ^ 15 * ((m * (m + 4) + 1) ^ 3 + 1) ^ 5 = y at hT b₁ b₂
  have c₁ := exponent_bound_le (E := 2 ^ 2 ^ 2 ^ y + 1) n₁ n₂ hm (by omega) (b₁.trans ((Nat.lt_two_pow_self.le.trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)).trans (Nat.le_succ _)))
  have c₂ := tower_bound_ineq (m := m) (le_trans ((Nat.le_self_pow four_ne_zero _).trans
    (Nat.le_mul_of_pos_left _ (by norm_num))) b₁) b₂
  generalize 2 ^ 2 ^ 2 ^ y + 1 = E at hT c₁ c₂
  generalize (2 ^ (E + 2)) ^ (E + 1) ^ m = P at hT c₁
  have hC : (1 : ℝ) ≤ 4 * transferCost de := by linarith [one_le_transferCost de]
  have d0 : (0 : ℝ) < de := by exact_mod_cast (by omega : 0 < de)
  have e0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hSpec := size_bound_of_matching_height_bound hde hC (heightProperty_four hde) he (by rw [hN] at e₁; exact_mod_cast e₁) (matching_bound_of_normalized_bound (by omega) hm hT)
  refine ⟨_, Nat.mul_pos two_pos (pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) _),
    c₁.trans (Nat.pow_le_pow_right two_pos c₂),
    small_point_bound_of_size_bound hde hC (heightProperty_four hde) (by positivity) (by positivity) (by positivity) hSpec ?_⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), one_div, inv_inv, total_layout_size_le]
  push_cast
  exact le_rfl

theorem small_point_count_of_quotient_minor : SmallPointCountBound := fun _ hde =>
  have ⟨_, h₀, h₁, h⟩ := exists_restriction hQ hde
  h.mono hde h₀ ((Nat.le_mul_of_pos_left _ two_pos).trans h₁)

theorem preperiodic_count_of_quotient_minor : PreperiodicPointCountBound := fun de hde => SmallPointBoundWithConstant.preperiodic_card_le hde (small_point_count_of_quotient_minor hQ de hde)

theorem elliptic_torsion_of_quotient_minor : EllipticTorsionCountBound := fun K _ _ _ W _ T hT =>
  have ⟨_, _, h₁, h⟩ := exists_restriction hQ (by norm_num : 2 ≤ 4)
  (h.torsion_card_le2 K W T hT).trans (Nat.mul_le_mul_right _ h₁)

theorem height_lower_of_quotient_minor : NonpreperiodicHeightLowerBound := fun de hde K _ _ f x hx => by
  obtain ⟨c, h₀, h₁, h⟩ := exists_restriction hQ hde
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  exact le_trans (div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (exists_bounded_budget_model de hde K f ∅).1)
    (pow_pos (zero_lt_one.trans_le D1) _) (pow_le_pow_right₀ D1 (Nat.mul_le_mul_right _ h₁))) (h.height_lower_of_not_preperiodic hde h₀ K f x hx)

end DynamicalHeightBounds
