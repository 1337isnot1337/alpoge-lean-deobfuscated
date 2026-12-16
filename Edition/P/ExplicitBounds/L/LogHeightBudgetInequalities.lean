/- Reading edition
Derives real inequalities for absorbing reciprocal margins and evaluation errors into
height budgets and bounds the logarithmic height of bounded natural numbers.
-/

import P.Arithmetic.A.ArithmeticConstraintAndVanishingData

namespace ArithBounds.PrimeDefectBounds
open ArithmeticCore

theorem le_sub_inv_mul_of_margin {a τ t e R J : ℝ} (hZeroLeJ : 0 ≤ J) (ha : a ≤ τ * J)
    (ht : τ + e ≤ t) (he : 1 / R ≤ e) :
    a ≤ (t - 1 / R) * J :=
  ha.trans (mul_le_mul_of_nonneg_right (by linarith) hZeroLeJ)

theorem le_sub_inv_mul_of_quarter {a t R J : ℝ} (ht : t = 1) (hZeroLeJ : 0 ≤ J) (ha : a ≤ J / 4)
    (hR : 24 ≤ R) :
    a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 3 / 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hZeroLeJ]

theorem twice_le_sub_inv_mul_of_quarter {a t R J : ℝ} (ht : t = 1) (hZeroLeJ : 0 ≤ J)
    (ha : a ≤ J / 4) (hR : 24 ≤ R) :
    2 * a ≤ (t - 1 / R) * J := by
  subst ht
  have h1 : 1 / R ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hZeroLeJ]

theorem mul_logHeight_zero_le {Q J : ℝ} (hZeroLeJ : 0 ≤ J) : Q * ArithmeticCore.integerLogHeight 0 ≤ J := by
  rwa [show ArithmeticCore.integerLogHeight 0 = 0 by simp [ArithmeticCore.integerLogHeight], mul_zero]

theorem scaled_le_of_error_budget {a L Q R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ L) (hL : L + 2 ≤ e * R)
    (he : e ≤ 1 / 12) (hR : 0 < R) (hProdLeJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have h1 : L ≤ R := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (ha.trans h1) hQ]

theorem scaled_le_of_div_add_error {a L Q Q' R J e : ℝ} (hQ : 0 ≤ Q) (ha : a ≤ J / Q' + L)
    (hQ' : (Q + 1) * R ≤ Q') (hR : 24 ≤ R) (hL : L + 2 ≤ e * R) (he : e ≤ 1 / 12)
    (hProdLeJ : (Q + 1) * R ≤ J) : Q * a ≤ J := by
  have hRPos : 0 < R := by linarith
  have hJNonneg : 0 ≤ J := by nlinarith
  have hQPrimePos : 0 < Q' := by nlinarith
  have h1 : Q * (J / Q') ≤ J / R := by
    rw [mul_div_assoc', div_le_div_iff₀ hQPrimePos hRPos]
    nlinarith [mul_le_mul_of_nonneg_left hQ' hJNonneg]
  have h2 : J / R ≤ J / 24 := div_le_div_of_nonneg_left hJNonneg (by norm_num) hR
  have h3 : L ≤ R / 12 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hQ, mul_le_mul_of_nonneg_left ha hQ]

theorem nat_logHeight_le_grid_bound (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    ArithmeticCore.integerLogHeight (a : ℤ) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have hCastALeB : (a : ℝ) ≤ B := by exact_mod_cast h
  have h1 : (1 : ℝ) ≤ ((B : ℝ) + 2) * (k + 1) := by
    nlinarith [(B.cast_nonneg : (0 : ℝ) ≤ B), (k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hmax : max 1 |((a : ℤ) : ℝ)| ≤ ((B : ℝ) + 2) * (k + 1) := by
    refine max_le h1 ?_
    rw [Int.cast_natCast, abs_of_nonneg a.cast_nonneg]
    nlinarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h2 : ArithmeticCore.integerLogHeight (a : ℤ) ≤ Real.log (((B : ℝ) + 2) * (k + 1)) :=
    Real.log_le_log (one_pos.trans_le (le_max_left _ _)) hmax
  nlinarith [Real.log_nonneg h1, (k.cast_nonneg : (0 : ℝ) ≤ k)]

end ArithBounds.PrimeDefectBounds
