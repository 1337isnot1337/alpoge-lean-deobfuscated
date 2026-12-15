/- Reading edition
Proves two elementary real inequalities bounding a fractional-power product by the scale
parameter and bounding a scaled quotient by the inverse twentieth power of the scale.
-/

module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2

namespace ScaleInequalities

theorem mul_two_rpow_quarter_le {S x : ℝ} (hS : 100 ≤ S) (hx : 1 ≤ x) (hXPowLeS : x ^ 10 ≤ S) :
    x * (2 * S ^ (1 / 4 : ℝ)) ≤ S := by
  have hS0 : 0 ≤ S := by linarith
  set t := S ^ (1 / 4 : ℝ) with ht
  have htNonneg : 0 ≤ t := Real.rpow_nonneg hS0 _
  have h4 : t ^ 4 = S := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hS0]
    norm_num
  have hXPowFourLeTPowFour : x ^ 4 ≤ t ^ 4 := by
    rw [h4]
    exact le_trans (pow_le_pow_right₀ hx (by norm_num)) hXPowLeS
  have hxt : x ≤ t := (pow_le_pow_iff_left₀ (by linarith) htNonneg (by norm_num)).1 hXPowFourLeTPowFour
  have hTenLeTSq : 10 ≤ t ^ 2 := by nlinarith [sq_nonneg (t ^ 2)]
  nlinarith [mul_le_mul_of_nonneg_left hxt htNonneg]

theorem mul_div_le_inv_pow {S P b d x : ℝ} (hS : 1 ≤ S) (hP : 0 < P) (hb : 8 * P * S ^ 21 ≤ b) (hdNonneg : 0 ≤ d)
    (hd : d ≤ S) (hx0 : 0 ≤ x) (hx : x ≤ 8 * P) : d * x / b ≤ S⁻¹ ^ 20 := by
  have hS0 : 0 < S := by linarith
  have hbPos : 0 < b := lt_of_lt_of_le (by positivity) hb
  rw [div_le_iff₀ hbPos, inv_pow]
  have h1 : (S ^ 20)⁻¹ * (8 * P * S ^ 21) = 8 * P * S := by
    field_simp
  have h2 : (S ^ 20)⁻¹ * (8 * P * S ^ 21) ≤ (S ^ 20)⁻¹ * b :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have h3 : d * x ≤ S * (8 * P) := mul_le_mul hd hx hx0 (by linarith)
  nlinarith

end ScaleInequalities

end ZeroEstimates.Field.Quantitative2
