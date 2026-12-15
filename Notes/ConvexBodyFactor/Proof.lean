import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-! # How the real and complex places contribute to a volume estimate -/

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module

namespace ConvexBodyFactor

-- Project 01 · P.M27503 · lines 9–36 · adapted
/-- Each real place costs a factor 4 and each complex place costs at most 4³.
The remaining factor 4 fits because there is at least one place. -/
theorem factor_le (F : Type*) [Field F] [NumberField F] :
    4 * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ nrComplexPlaces F ≤ 16 ^ finrank ℚ F := by
  let r := nrRealPlaces F
  let s := nrComplexPlaces F
  have hd : r + 2 * s = finrank ℚ F := card_add_two_mul_card_eq_rank F
  have hpos : 0 < finrank ℚ F := finrank_pos
  have hc : (convexBodyLTFactor F : ℝ) = 2 ^ r * Real.pi ^ s := by
    simp [convexBodyLTFactor, r, s]
  have hπ : Real.pi ^ 2 * 4 ≤ 4 ^ 3 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  calc
    _ = 4 * (4 : ℝ) ^ r * (Real.pi ^ 2 * 4) ^ s := by
      rw [hc, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2,
        mul_comm s 2, pow_mul, pow_mul]
      ring
    _ ≤ 4 * 4 ^ r * ((4 : ℝ) ^ 3) ^ s := by gcongr
    _ = (4 : ℝ) ^ (1 + r + 3 * s) := by rw [pow_add, pow_add, pow_one, pow_mul]
    _ ≤ (4 : ℝ) ^ (2 * finrank ℚ F) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [pow_mul]; norm_num

/-- The rational field forces the base 16 even in degree one. -/
theorem rational :
    4 * (convexBodyLTFactor ℚ : ℝ) ^ 2 * 4 ^ nrComplexPlaces ℚ = 16 := by
  have hd := card_add_two_mul_card_eq_rank ℚ
  rw [Module.finrank_self] at hd
  have hr : nrRealPlaces ℚ = 1 := by omega
  have hs : nrComplexPlaces ℚ = 0 := by omega
  norm_num [convexBodyLTFactor, hr, hs]

-- Project 01 · P.M96470 · lines 117–122 and 146–155 · adapted
/-- Given the covolume identity and the counting estimate, keep the fraction
of the fundamental domain that the numerical argument allows. -/
theorem volume_bound (F : Type*) [Field F] [NumberField F] {m V : ℝ} (hV : 0 < V)
    (disc : V ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)|)
    (count : m * V * 36 ^ finrank ℚ F ≤ 2 * (convexBodyLTFactor F : ℝ) ^ 2 * |(discr F : ℝ)|) :
    2 * m ≤ (4 / 9 : ℝ) ^ finrank ℚ F * V := by
  rw [← disc] at count
  apply le_of_mul_le_mul_right _ (show 0 < V * 36 ^ finrank ℚ F by positivity)
  calc
    _ = 2 * (m * V * 36 ^ finrank ℚ F) := by ring
    _ ≤ 2 * (2 * (convexBodyLTFactor F : ℝ) ^ 2 * (V ^ 2 * 4 ^ nrComplexPlaces F)) := by gcongr
    _ = 4 * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ nrComplexPlaces F * V ^ 2 := by ring
    _ ≤ 16 ^ finrank ℚ F * V ^ 2 := mul_le_mul_of_nonneg_right (factor_le F) (sq_nonneg V)
    _ = _ := by
      rw [show (16 : ℝ) = 4 / 9 * 36 by norm_num, mul_pow]
      ring

end ConvexBodyFactor
