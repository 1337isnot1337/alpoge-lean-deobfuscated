/- Reading edition
Proves elementary inequalities for valuations of products with uniformizer powers, strict
growth of inverse uniformizer powers, and a ceiling division vanishing lemma.
-/

import Mathlib
set_option autoImplicit false

namespace UniformBounds2.UniformizerShiftReplacement
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {π : K}
theorem valuation_mul_uniformizer_pow_le_iff (n : π ≠ 0) (g : K) (q : ℕ) (c : Γ) : v (g * π ^ q) ≤ 1 * c ↔ v g ≤ v (π⁻¹ ^ q) * c := by
  rw [map_mul, one_mul, inv_pow, map_inv₀, mul_comm _ c, le_mul_inv_iff₀ (zero_lt_iff.2 ((map_ne_zero v).2 (pow_ne_zero q n)))]
theorem valuation_pow_lt_pow_succ (n : π ≠ 0) (l : v π < 1) {q : ℕ} (q0 : q ≠ 0) (a : ℕ) : v (π⁻¹ ^ q) ^ a < v (π⁻¹ ^ q) ^ (a + 1) := by
  refine pow_lt_pow_right₀ ?_ a.lt_succ_self
  rw [map_pow, map_inv₀]
  exact one_lt_pow₀ ((one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero v).2 n))).2 l) q0
theorem sub_ceilDiv_eq_zero {a μ : ℕ} (a0 : 0 < a) (h : a + 1 - (a + 1) ⌈/⌉ μ = 0) (n : ℕ) : n - n ⌈/⌉ μ = 0 := by
  rcases μ with _ | _ | μ
  · simp at h
  · simp
  · have : (a + 1) ⌈/⌉ (μ + 1 + 1) ≤ a := (ceilDiv_le_iff_le_mul (by omega)).2 (by nlinarith)
    omega
end UniformBounds2.UniformizerShiftReplacement
