/- Reading edition
Provides a numeric cost bound for test weights and defines the dyadic ceiling exponent of
a real number, showing it dominates the input while staying within a factor four.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

noncomputable section

namespace ZetaTheory.Filter.DyadicScales

theorem weight_test_cost_bound {Θ T : ℝ} {c M : ℕ} (hΘ : 2 ≤ Θ) (hc : 1000 * (2 * M + 3) ≤ c) (hT : Θ ^ c ≤ T) :
    2 * (M : ℝ) * Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hTwoMLeThetaPow : 2 * (M : ℝ) ≤ Θ ^ (2 * M) := by
    have h : 2 * M ≤ 2 ^ (2 * M) := (Nat.lt_two_pow_self).le
    calc 2 * (M : ℝ) = ((2 * M : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 ^ (2 * M) : ℕ) : ℝ) := by exact_mod_cast h
      _ = (2 : ℝ) ^ (2 * M) := by push_cast; ring
      _ ≤ Θ ^ (2 * M) := pow_le_pow_left₀ (by norm_num) hΘ _
  have hN : Θ ^ (2 * M + 3) ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : Θ ^ (1000 * (2 * M + 3)) ≤ T := (pow_le_pow_right₀ hOneLeTheta hc).trans hT
    have h0 : (0 : ℝ) ≤ Θ ^ (1000 * (2 * M + 3)) := by positivity
    calc Θ ^ (2 * M + 3) = (Θ ^ (1000 * (2 * M + 3))) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1; push_cast; ring
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow h0 h1 (by norm_num)
  calc 2 * (M : ℝ) * Θ ^ 3 ≤ Θ ^ (2 * M) * Θ ^ 3 := mul_le_mul_of_nonneg_right hTwoMLeThetaPow (by positivity)
    _ = Θ ^ (2 * M + 3) := by rw [pow_add]
    _ ≤ _ := hN

def dual_core_variant (X : ℝ) : ℕ := Nat.log 2 ⌈X⌉₊ + 1

theorem le_two_pow_ceilLog2 (X : ℝ) : X ≤ 2 ^ dual_core_variant X := by
  calc X ≤ ⌈X⌉₊ := Nat.le_ceil X
    _ ≤ ((2 ^ dual_core_variant X : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) _).le
    _ = _ := by push_cast; rfl

theorem two_pow_ceilLog2_le {X : ℝ} (hX : 1 ≤ X) : (2 : ℝ) ^ dual_core_variant X ≤ 4 * X := by
  have hc : ⌈X⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (by linarith)).ne'
  have h1 : 2 ^ Nat.log 2 ⌈X⌉₊ ≤ ⌈X⌉₊ := Nat.pow_log_le_self 2 hc
  have h2 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
  have hPowLogLeCeil : ((2 ^ Nat.log 2 ⌈X⌉₊ : ℕ) : ℝ) ≤ ⌈X⌉₊ := by exact_mod_cast h1
  calc (2 : ℝ) ^ dual_core_variant X = 2 * ((2 ^ Nat.log 2 ⌈X⌉₊ : ℕ) : ℝ) := by
        rw [dual_core_variant, pow_succ]; push_cast; ring
    _ ≤ 2 * (⌈X⌉₊ : ℝ) := by linarith
    _ ≤ 4 * X := by linarith

theorem one_le_ceilLog2 (X : ℝ) : 1 ≤ dual_core_variant X := Nat.le_add_left 1 _

end ZetaTheory.Filter.DyadicScales
