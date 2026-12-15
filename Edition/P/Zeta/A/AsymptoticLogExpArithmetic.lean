/- Reading edition
Collects exponential and logarithm inequalities, including exp-log comparisons, explicit
bounds for a composite constant c, logarithmic bounds on a dimension n between x^ϑ and
x^{0.95}, and ceiling brackets for log 2 multiples.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.Base.AsymptoticArith

theorem le_exp_of_log_le2 {P E : ℝ} (hP : 0 < P) (h : Real.log P ≤ E) : P ≤ Real.exp E := by
  rw [← Real.exp_log hP]
  exact Real.exp_le_exp.2 h

theorem two_pow_eq_exp (k : ℕ) : (2 : ℝ) ^ k = Real.exp (k * Real.log 2) := by
  rw [← Real.log_pow, Real.exp_log (by positivity)]

theorem pow_le_exp_of_mul_log_le {y E : ℝ} (hy : 0 ≤ y) {k : ℕ} (hE : 0 ≤ E) (h : k * Real.log y ≤ E) :
    y ^ k ≤ Real.exp E := by
  rcases hy.eq_or_lt with h0 | h0
  · subst h0
    rcases k with _ | k
    · rw [pow_zero]
      exact Real.one_le_exp hE
    · rw [zero_pow (Nat.succ_ne_zero _)]
      exact (Real.exp_pos _).le
  · exact le_exp_of_log_le2 (pow_pos h0 _) (by rw [Real.log_pow]; exact h)

theorem constant_c_bounds {a₁ A epsilon3 : ℝ} {K c₀ c : ℕ} (hEpsPos4 : 0 < epsilon3) (hA : 0 ≤ A) (ha : 3 ≤ a₁)
    (hc : c = (⌈a₁⌉₊ * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈epsilon3⌉₊ + 2000) :
    (2000 : ℝ) ≤ c ∧ a₁ * c₀ ≤ c ∧ (c₀ : ℝ) + epsilon3 + 1 ≤ c ∧ A + 8 ≤ c ∧ a₁ + 1 ≤ c ∧ c₀ ≤ c := by
  have hcR : (c : ℝ) = ((⌈a₁⌉₊ : ℝ) * (2 * K + 1) + 1) * c₀ + ⌈a₁⌉₊ + ⌈A + 8⌉₊ + ⌈epsilon3⌉₊ + 2000 := by
    rw [hc]; push_cast; ring
  have hAOneLeCeil : a₁ ≤ (⌈a₁⌉₊ : ℝ) := Nat.le_ceil _
  have hAAddEightLeCeil : A + 8 ≤ (⌈A + 8⌉₊ : ℝ) := Nat.le_ceil _
  have hEpsLeCeil : epsilon3 ≤ (⌈epsilon3⌉₊ : ℝ) := Nat.le_ceil _
  have hCZeroCastNonneg : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have hCeilMulTwoKAddOneCNonneg : 0 ≤ (⌈a₁⌉₊ : ℝ) * (2 * K + 1) * c₀ := by positivity
  have hCeilMulKCNonneg : 0 ≤ (⌈a₁⌉₊ : ℝ) * K * c₀ := by positivity
  have h1 := mul_le_mul_of_nonneg_right hAOneLeCeil hCZeroCastNonneg
  have hc0 : (c₀ : ℝ) ≤ c := by rw [hcR]; linarith
  refine ⟨by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith, by rw [hcR]; linarith,
    by rw [hcR]; linarith, by exact_mod_cast hc0⟩

theorem log_ge_one_and_le {M x : ℝ} (hx : 100 ≤ x) (hM : 10 ≤ M) (h5 : M * Real.log x + 3 ≤ x) :
    1 ≤ Real.log x ∧ M ≤ x := by
  have hOneLeLogX : 1 ≤ Real.log x := by
    have hLogSixteenEqFourLogTwo : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ x by linarith)
    have := Real.log_two_gt_d9
    linarith
  exact ⟨hOneLeLogX, by have := le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ M) hOneLeLogX; linarith⟩

theorem dimension_log_bounds {ϑ M x : ℝ} {n : ℕ} (hThetaPos11 : 0 < ϑ) (hx : 1 ≤ x) (hn1 : x ^ ϑ ≤ n) (hn2 : (n : ℝ) ≤ x ^ (0.95 : ℝ))
    (hMLePow2 : M ≤ x ^ ϑ) (hMLeLog2 : M ≤ ϑ * Real.log x) :
    (0 : ℝ) < n ∧ M ≤ n ∧ (n : ℝ) ≤ x ∧ ϑ * Real.log x ≤ Real.log n ∧ M ≤ Real.log n ∧
      Real.log n ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hNPos13 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) hn1
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hLogN : ϑ * Real.log x ≤ Real.log n := by
    rw [← Real.log_rpow hx0]; exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hn1
  exact ⟨hNPos13, hMLePow2.trans hn1, hnx, hLogN, hMLeLog2.trans hLogN, Real.log_le_log hNPos13 hnx⟩

theorem eps_power_props {epsilon3 : ℝ} {n : ℕ} (hEpsPos4 : 0 < epsilon3) (hNPos13 : (0 : ℝ) < n) (hL : Real.log 10 / epsilon3 ≤ Real.log n) :
    ((n : ℝ) ^ (-epsilon3))⁻¹ = (n : ℝ) ^ epsilon3 ∧ 0 < (n : ℝ) ^ (-epsilon3) ∧
      Real.log ((n : ℝ) ^ (-epsilon3))⁻¹ = epsilon3 * Real.log n ∧ 10 ≤ ((n : ℝ) ^ (-epsilon3))⁻¹ ∧ (n : ℝ) ^ (-epsilon3) ≤ 1 / 10 := by
  have hInvNegRpowEq : ((n : ℝ) ^ (-epsilon3))⁻¹ = (n : ℝ) ^ epsilon3 := by rw [Real.rpow_neg hNPos13.le, inv_inv]
  have hε0 : 0 < (n : ℝ) ^ (-epsilon3) := Real.rpow_pos_of_pos hNPos13 _
  have hLogInv2 : Real.log ((n : ℝ) ^ (-epsilon3))⁻¹ = epsilon3 * Real.log n := by rw [hInvNegRpowEq, Real.log_rpow hNPos13]
  have hTenLe4 : 10 ≤ ((n : ℝ) ^ (-epsilon3))⁻¹ := by
    have h1 : Real.log 10 ≤ Real.log ((n : ℝ) ^ (-epsilon3))⁻¹ := by
      rw [hLogInv2]; rw [div_le_iff₀ hEpsPos4] at hL; linarith
    have h3 := Real.exp_le_exp.2 h1
    rwa [Real.exp_log (by norm_num), Real.exp_log (inv_pos.2 hε0)] at h3
  refine ⟨hInvNegRpowEq, hε0, hLogInv2, hTenLe4, ?_⟩
  have := mul_inv_cancel₀ hε0.ne'
  nlinarith

theorem ceil_inv_neg_rpow_sq_bounds {ε epsilon3 x : ℝ} {n : ℕ} (hNPos13 : (0 : ℝ) < n) (hε0 : 0 < ε) (hTenLe4 : 10 ≤ ε⁻¹)
    (hLogInv2 : Real.log ε⁻¹ = epsilon3 * Real.log n) (hLogN : 1 ≤ Real.log n) (hx : 16 ≤ x) (hInvLe13 : ε⁻¹ ≤ x ^ epsilon3) :
    (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ ∧ Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ (2 * epsilon3 + 2) * Real.log n ∧
      (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ x ^ (2 * epsilon3 + 1) := by
  have hx0 : 0 < x := by linarith
  have hInvEpsPos : 0 < ε⁻¹ := inv_pos.2 hε0
  have hCeilInvEpsSqLeAddOne : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ ε⁻¹ ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have hInvEpsSqLeCeil : ε⁻¹ ^ 2 ≤ ⌈ε⁻¹ ^ 2⌉₊ := Nat.le_ceil _
  have hOneLeCeilInvEpsSq : (1 : ℝ) ≤ ⌈ε⁻¹ ^ 2⌉₊ := by nlinarith
  have hCeilInvEpsSqLeTwice : (⌈ε⁻¹ ^ 2⌉₊ : ℝ) ≤ 2 * ε⁻¹ ^ 2 := by nlinarith
  have hL2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  refine ⟨hOneLeCeilInvEpsSq, ?_, ?_⟩
  · have h1 : Real.log (⌈ε⁻¹ ^ 2⌉₊ * n) ≤ Real.log (2 * ε⁻¹ ^ 2 * n) :=
      Real.log_le_log (mul_pos (by linarith) hNPos13) (mul_le_mul_of_nonneg_right hCeilInvEpsSqLeTwice hNPos13.le)
    rw [Real.log_mul (mul_pos two_pos (pow_pos hInvEpsPos 2)).ne' hNPos13.ne', Real.log_mul (by norm_num) (pow_pos hInvEpsPos 2).ne',
      Real.log_pow, hLogInv2] at h1
    push_cast at h1
    linarith
  · have e : x ^ (2 * epsilon3) = (x ^ epsilon3) ^ 2 := by rw [mul_comm, Real.rpow_mul hx0.le, Real.rpow_two]
    have h1 : ε⁻¹ ^ 2 ≤ x ^ (2 * epsilon3) := by rw [e];   exact pow_le_pow_left₀ hInvEpsPos.le hInvLe13 2
    rw [Real.rpow_add_one hx0.ne']
    have h3 : 0 ≤ x ^ (2 * epsilon3) := (Real.rpow_pos_of_pos hx0 _).le
    nlinarith

theorem ceil_log_two_bracket {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ℓ ≤ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ∧ (⌈ℓ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ ℓ + Real.log 2 := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have := Nat.le_ceil (ℓ / Real.log 2)
    rwa [div_le_iff₀ hL2] at this
  · have := Nat.ceil_lt_add_one (div_nonneg hℓ hL2.le)
    have h' := (mul_lt_mul_of_pos_right this hL2).le
    rwa [add_mul, div_mul_cancel₀ _ hL2.ne', one_mul] at h'

end ZetaTheory.Base.AsymptoticArith
