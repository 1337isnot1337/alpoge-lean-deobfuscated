/- Reading edition
Estimates the infinite product in the modular discriminant to bound its norm between one
quarter and four times exp(−2π Im τ) when Im τ ≥ 1/2.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma norm_euler_product_sub_one_le {q : ℂ} (hq : ‖q‖ < 1) :
    ‖∏' n : ℕ, (1 - q ^ (n + 1)) - 1‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) - 1 := by
  have hqPos2 : 0 ≤ ‖q‖ := norm_nonneg q
  have hsum : HasSum (fun n : ℕ ↦ ‖q‖ ^ (n + 1)) (‖q‖ / (1 - ‖q‖)) := by
    have := (hasSum_geometric_of_lt_one hqPos2 hq).mul_left ‖q‖
    simpa [pow_succ', div_eq_mul_inv] using this
  have hP := (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  refine le_of_tendsto ((hP.sub_const 1).norm) (Eventually.of_forall fun N ↦ ?_)
  have h1 := Finset.norm_prod_one_add_sub_one_le (Finset.range N) (fun i ↦ -q ^ (i + 1))
  simp only [norm_neg, norm_pow, ← sub_eq_add_neg] at h1
  refine h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
  exact sum_le_hasSum (Finset.range N) (fun i _ ↦ by positivity) hsum

private lemma q_param_norm_le_twentieth (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * π * τ.im) ∧
      Real.exp (-2 * π * τ.im) ≤ 1 / 20 := by
  refine ⟨by simp [Function.Periodic.qParam, Complex.norm_exp], ?_⟩
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have he := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [this]
    nlinarith [Real.exp_pos 1]
  have hle : -2 * π * τ.im ≤ -3 := by nlinarith [Real.pi_gt_three]
  have : Real.exp (-2 * π * τ.im) * Real.exp 3 ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hp := Real.exp_pos (-2 * π * τ.im)
  nlinarith

private lemma discriminant_norm_product_estimate (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ∃ P : ℂ, ‖ModularForm.discriminant τ‖ = Real.exp (-2 * π * τ.im) * ‖P‖ ^ 24 ∧
      ‖P - 1‖ ≤ 1 / 18 := by
  obtain ⟨hBranchBound, hIndexNeZero⟩ := q_param_norm_le_twentieth τ hτ
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hq
  have hqLower : ‖q‖ < 1 := by rw [hBranchBound]; linarith
  refine ⟨∏' n : ℕ, (1 - q ^ (n + 1)), ?_, ?_⟩
  · rw [ModularForm.discriminant_eq_q_prod, norm_mul, hBranchBound, ← norm_pow]
    congr 2
    exact (ModularForm.multipliable_one_sub_pow hqLower).tprod_pow 24
  · refine (norm_euler_product_sub_one_le hqLower).trans ?_
    have hs : ‖q‖ / (1 - ‖q‖) ≤ 1 / 19 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have he : Real.exp (1 / 19) ≤ 19 / 18 := by
      have h := Real.one_sub_le_exp_neg (1 / 19)
      have hp := Real.exp_pos (1 / 19)
      have hm : Real.exp (1 / 19) * Real.exp (-(1 / 19)) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    linarith [Real.exp_le_exp.mpr hs]

theorem discriminant_norm_le_four_mul_exp (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    ‖ModularForm.discriminant τ‖ ≤ 4 * Real.exp (-2 * π * τ.im) := by
  obtain ⟨P, hΔ, hP⟩ := discriminant_norm_product_estimate τ hτ
  have hPrimePowLe : ‖P‖ ≤ 19 / 18 := by
    have := norm_le_norm_sub_add P 1
    rw [norm_one] at this
    linarith
  have hTwentyFour : ‖P‖ ^ 24 ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg P) hPrimePowLe 24).trans (by norm_num)
  rw [hΔ, mul_comm 4]
  exact mul_le_mul_of_nonneg_left hTwentyFour (Real.exp_pos _).le

theorem exp_div_four_le_discriminant_norm (τ : ℍ) (hτ : 1 / 2 ≤ τ.im) :
    Real.exp (-2 * π * τ.im) / 4 ≤ ‖ModularForm.discriminant τ‖ := by
  obtain ⟨P, hΔ, hP⟩ := discriminant_norm_product_estimate τ hτ
  have hPrimePowLe : 17 / 18 ≤ ‖P‖ := by
    have := norm_sub_norm_le (1 : ℂ) P
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hTwentyFour : (1 : ℝ) / 4 ≤ ‖P‖ ^ 24 :=
    (by norm_num : (1 : ℝ) / 4 ≤ (17 / 18) ^ 24).trans
      (pow_le_pow_left₀ (by norm_num) hPrimePowLe 24)
  rw [hΔ, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hTwentyFour (Real.exp_pos _).le

end ArithmeticResults
