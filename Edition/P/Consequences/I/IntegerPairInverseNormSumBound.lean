/- Reading edition
Bounds the sum of inverse kth powers of integer pair norms by 25 for k ≥ 4 using two
one-dimensional inverse square sums.
-/

module

public import P.Consequences.E.EllipticImageReductionStatements

@[expose] public section

namespace ArithmeticResults.EllipticArithmetic

open Finset Real

private noncomputable def invMaxOneSq (a : ℤ) : ℝ := (max 1 ((a : ℝ) ^ 2))⁻¹

private lemma inv_max_one_sq_nonneg (a : ℤ) : 0 ≤ invMaxOneSq a := by
  unfold invMaxOneSq
  positivity

private lemma weight_eq_inv_sq_of_ne_zero {a : ℤ} (ha : a ≠ 0) : invMaxOneSq a = 1 / (a : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs ha)
  rw [invMaxOneSq, max_eq_right this, one_div]

private lemma has_sum_shifted_inv_sq : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

private lemma has_sum_integer_weight : HasSum invMaxOneSq (1 + π ^ 2 / 6 + π ^ 2 / 6) := by
  refine HasSum.of_nat_of_neg_add_one ((hasSum_nat_add_iff' 1).mp ?_) ?_
  · convert has_sum_shifted_inv_sq using 1
    · ext n
      rw [weight_eq_inv_sq_of_ne_zero (by omega)]
      push_cast
      ring
    · simp [invMaxOneSq]
  · convert has_sum_shifted_inv_sq using 1
    ext n
    rw [weight_eq_inv_sq_of_ne_zero (by omega)]
    push_cast
    ring

private lemma inv_norm_pow_le_weight_product (n : Fin 2 → ℤ) {k : ℕ} (hk : 4 ≤ k) :
    (‖n‖ ^ k)⁻¹ ≤ invMaxOneSq (n 0) * invMaxOneSq (n 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [zero_pow (by omega : k ≠ 0)] using
      mul_nonneg (inv_max_one_sq_nonneg 0) (inv_max_one_sq_nonneg 0)
  have hle (i : Fin 2) : |(n i : ℝ)| ≤ ‖n‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
  have hBase4 : 1 ≤ ‖n‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact (show (1 : ℝ) ≤ |(n i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans (hle i)
  have hsq (i : Fin 2) : max 1 ((n i : ℝ) ^ 2) ≤ ‖n‖ ^ 2 := by
    refine max_le (one_le_pow₀ hBase4) ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have hProdBound : max 1 ((n 0 : ℝ) ^ 2) * max 1 ((n 1 : ℝ) ^ 2) ≤ ‖n‖ ^ k :=
    calc _ ≤ ‖n‖ ^ 2 * ‖n‖ ^ 2 := mul_le_mul (hsq 0) (hsq 1) (by positivity) (by positivity)
      _ = ‖n‖ ^ 4 := by ring
      _ ≤ ‖n‖ ^ k := pow_le_pow_right₀ hBase4 hk
  rw [invMaxOneSq, invMaxOneSq, ← mul_inv]
  exact inv_anti₀ (by positivity) hProdBound

private lemma sum_integer_weight_le_five (s : Finset ℤ) : ∑ a ∈ s, invMaxOneSq a ≤ 5 := by
  refine (sum_le_hasSum s (fun a _ ↦ inv_max_one_sq_nonneg a) has_sum_integer_weight).trans ?_
  nlinarith [pi_lt_d2, pi_pos]

theorem integer_pair_inv_norm_sum_le : IntegerPairInverseNormSumBound := by
  intro k hk
  refine Real.tsum_le_of_sum_le (fun n ↦ by positivity) fun s ↦ ?_
  let pair : (Fin 2 → ℤ) → ℤ × ℤ := fun n ↦ (n 0, n 1)
  have hinj : Set.InjOn pair s := fun a _ b _ h ↦ by
    simp only [pair, Prod.mk.injEq] at h
    funext i
    fin_cases i
    exacts [h.1, h.2]
  have hsub : s.image pair ⊆ s.image (· 0) ×ˢ s.image (· 1) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hn, mem_image_of_mem _ hn⟩
  calc ∑ n ∈ s, (‖n‖ ^ k)⁻¹ ≤ ∑ n ∈ s, invMaxOneSq (n 0) * invMaxOneSq (n 1) :=
        sum_le_sum fun n _ ↦ inv_norm_pow_le_weight_product n hk
    _ = ∑ p ∈ s.image pair, invMaxOneSq p.1 * invMaxOneSq p.2 :=
        (sum_image (f := fun p : ℤ × ℤ ↦ invMaxOneSq p.1 * invMaxOneSq p.2) hinj).symm
    _ ≤ ∑ p ∈ s.image (· 0) ×ˢ s.image (· 1), invMaxOneSq p.1 * invMaxOneSq p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (inv_max_one_sq_nonneg _) (inv_max_one_sq_nonneg _)
    _ = (∑ a ∈ s.image (· 0), invMaxOneSq a) * ∑ b ∈ s.image (· 1), invMaxOneSq b := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 5 * 5 := mul_le_mul (sum_integer_weight_le_five _) (sum_integer_weight_le_five _)
        (sum_nonneg fun a _ ↦ inv_max_one_sq_nonneg a) (by norm_num)
    _ = 25 := by norm_num

end ArithmeticResults.EllipticArithmetic
