/- Reading edition
Constructs a coefficientwise majorant with nonnegative coefficients for bounded polynomial
translates and evaluates its powers at one to bound logarithmic coefficients of their
product.
-/

module
public import P.Arithmetic.S.SeparatedTranslateProductConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.PolynomialValues2
open Polynomial

private def coeffMajorizedBy (g G : ℤ[X]) : Prop := ∀ i, |g.coeff i| ≤ G.coeff i

private def hasNonnegCoeffs (G : ℤ[X]) : Prop := ∀ i, 0 ≤ G.coeff i

private lemma nonneg_coeffs_mul {G H : ℤ[X]} (hG : hasNonnegCoeffs G) (hH : hasNonnegCoeffs H) : hasNonnegCoeffs (G * H) := by
  intro k
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hG _) (hH _)

private lemma coeff_majorized_mul {g h G H : ℤ[X]} (hg : coeffMajorizedBy g G) (hh : coeffMajorizedBy h H) :
    coeffMajorizedBy (g * h) (G * H) := by
  intro k
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (hg _) (hh _) (abs_nonneg _) ((abs_nonneg _).trans (hg _))

private lemma coeff_majorized_add {g h G H : ℤ[X]} (hg : coeffMajorizedBy g G) (hh : coeffMajorizedBy h H) :
    coeffMajorizedBy (g + h) (G + H) := by
  intro k
  rw [coeff_add, coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hg k) (hh k))

private lemma coeff_majorized_const_mul {g G : ℤ[X]} (c : ℤ) (hg : coeffMajorizedBy g G) : coeffMajorizedBy (C c * g) (C |c| * G) := by
  intro k
  rw [coeff_C_mul, coeff_C_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k) (abs_nonneg c)

private lemma coeff_majorized_pow_and_nonneg {g G : ℤ[X]} (hg : coeffMajorizedBy g G) (hG : hasNonnegCoeffs G) (n : ℕ) :
    coeffMajorizedBy (g ^ n) (G ^ n) ∧ hasNonnegCoeffs (G ^ n) := by
  induction n with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩ <;>
    · simp only [pow_zero, coeff_one]
      split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ⟨coeff_majorized_mul ih.1 hg, nonneg_coeffs_mul ih.2 hG⟩

private lemma linear_shift_majorized_and_nonneg {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    coeffMajorizedBy (X + C s) (X + C (W : ℤ)) ∧ hasNonnegCoeffs (X + C (W : ℤ)) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all
  · simp only [coeff_add, coeff_X, coeff_C]
    split_ifs <;> simp_all

private def translateMajorant (f : ℤ[X]) (W : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), C |f.coeff i| * (X + C (W : ℤ)) ^ i

private lemma translate_majorized_and_nonneg {f : ℤ[X]} {s : ℤ} {W : ℕ} (hs : |s| ≤ W) :
    coeffMajorizedBy (f.comp (X + C s)) (translateMajorant f W) ∧ hasNonnegCoeffs (translateMajorant f W) := by
  obtain ⟨hm, hn⟩ := linear_shift_majorized_and_nonneg hs
  have hf : f.comp (X + C s) = ∑ i ∈ Finset.range (f.natDegree + 1), C (f.coeff i) * (X + C s) ^ i := by
    conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
    simp [sum_comp]
  rw [hf, translateMajorant]
  induction Finset.range (f.natDegree + 1) using Finset.induction_on with
  | empty => exact ⟨fun k => by simp, fun k => by simp⟩
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    obtain ⟨hp, hq⟩ := coeff_majorized_pow_and_nonneg hm hn a
    refine ⟨coeff_majorized_add (coeff_majorized_const_mul _ hp) ih.1, fun k => ?_⟩
    rw [coeff_add, coeff_C_mul]
    exact add_nonneg (mul_nonneg (abs_nonneg _) (hq k)) (ih.2 k)

private lemma translate_product_majorized {f : ℤ[X]} {S : Finset ℤ} {W : ℕ} (hS : ∀ s ∈ S, |s| ≤ W) :
    coeffMajorizedBy (shiftedProduct f S) (translateMajorant f W ^ S.card) := by
  unfold shiftedProduct
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have h1 := translate_majorized_and_nonneg (f := f) (hS a (Finset.mem_insert_self a t))
    exact coeff_majorized_mul h1.1 (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))

private lemma coeff_le_eval_one_of_nonneg {G : ℤ[X]} (hG : hasNonnegCoeffs G) (k : ℕ) : G.coeff k ≤ G.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases hk : k ≤ G.natDegree
  · exact Finset.single_le_sum (fun i _ => hG i) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hk)]
    exact Finset.sum_nonneg fun i _ => hG i

private lemma translate_majorant_eval_one_le (f : ℤ[X]) (W : ℕ) :
    (translateMajorant f W).eval 1 ≤
      (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree := by
  rw [translateMajorant, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
    (abs_nonneg _)

private lemma abs_translate_product_coeff_le (f : ℤ[X]) {J : ℕ} {S : Finset ℤ} {W : ℕ} (hIndexJ : S.card ≤ J)
    (hS : ∀ s ∈ S, |s| ≤ W) (k : ℕ) :
    |(shiftedProduct f S).coeff k| ≤
      (max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|) * (1 + (W : ℤ)) ^ f.natDegree) ^ J := by
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  have hW : (1 : ℤ) ≤ (1 + (W : ℤ)) ^ f.natDegree := one_le_pow₀ (by omega)
  have hB : 1 ≤ H * (1 + (W : ℤ)) ^ f.natDegree := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hW
  have hn := (translate_majorized_and_nonneg (f := f) (s := 0) (W := W) (by simp)).2
  have h0 : 0 ≤ (translateMajorant f W).eval 1 :=
    (hn 0).trans (coeff_le_eval_one_of_nonneg hn 0)
  refine (translate_product_majorized hS k).trans ((coeff_le_eval_one_of_nonneg (coeff_majorized_pow_and_nonneg
    (translate_majorized_and_nonneg (f := f) (s := 0) (W := W) (by simp)).1 hn S.card).2 k).trans ?_)
  rw [eval_pow]
  calc (translateMajorant f W).eval 1 ^ S.card ≤ (H * (1 + (W : ℤ)) ^ f.natDegree) ^ S.card :=
        pow_le_pow_left₀ h0 ((translate_majorant_eval_one_le f W).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _
    _ ≤ _ := pow_le_pow_right₀ hB hIndexJ

theorem translate_product_coeff_height_bound : TranslateProductCoeffHeightBound := by
  intro f J
  set H := max 1 (∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i|)
  refine ⟨J * Real.log H, fun S W hIndexJ hS k => ?_⟩
  have hk := abs_translate_product_coeff_le f hIndexJ hS k
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast le_max_left _ _
  have hW : (1 : ℝ) ≤ 1 + W := by simp
  have hB : (1 : ℝ) ≤ ((H : ℝ) * (1 + W) ^ f.natDegree) ^ J :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hW))
  have hle : max 1 |((shiftedProduct f S).coeff k : ℝ)| ≤ ((H : ℝ) * (1 + W) ^ f.natDegree) ^ J := by
    refine max_le hB ?_
    rw [← Int.cast_abs]
    exact_mod_cast hk
  calc Real.log (max 1 |((shiftedProduct f S).coeff k : ℝ)|)
      ≤ Real.log (((H : ℝ) * (1 + W) ^ f.natDegree) ^ J) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hle
    _ = J * Real.log H + J * f.natDegree * Real.log (1 + W) := by
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring

end ArithmeticCore.PolynomialValues2
