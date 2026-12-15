/- Reading edition
Uses orthogonality of additive characters to express a residue class of Fourier
coefficients as a weighted average of rational translates of a cusp form.
-/

module
public import P.Consequences.H.HeckeShearRecurrenceHypotheses

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma slash_upper_right_eq_translate (F : ℍ → ℂ) (x : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] upperRightHom x) τ = F (x +ᵥ τ) := by
  have hSmulCompat : upperRightHom x • τ = x +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  simp_rw [ModularForm.slash_def, hSmulCompat]
  simp [σ, denom, val_det_apply]

private lemma one_mem_gamma_zero_strict_periods (M : ℕ) :
    (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T]), ?_⟩
  rw [Units.ext_iff, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, ModularGroup.coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma has_sum_q_expansion_of_coefficients {M : ℕ} [NeZero M] (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : hasIntegralQCoefficients f a) (τ : ℍ) :
    HasSum (fun n ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
  have hs := ModularForm.hasSum_qExpansion (f := f) one_pos (one_mem_gamma_zero_strict_periods M) τ
  convert hs using 2 with n
  rw [ha n]

private lemma q_param_pow_rat_vadd_eq_mul_std_add_char {h : ℕ} [NeZero h] (j : ZMod h) (n : ℕ) (τ : ℍ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar (j * (n : ZMod h)) := by
  rw [coe_vadd, show j * (n : ZMod h) = n • j by rw [nsmul_eq_mul, mul_comm],
    AddChar.map_nsmul_eq_pow, ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← mul_pow]
  congr 1
  simp only [Function.Periodic.qParam]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma add_char_average_eq_indicator {h : ℕ} [NeZero h] (x y : ZMod h) (c : ℂ) :
    (h : ℂ)⁻¹ * ∑ j : ZMod h, ZMod.stdAddChar (-(j * x)) * (c * ZMod.stdAddChar (j * y)) =
      if y = x then c else 0 := by
  have hj : ∀ j : ZMod h, ZMod.stdAddChar (-(j * x)) * (c * ZMod.stdAddChar (j * y)) =
      c * ZMod.stdAddChar (j * (y - x)) := by
    intro j
    rw [mul_left_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hj, ← Finset.mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h),
    sub_eq_zero, ZMod.card]
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  split_ifs
  · field_simp
  · simp

theorem residue_class_series_eq_slash_average : ResidueClassCharacterExpansion := by
  intro M h _ f a x hM ha
  have : NeZero M := ⟨by omega⟩
  funext τ
  have hPointwise : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(j * x)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar (j * (n : ZMod h))))
      (ZMod.stdAddChar (-(j * x)) *
        ((f : ℍ → ℂ) ∣[(2 : ℤ)] upperRightHom ((j.val : ℝ) / h)) τ) := by
    intro j
    refine HasSum.mul_left _ ?_
    rw [slash_upper_right_eq_translate]
    have hs := has_sum_q_expansion_of_coefficients f ha (((j.val : ℝ) / h) +ᵥ τ)
    simp_rw [q_param_pow_rat_vadd_eq_mul_std_add_char, ← mul_assoc] at hs
    exact hs
  have hsum := (hasSum_sum (s := Finset.univ) fun j _ ↦ hPointwise j).mul_left (h : ℂ)⁻¹
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [residueClassSeries]
  refine HasSum.tsum_eq ?_
  convert hsum using 1
  funext n
  rw [add_char_average_eq_indicator]

end ArithmeticResults
