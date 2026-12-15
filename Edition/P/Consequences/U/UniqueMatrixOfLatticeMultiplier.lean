/- Reading edition
Uses uniqueness of integer period coordinates to represent each nonzero lattice multiplier
by a unique compatible integer matrix.
-/

module
public import P.Consequences.A.AffineMatrixLatticeMultipliers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}

private lemma int_period_coords_unique {τ : ℍ} {a b a' b' : ℤ}
    (h : (a : ℂ) + b * τ = a' + b' * τ) : a = a' ∧ b = b' := by
  have hMapAux4 := congrArg Complex.im h
  have hTailBound := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, coe_re, coe_im, zero_mul, add_zero, zero_add, sub_zero] at hMapAux4 hTailBound
  have hb : (b : ℝ) = b' := mul_right_cancel₀ τ.im_pos.ne' hMapAux4
  have ha : (a : ℝ) = a' := by rw [hb] at hTailBound; linarith
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

private lemma automorphy_factor_ne_zero2 (hX : IsMobiusTransform X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h0
  obtain ⟨hd, hc⟩ := int_period_coords_unique (τ := τ₁) (a := X 1 1) (b := X 1 0) (a' := 0) (b' := 0)
    (by push_cast; linear_combination h0)
  have hDetAux4 := hX.1
  rw [Matrix.det_fin_two, hd, hc] at hDetAux4
  simp at hDetAux4

private lemma det_quotient_eq_first_column (hX : IsMobiusTransform X τ₁ τ₂) :
    detAutomorphyQuotient X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [detAutomorphyQuotient, div_eq_iff (automorphy_factor_ne_zero2 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma det_quotient_mul_tau (hX : IsMobiusTransform X τ₁ τ₂) :
    detAutomorphyQuotient X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [detAutomorphyQuotient, div_mul_eq_mul_div, div_eq_iff (automorphy_factor_ne_zero2 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem exists_matrix_of_multiplier {τ₁ τ₂ : ℍ} {β : ℂ}
    (hβ : β ∈ multiplierSubgroup (periodPairOf τ₁) (periodPairOf τ₂)) (hBeta : β ≠ 0) :
    ∃ X, IsMobiusTransform X τ₁ τ₂ ∧ detAutomorphyQuotient X τ₁ = β := by
  obtain ⟨m, n, h₁⟩ := PeriodPair.mem_lattice.1 (hβ 1 (periodPairOf τ₁).ω₁_mem_lattice)
  obtain ⟨m', n', h₂⟩ := PeriodPair.mem_lattice.1 (hβ _ (periodPairOf τ₁).ω₂_mem_lattice)
  simp only [periodPairOf, mul_one] at h₁ h₂
  have hDetAux4 : ((n' : ℂ) - n * τ₁) * β = m * n' - m' * n := by
    linear_combination (-(n' : ℂ)) * h₁ + (n : ℂ) * h₂
  have hUpdate2 : (m : ℂ) * τ₁ - m' = ((n' : ℂ) - n * τ₁) * τ₂ := by
    linear_combination (τ₁ : ℂ) * h₁ - h₂
  have hw : (n' : ℂ) - n * τ₁ ≠ 0 := by
    intro h0
    obtain ⟨hn', hn⟩ := int_period_coords_unique (τ := τ₁) (a := n') (b := -n) (a' := 0) (b' := 0)
      (by push_cast; linear_combination h0)
    have hnNonneg : n = 0 := by omega
    subst hnNonneg hn'
    obtain ⟨-, hm⟩ := int_period_coords_unique (τ := τ₁) (a := m') (b := 0) (a' := 0) (b' := m)
      (by push_cast at h₁ h₂ ⊢; linear_combination h₂ - (τ₁ : ℂ) * h₁)
    subst hm
    exact hBeta (by rw [← h₁]; simp)
  have hpos : 0 < ((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2 := by
    have h := Complex.normSq_pos.2 hw
    rw [Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at h
    nlinarith
  have hNormProd : ((m : ℝ) * n' - m' * n) * τ₁.im =
      τ₂.im * (((n' : ℝ) - n * τ₁.re) ^ 2 + (n * τ₁.im) ^ 2) := by
    have hMapAux4 := congrArg Complex.im hUpdate2
    have hTailBound := congrArg Complex.re hUpdate2
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, coe_re, coe_im, zero_mul, sub_zero, add_zero, zero_sub] at hMapAux4 hTailBound
    linear_combination ((n' : ℝ) - n * τ₁.re) * hMapAux4 + (n * τ₁.im) * hTailBound
  have hDetPos4 : (0 : ℝ) < m * n' - m' * n :=
    pos_of_mul_pos_left (hNormProd ▸ mul_pos τ₂.im_pos hpos) τ₁.im_pos.le
  refine ⟨!![m, -m'; -n, n'], ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have : (0 : ℤ) < m * n' - m' * n := by exact_mod_cast hDetPos4
    linarith
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    linear_combination hUpdate2
  · rw [detAutomorphyQuotient, div_eq_iff, Matrix.det_fin_two_of]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      linear_combination -hDetAux4
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      push_cast
      contrapose! hw
      linear_combination hw

theorem matrix_eq_of_det_quotient_eq {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : IsMobiusTransform X τ₁ τ₂)
    (hX' : IsMobiusTransform X' τ₁ τ₂) (h : detAutomorphyQuotient X τ₁ = detAutomorphyQuotient X' τ₁) : X = X' := by
  have h₁ : (X 0 0 : ℂ) - X 1 0 * τ₂ = X' 0 0 - X' 1 0 * τ₂ := by
    rw [← det_quotient_eq_first_column hX, ← det_quotient_eq_first_column hX', h]
  have h₂ : (X 1 1 : ℂ) * τ₂ - X 0 1 = X' 1 1 * τ₂ - X' 0 1 := by
    rw [← det_quotient_mul_tau hX, ← det_quotient_mul_tau hX', h]
  obtain ⟨ha, hc⟩ := int_period_coords_unique (τ := τ₂) (a := X 0 0) (b := -X 1 0) (a' := X' 0 0)
    (b' := -X' 1 0) (by push_cast; linear_combination h₁)
  obtain ⟨hb, hd⟩ := int_period_coords_unique (τ := τ₂) (a := -X 0 1) (b := X 1 1) (a' := -X' 0 1)
    (b' := X' 1 1) (by push_cast; linear_combination h₂)
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · simpa using hb
  · simpa using hc
  · exact hd

end ArithmeticResults.DegreeTheory
