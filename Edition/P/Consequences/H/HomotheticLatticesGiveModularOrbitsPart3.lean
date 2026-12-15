/- Reading edition
Proves that upper half-plane parameters defining homothetic period lattices lie in the
same SL2(ℤ) orbit using uniqueness of integer lattice coordinates.
-/

module
public import P.Consequences.S.ScaledStandardPeriodPairPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma lattice_integer_coords_unique {τ : ℍ} {x y x' y' : ℤ}
    (h : (x : ℂ) + y * (τ : ℂ) = x' + y' * (τ : ℂ)) : x = x' ∧ y = y' := by
  have hMapAux4 := congrArg Complex.im h
  have hTailBound := congrArg Complex.re h
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re] at hMapAux4 hTailBound
  have hy : (y : ℝ) = y' := by
    have : ((y : ℝ) - y') * τ.im = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right τ.im_pos.ne')
  have hx : (x : ℝ) = x' := by rw [hy] at hTailBound; linarith
  exact ⟨by exact_mod_cast hx, by exact_mod_cast hy⟩
theorem exists_smul_eq_of_scaled_lattice_eq {τ₁ τ₂ : ℍ} {μ : ℂ} (hμ : μ ≠ 0)
    (h : (scaledPeriodPair4 τ₁ μ hμ).lattice = (scaledPeriodPair4 τ₂ 1 one_ne_zero).lattice) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  obtain ⟨d, c, h1⟩ : ∃ m n : ℤ, (m : ℂ) * μ + n * (μ * τ₁) = 1 := by
    have h0 := (scaledPeriodPair4 τ₂ 1 one_ne_zero).ω₁_mem_lattice
    rw [← h] at h0
    exact PeriodPair.mem_lattice.1 h0
  obtain ⟨b, a, h2⟩ : ∃ m n : ℤ, (m : ℂ) * μ + n * (μ * τ₁) = 1 * τ₂ := by
    have h0 := (scaledPeriodPair4 τ₂ 1 one_ne_zero).ω₂_mem_lattice
    rw [← h] at h0
    exact PeriodPair.mem_lattice.1 h0
  obtain ⟨p, q, h3⟩ : ∃ m n : ℤ, (m : ℂ) * 1 + n * (1 * τ₂) = μ := by
    have h0 := (scaledPeriodPair4 τ₁ μ hμ).ω₁_mem_lattice
    rw [h] at h0
    exact PeriodPair.mem_lattice.1 h0
  obtain ⟨r, s, h4⟩ : ∃ m n : ℤ, (m : ℂ) * 1 + n * (1 * τ₂) = μ * τ₁ := by
    have h0 := (scaledPeriodPair4 τ₁ μ hμ).ω₂_mem_lattice
    rw [h] at h0
    exact PeriodPair.mem_lattice.1 h0
  have e1 : ((d * p + c * r : ℤ) : ℂ) + ((d * q + c * s : ℤ) : ℂ) * (τ₂ : ℂ) =
      ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * (τ₂ : ℂ) := by
    push_cast
    linear_combination (d : ℂ) * h3 + (c : ℂ) * h4 + h1
  have e2 : ((b * p + a * r : ℤ) : ℂ) + ((b * q + a * s : ℤ) : ℂ) * (τ₂ : ℂ) =
      ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * (τ₂ : ℂ) := by
    push_cast
    linear_combination (b : ℂ) * h3 + (a : ℂ) * h4 + h2
  obtain ⟨h21, hPowTwentyTwo⟩ := lattice_integer_coords_unique e1
  obtain ⟨hEleven, h12⟩ := lattice_integer_coords_unique e2
  have hDetAux4 : (a * d - b * c) * (r * q - s * p) = -1 := by
    linear_combination (c * s + d * q) * hEleven - (c * r + d * p) * h12 - h21
  have key : (τ₂ : ℂ) * ((c : ℂ) * τ₁ + d) = (a : ℂ) * τ₁ + b := by
    linear_combination ((a : ℂ) * τ₁ + b) * h1 - ((c : ℂ) * τ₁ + d) * h2
  have hTailBound := congrArg Complex.re key
  have hMapAux4 := congrArg Complex.im key
  simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re] at hTailBound hMapAux4
  have hWitness : τ₂.im * (((c : ℝ) * τ₁.re + d) ^ 2 + ((c : ℝ) * τ₁.im) ^ 2) =
      τ₁.im * ((a * d - b * c : ℤ) : ℝ) := by
    push_cast
    linear_combination ((c : ℝ) * τ₁.re + d) * hMapAux4 - (c : ℝ) * τ₁.im * hTailBound
  have hD : a * d - b * c = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hDetAux4 with hD | hD
    · exact hD
    · rw [hD] at hWitness
      have h5 : 0 ≤ τ₂.im * (((c : ℝ) * τ₁.re + d) ^ 2 + ((c : ℝ) * τ₁.im) ^ 2) :=
        mul_nonneg τ₂.im_pos.le (by positivity)
      have h6 := τ₁.im_pos
      push_cast at hWitness
      linarith
  let g : SL(2, ℤ) := ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hD⟩
  refine ⟨g, ?_⟩
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  have hNonzero : (c : ℂ) * τ₁ + d ≠ 0 := by
    intro h0
    have h7 : μ * ((c : ℂ) * τ₁ + d) = 1 := by linear_combination h1
    rw [h0, mul_zero] at h7
    exact zero_ne_one h7
  simp only [g, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq, eq_intCast,
    Complex.ofReal_intCast]
  rw [div_eq_iff hNonzero]
  exact key.symm

end ArithmeticResults
