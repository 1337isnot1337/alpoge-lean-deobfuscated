/- Reading edition
Proves that a matrix factorization intertwines Hecke transformations with modular group
actions by composing fractional linear maps on the upper half-plane.
-/

module
public import P.Consequences.Q.QSeriesSectionsAndFrickeScalingPart2

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane
open scoped MatrixGroups

private theorem coeffs_eq_zero_of_linear_eq_zero {c d : ℤ} {τ : ℍ} (h : (c : ℂ) * τ + d = 0) : c = 0 ∧ d = 0 := by
  have hMapAux4 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hMapAux4
  have hc : c = 0 := by
    rcases mul_eq_zero.1 hMapAux4 with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_ne_zero
  subst hc
  refine ⟨rfl, ?_⟩
  simpa using h

private theorem modular_group_denom_ne_zero (g : SL(2, ℤ)) (τ : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := coeffs_eq_zero_of_linear_eq_zero h
  have hDetAux4 := g.2
  rw [Matrix.det_fin_two] at hDetAux4
  simp [h0, h1] at hDetAux4

private theorem hecke_matrix_bottom_row (l : ℕ) (hl : 0 < l) (B : Option (Fin l)) :
    heckeMatrix l B 1 0 = 0 ∧ heckeMatrix l B 1 1 ≠ 0 := by
  cases B <;> simp [heckeMatrix, hl.ne']

private theorem coe_hecke_action_eq_fraction {l : ℕ} (hl : 0 < l) (B : Option (Fin l)) (τ : ℍ) :
    ((heckeAction l B τ : ℍ) : ℂ) =
      (((heckeMatrix l B 0 0 : ℤ) : ℂ) * τ + ((heckeMatrix l B 0 1 : ℤ) : ℂ)) /
        (((heckeMatrix l B 1 0 : ℤ) : ℂ) * τ + ((heckeMatrix l B 1 1 : ℤ) : ℂ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases B with
  | none =>
    have hMapAux4 : 0 < ((l : ℂ) * τ).im := by
      simpa using mul_pos hl' τ.im_pos
    simp only [heckeAction, heckeMatrix]
    rw [ofComplex_apply_of_im_pos hMapAux4]
    simp
  | some k =>
    have hMapAux4 : 0 < (((τ : ℂ) + k.val) / l).im := by
      simpa using div_pos τ.im_pos hl'
    simp only [heckeAction, heckeMatrix]
    rw [ofComplex_apply_of_im_pos hMapAux4]
    simp

private theorem fractional_linear_comp_eq_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ)
    (hN : ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) ≠ 0) :
    (((M 0 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 0 1 : ℤ) : ℂ)) /
      (((M 1 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 1 1 : ℤ) : ℂ)) =
    ((((M * N) 0 0 : ℤ) : ℂ) * z + (((M * N) 0 1 : ℤ) : ℂ)) /
      ((((M * N) 1 0 : ℤ) : ℂ) * z + (((M * N) 1 1 : ℤ) : ℂ)) := by
  set D := ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) with hD
  have e : ∀ i : Fin 2, ((M i 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) / D) +
      ((M i 1 : ℤ) : ℂ) = ((((M * N) i 0 : ℤ) : ℂ) * z + (((M * N) i 1 : ℤ) : ℂ)) / D := by
    intro i
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  rw [e 0, e 1, div_div_div_cancel_right₀ hN]

theorem hecke_action_smul_of_matrix_eq {l : ℕ} (hl : 0 < l) {B B' : Option (Fin l)} {g γ : SL(2, ℤ)}
    (h : heckeMatrix l B * g.1 = γ.1 * heckeMatrix l B') (τ : ℍ) :
    heckeAction l B (g • τ) = γ • heckeAction l B' τ := by
  have hB' : ((heckeMatrix l B' 1 0 : ℤ) : ℂ) * τ + ((heckeMatrix l B' 1 1 : ℤ) : ℂ) ≠ 0 := by
    obtain ⟨h0, h1⟩ := hecke_matrix_bottom_row l hl B'
    simpa [h0] using h1
  apply UpperHalfPlane.ext
  rw [coe_hecke_action_eq_fraction hl, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
    coe_hecke_action_eq_fraction hl]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [fractional_linear_comp_eq_mul _ _ _ (modular_group_denom_ne_zero g τ), fractional_linear_comp_eq_mul _ _ _ hB', h]

end ArithmeticResults
