/- Reading edition
Reduces real parts of period matrices by integer translations and combines unimodular
reduction with inversions. Shows every theta null vector is a scaled monomial image of one
at a reduced period matrix.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.U.UnimodularReductionOfQuadraticForms
import P.AdditionalResults.M.ModularTransformationsOfThetaNulls
import P.AdditionalResults.T.ThetaNullNormLowerBounds

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem im_unimodular_conj2 (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Matrix (Fin g) (Fin g) ℤ) :
    ((U.map Int.cast)ᵀ * Ω * U.map Int.cast : Matrix _ _ ℂ).map Complex.im =
      (U.map Int.cast)ᵀ * Ω.map Complex.im * U.map Int.cast := by
  ext i j
  simp [Matrix.mul_apply, Complex.im_sum, Complex.re_sum]

theorem exists_real_part_reduced (d : 2 ∣ r) (z : r ≠ 0) (s : CellAssignment Ω) : ∃ Ω' M, CellAssignment Ω' ∧ IsThetaMonomialAction M ∧ thetaNullVector r Ω' = M (thetaNullVector r Ω) ∧
    Ω'.map Complex.im = Ω.map Complex.im ∧ ∀ i j, |(Ω' i j).re| ≤ 1 / 2 := by
  have b : (Matrix.of fun i j => -round (Ω i j).re : Matrix (Fin g) (Fin g) ℤ).IsSymm := by
    ext i j
    simp [s.1.apply i j]
  obtain ⟨h, M, m, e⟩ := translate_theta_monomial d z s b
  refine ⟨_, M, h, m, e, ?_, fun i j => ?_⟩
  · ext i j
    simp
  · have := abs_sub_round (Ω i j).re
    simpa [sub_eq_add_neg] using this

theorem exists_scale_minimal (d : 2 ∣ r) (z : r ≠ 0) (s : CellAssignment Ω) : ∃ (Ω' : _) (c : ℂ) (M : _), CellAssignment Ω' ∧ IsThetaMonomialAction M ∧ c ≠ 0 ∧
    thetaNullVector r Ω' = c • M (thetaNullVector r Ω) ∧ ∀ (Ω'' : _) (c' : ℂ) (M' : _), CellAssignment Ω'' → IsThetaMonomialAction M' → c' ≠ 0 →
      thetaNullVector r Ω'' = c' • M' (thetaNullVector r Ω') → 10 ≤ 11 * ‖c'‖ := by
  set N : Set ℝ := {t | ∃ (Ω' : _) (c : ℂ) (M : _), CellAssignment Ω' ∧ IsThetaMonomialAction M ∧ c ≠ 0 ∧
    thetaNullVector r Ω' = c • M (thetaNullVector r Ω) ∧ t = ‖thetaNullVector r Ω'‖} with hN
  have ne : N.Nonempty := ⟨_, Ω, 1, 1, s, IsThetaMonomialAction.one2, one_ne_zero, by simp, rfl⟩
  have p : (0 : ℝ) < 2 ^ g := by positivity
  have lb : ∀ t ∈ N, (2 ^ g : ℝ)⁻¹ ≤ t := by
    rintro _ ⟨Ω', c, M, s', -, -, -, rfl⟩
    rw [inv_le_iff_one_le_mul₀' p]
    exact low d z s'
  have hBddBelow : BddBelow N := ⟨_, lb⟩
  have pos : 0 < sInf N := lt_of_lt_of_le (inv_pos.2 p) (le_csInf ne lb)
  obtain ⟨t, ⟨Ω', c, M, s', m, c0, e, rfl⟩, lt⟩ :=
    exists_lt_of_csInf_lt ne (show sInf N < 11 / 10 * sInf N by linarith)
  refine ⟨Ω', c, M, s', m, c0, e, fun Ω'' c' M' s'' m' hC0 e' => ?_⟩
  have h : sInf N ≤ ‖thetaNullVector r Ω''‖ := csInf_le hBddBelow ⟨Ω'', c' * c, M' * M, s'', m'.mul m, mul_ne_zero hC0 c0, by
    rw [e', e]; simp [smul_smul], rfl⟩
  rw [e', norm_smul, m'.norm z] at h
  have := norm_nonneg c'
  by_contra k
  push Not at k
  nlinarith [mul_le_mul_of_nonneg_left lt.le this]

theorem reduce (d : 2 ∣ r) (z : r ≠ 0) (s : CellAssignment Ω) :
    ∃ (Ω' : _) (c : ℂ) (M : _), IsSiegelReduced Ω' ∧ IsThetaMonomialAction M ∧ c ≠ 0 ∧ thetaNullVector r Ω = c • M (thetaNullVector r Ω') := by
  obtain ⟨Ω₁, c, M, s₁, m, c0, e, h⟩ := exists_scale_minimal d z s
  have hs : (Ω₁.map Complex.im).IsSymm := s₁.1.map _
  obtain ⟨U, u, k⟩ := exists_unimodular_reduction_bound g (Ω₁.map Complex.im) hs (1 / 2) (by norm_num) (fun U u i => by
    obtain ⟨s₂, M₂, m₂, e₂⟩ := unimodular_monomial_action d z s₁ u
    obtain ⟨upperMatrix, M₃, s₃, m₃, e₃, i₃, r₃⟩ := exists_real_part_reduced d z s₂
    obtain ⟨fieldExt, c₄, M₄, s₄, m₄, n₄, hStep, e₄⟩ := exists_inversion_theta_monomial d z s₃ i
    have := h fieldExt c₄ (M₄ * M₃ * M₂) s₄ ((m₄.mul m₃).mul m₂) hStep (by rw [e₄, e₃, e₂]; rfl)
    rw [← im_unimodular_conj2, ← i₃, Matrix.map_apply]
    have p : 0 < (upperMatrix i i).im := s₃.2.diag_pos (i := i)
    have q : ‖upperMatrix i i‖ ^ 2 = (upperMatrix i i).re ^ 2 + (upperMatrix i i).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have a : 4 / 5 ≤ ‖upperMatrix i i‖ := by nlinarith
    have b := abs_le.1 (r₃ i i)
    by_contra k
    push Not at k
    nlinarith)
  obtain ⟨s₂, M₂, m₂, e₂⟩ := unimodular_monomial_action d z s₁ u
  obtain ⟨upperMatrix, M₃, s₃, m₃, e₃, i₃, r₃⟩ := exists_real_part_reduced d z s₂
  obtain ⟨M', m', e'⟩ := ((m₃.mul m₂).mul m).inv2 z
  refine ⟨upperMatrix, c⁻¹, M', ⟨⟨s₃, fun x => ?_⟩, fun i j => (r₃ i j).trans (by norm_num)⟩, m', inv_ne_zero c0, ?_⟩
  · have := k x
    rw [i₃, im_unimodular_conj2]
    push_cast
    linarith
  · have : M' (M₃ (M₂ (M (thetaNullVector r Ω)))) = thetaNullVector r Ω := congrArg (fun F : End ℂ _ => F (thetaNullVector r Ω)) e'
    rw [e₃, e₂, e]
    simp [this, smul_smul, c0]

end diagonalEqualizer.K.IsFormulaDefinable

end
