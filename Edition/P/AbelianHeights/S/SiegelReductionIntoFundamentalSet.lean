/- Reading edition
Proves every Siegel matrix can be moved into a reduced region with an explicit constant,
using integral congruence of imaginary parts, determinant invariance, and induction on
genus.
-/

module
public import P.AbelianHeights.S.SymplecticThetaTransformations
public import P.Arithmetic.E.ExistenceOfReducedUnimodularForm
public import P.AbelianHeights.E.ExplicitThetaApproximationBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex ArithmeticCore.HeightUnderFieldExtension

private theorem im_congr_eq_integralCongruence {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ) (τ : Matrix (Fin n) (Fin n) ℂ) :
    ((U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)).map Complex.im = integralCongruence U (τ.map Complex.im) := by
  ext i j
  simp [integralCongruence, Matrix.mul_apply, Complex.im_sum, Complex.mul_im, Finset.sum_mul]

private theorem det_integralCongruence_eq {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det)
    (Y : Matrix (Fin n) (Fin n) ℝ) : (integralCongruence U Y).det = Y.det := by
  have h : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [integralCongruence, det_mul, det_mul, det_transpose, h]
  rcases Int.isUnit_iff.mp hU with h1 | h1 <;> simp [h1]

private theorem im_add_single_int {n : ℕ} (τ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℤ) :
    (τ + Matrix.single 0 0 (k : ℂ)).map Complex.im = τ.map Complex.im := by
  ext i j
  simp only [map_apply, Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> simp

private theorem reduction_bound_succ {g M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {eps4 : ℝ} (hEpsPos5 : 0 < eps4)
    (hIndexJ : ∀ Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ, IsTriangularReduced Y →
      (∀ x : Fin (g + 1) → ℝ, eps4 * ∑ j, Y j j * x j ^ 2 ≤ x ⬝ᵥ Y *ᵥ x) ∧
        (∀ i j, i ≤ j → eps4 * Y i i ≤ Y j j) ∧ ∀ i j, eps4 * |Y i j| ≤ Y i i) :
    hasReducedChartRepresentative (g + 1) M (eps4 / 2) := by
  intro τ hτ
  have hbdd := SymplecticThetaTransformation.bddAbove_im_det_orbit (M := M) hτ
  have hRangeNonempty : (Set.range fun Γ : SymplecticThetaTransformation (g + 1) M => ((Γ.act τ).map Complex.im).det).Nonempty :=
    ⟨_, SymplecticThetaTransformation.identity3 (g + 1) M, rfl⟩
  have hpos : 0 < (((SymplecticThetaTransformation.identity3 (g + 1) M).act τ).map Complex.im).det := hτ.2.det_pos
  have hs := lt_of_lt_of_le hpos (le_csSup hbdd ⟨_, rfl⟩)
  obtain ⟨_, ⟨Γ₀, rfl⟩, h₀⟩ := exists_lt_of_lt_csSup hRangeNonempty (half_lt_self hs)
  have hReduced : sourceSiegel (Γ₀.act τ) := Γ₀.act_mem_source_siegel hτ
  obtain ⟨U, hU, hUnimod⟩ := exists_unimodular_reduced_form hReduced.2
  obtain ⟨Γ₁', hImEq2⟩ := exists_unimodular_congruence hM h4 hU
  have hτ₁ : sourceSiegel ((Γ₁'.comp Γ₀).act τ) := (Γ₁'.comp Γ₀).act_mem_source_siegel hτ
  have hImEqU : ((Γ₁'.comp Γ₀).act τ).map Complex.im = integralCongruence U ((Γ₀.act τ).map Complex.im) := by
    rw [SymplecticThetaTransformation.comp_act, hImEq2 _ hReduced, im_congr_eq_integralCongruence]
  obtain ⟨gammaTwo, hGammaTwo⟩ := exists_first_diagonal_translation (g := g) hM h4
    (-round (((Γ₁'.comp Γ₀).act τ) 0 0).re)
  have hActComp : ((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) = (Γ₁'.comp Γ₀).act τ +
      Matrix.single 0 0 ((-round (((Γ₁'.comp Γ₀).act τ) 0 0).re : ℤ) : ℂ) := by
    rw [SymplecticThetaTransformation.comp_act, hGammaTwo _ hτ₁]
  have hτ₂ : sourceSiegel ((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) := (gammaTwo.comp (Γ₁'.comp Γ₀)).act_mem_source_siegel hτ
  have hImEq : ((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im = integralCongruence U ((Γ₀.act τ).map Complex.im) := by
    rw [hActComp, im_add_single_int, hImEqU]
  have hHalfLt : sSup (Set.range fun Γ : SymplecticThetaTransformation (g + 1) M => ((Γ.act τ).map Complex.im).det) / 2 <
      (((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ).map Complex.im).det := by
    rw [hImEq, det_integralCongruence_eq hU]
    exact h₀
  have hReHalf : |(((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re| ≤ 1 / 2 := by
    have h : (((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re =
        (((Γ₁'.comp Γ₀).act τ) 0 0).re - round (((Γ₁'.comp Γ₀).act τ) 0 0).re := by
      rw [hActComp]
      simp [sub_eq_add_neg]
    rw [h]
    exact abs_sub_round _
  have hJY := hIndexJ _ (hImEq ▸ hUnimod)
  by_cases hImLarge : 1 / 2 ≤ (((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im
  · refine ⟨(gammaTwo.comp (Γ₁'.comp Γ₀)).toThetaChartTransformation, hτ₂, fun x => ?_, fun j => ?_, fun i j => ?_⟩
    · have h2 : 0 ≤ ∑ j, (((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) j j).im * x j ^ 2 :=
        Finset.sum_nonneg fun j _ => mul_nonneg hτ₂.2.diag_pos.le (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (half_le_self hEpsPos5.le) h2).trans (hJY.1 x)
    · have h := hJY.2.1 0 j (Fin.zero_le j)
      simp only [map_apply] at h
      nlinarith
    · have h := hJY.2.2 i j
      simp only [map_apply] at h
      nlinarith [abs_nonneg (((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) i j).im]
  · exfalso
    push Not at hImLarge
    obtain ⟨GammaOut, hGammaOut⟩ := exists_partial_inversion (g := g) hM h4
    have h3 := (hGammaOut _ hτ₂).2
    have hle : ((GammaOut.act ((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det ≤
        sSup (Set.range fun Γ : SymplecticThetaTransformation (g + 1) M => ((Γ.act τ).map Complex.im).det) :=
      le_csSup hbdd ⟨GammaOut.comp (gammaTwo.comp (Γ₁'.comp Γ₀)), rfl⟩
    have hImPos : 0 < (((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im := hτ₂.2.diag_pos
    have hn : ‖((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 =
        (((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0).re ^ 2 + (((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hReAbs := abs_le.mp hReHalf
    have hlt : ‖((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 < 1 / 2 := by nlinarith
    have hnpos : 0 < ‖((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ) 0 0‖ ^ 2 := by nlinarith
    have hD : 0 < ((GammaOut.act ((gammaTwo.comp (Γ₁'.comp Γ₀)).act τ)).map Complex.im).det := by
      by_contra hD
      push Not at hD
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hnpos.le]
    nlinarith [mul_lt_mul_of_pos_left hlt hD]

theorem siegel_reduction_exists (g : ℕ) {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) : hasReducedChartRepresentative g M (1 / reductionDenominatorBound g) := by
  cases g with
  | zero =>
    intro τ hτ
    refine ⟨ThetaChartTransformation.identity3 0 M, hτ, fun x => ?_, fun j => j.elim0, fun i => i.elim0⟩
    simp
  | succ g =>
    have hD : (reductionDenominatorBound (g + 1) : ℝ) = 2 * reductionBound2 (g + 1) := by
      have h : reductionDenominatorBound (g + 1) = 2 * reductionBound2 (g + 1) := by
        simp only [reductionDenominatorBound, reductionBound2]
        ring
      exact_mod_cast h
    have hc : (1 : ℝ) / reductionDenominatorBound (g + 1) = 1 / reductionBound2 (g + 1) / 2 := by
      rw [hD, div_div, mul_comm]
    rw [hc]
    exact reduction_bound_succ hM h4 (one_div_pos.mpr (Nat.cast_pos.mpr (reduction_bound_pos _)))
      fun _ hIndexJ => hIndexJ.explicit_comparison_bounds

theorem siegel_reduction_constant : UniformThetaChartReduction := fun g =>
  ⟨1 / reductionDenominatorBound g, one_div_pos.mpr (Nat.cast_pos.mpr (by unfold reductionDenominatorBound; positivity)),
    fun _ hM h4 => siegel_reduction_exists g hM h4⟩

end ArithmeticCore.AbelianHeights2
