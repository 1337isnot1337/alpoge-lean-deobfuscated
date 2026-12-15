/- Reading edition
Establishes integrability and summability on the line Re s = 2 and uses a Perron-type
contour integral to express the ramp-smoothed class prime-power sum as a convergent
series.
-/

module

public import P.Zeta.S.SmoothedRampExplicitFormulaKernel
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
import P.Zeta.R.RampMellinTransformBounds
import P.Zeta.R.RampCutoffMellinInversion

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace PerronFormula

theorem dirichletTerm_eq (σ : G) (s : ℂ) (pj : ℕ × ℕ) :
    frobeniusPowerTerm sh σ s pj = (vonMangoldtClassWeight sh σ pj : ℂ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s)) := by
  unfold frobeniusPowerTerm vonMangoldtClassWeight
  split_ifs with hp
  · congr
  · simp

theorem natCast_cpow_mul_eq (n m : ℕ) (s : ℂ) :
    (n : ℂ) ^ (-((m : ℂ) * s)) = (((n : ℝ) ^ m : ℝ) : ℂ) ^ (-s) := by
  rw [show -((m : ℂ) * s) = (m : ℂ) * (-s) by ring, Complex.natCast_cpow_natCast_mul]
  congr 1
  norm_cast

theorem norm_dirichletTerm_vertical (σ : G) (t : ℝ) (pj : ℕ × ℕ) :
    ‖frobeniusPowerTerm sh σ (2 + t * I) pj‖ = ‖frobeniusPowerTerm sh σ 2 pj‖ := by
  rw [dirichletTerm_eq, dirichletTerm_eq, norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos pj.1 with h0 | hp0
  · by_cases hc : vonMangoldtClassWeight sh σ pj = 0
    · simp [hc]
    · have hNotPrimeAndPos : ¬ (pj.1.Prime ∧ 1 ≤ pj.2) := fun hp => hp.1.ne_zero h0
      exact absurd (by unfold vonMangoldtClassWeight; exact if_neg hNotPrimeAndPos) hc
  · rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.norm_natCast_cpow_of_pos hp0]
    congr 2
    simp

theorem summable_norm_dirichletTerm_two (D : LogDerivDecomposition sh) (σ : G) :
    Summable fun pj : ℕ × ℕ => ‖frobeniusPowerTerm sh σ 2 pj‖ :=
  summable_norm_iff.2 (D.seriesHasSum σ 2 (by norm_num)).summable

theorem measurable_dirichletTerm_vertical (σ : G) (pj : ℕ × ℕ) :
    Measurable fun t : ℝ => frobeniusPowerTerm sh σ (2 + t * I) pj := by
  simp only [dirichletTerm_eq]
  exact measurable_const.mul (measurable_const.pow
    (by fun_prop : Continuous fun t : ℝ => -((pj.2 : ℂ) * (2 + (t : ℂ) * I))).measurable)

theorem norm_rampMellin_vertical_le {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (t : ℝ) :
    ‖rampMellinKernel ξ h (2 + t * I)‖ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h * (1 + t ^ 2)⁻¹ := by
  have hRealPartEqTwo : (2 + t * I : ℂ).re = 2 := by simp
  have hle := norm_rampMellin_le hξ hh (s := 2 + t * I) (by rw [hRealPartEqTwo]; norm_num)
  rw [hRealPartEqTwo] at hle
  have hNormSqEq : ‖(2 + t * I : ℂ)‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hb2 : ‖(2 + t * I + 1 : ℂ)‖ ^ 2 = 9 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ha0 : 0 ≤ ‖(2 + t * I : ℂ)‖ := norm_nonneg _
  have hShiftNormNonneg : 0 ≤ ‖(2 + t * I + 1 : ℂ)‖ := norm_nonneg _
  have hab : ‖(2 + t * I : ℂ)‖ ≤ ‖(2 + t * I + 1 : ℂ)‖ := by nlinarith
  have hOneAddSqLeNormProd : 1 + t ^ 2 ≤ ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha0]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hX : 0 ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h := by positivity
  calc ‖rampMellinKernel ξ h (2 + t * I)‖
      ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := hle
    _ = 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := by
      rw [mul_assoc, div_mul_eq_div_div]
    _ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (1 + t ^ 2) := div_le_div_of_nonneg_left hX hpos hOneAddSqLeNormProd
    _ = _ := div_eq_mul_inv _ _

theorem continuous_rampMellin_vertical {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Continuous fun t : ℝ => rampMellinKernel ξ h (2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := differentiableAt_rampMellin hξ hh (s := 2 + t * I) (by norm_num)
  exact hd.continuousAt.comp (f := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)

theorem integrable_rampMellin_vertical {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable fun t : ℝ => rampMellinKernel ξ h (2 + t * I) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (ξ + h) ^ ((2 : ℝ) + 1) / h))
    (continuous_rampMellin_vertical hξ hh).aestronglyMeasurable
    (ae_of_all _ fun t => norm_rampMellin_vertical_le hξ hh t)

theorem perron_integral_term {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (σ : G) (pj : ℕ × ℕ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, frobeniusPowerTerm sh σ (2 + t * I) pj * rampMellinKernel ξ h (2 + t * I) =
      ((vonMangoldtClassWeight sh σ pj * rampCutoff ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ) := by
  by_cases hp : pj.1.Prime ∧ 1 ≤ pj.2
  · have hx : 0 < (pj.1 : ℝ) ^ pj.2 := pow_pos (Nat.cast_pos.2 hp.1.pos) _
    have e : ∀ t : ℝ, frobeniusPowerTerm sh σ (2 + t * I) pj * rampMellinKernel ξ h (2 + t * I) =
        (vonMangoldtClassWeight sh σ pj : ℂ) *
          (rampMellinKernel ξ h (2 + t * I) * (((pj.1 : ℝ) ^ pj.2 : ℝ) : ℂ) ^ (-(2 + t * I))) := by
      intro t
      rw [dirichletTerm_eq, natCast_cpow_mul_eq]
      ring
    have hEstimateAtTwo := rampCutoff_mellin_inversion hξ hh (two_pos : (0 : ℝ) < 2) hx
    simp only [Complex.ofReal_ofNat] at hEstimateAtTwo
    simp_rw [e]
    rw [integral_const_mul, show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun a b c => by ring, hEstimateAtTwo]
    push_cast
    ring
  · have h0 : vonMangoldtClassWeight sh σ pj = 0 := by unfold vonMangoldtClassWeight; exact if_neg hp
    have e : ∀ t : ℝ, frobeniusPowerTerm sh σ (2 + t * I) pj = 0 := fun t => by rw [dirichletTerm_eq, h0]; simp
    simp [e, h0]

end PerronFormula

theorem LogDerivDecomposition.hasSum_perron (D : LogDerivDecomposition sh) (hShape2 : ZeroEstimates.isShareSystem sh) (σ : G) {ξ h : ℝ}
    (hξ : 0 < ξ) (hh : 0 < h) :
    HasSum (fun pj : ℕ × ℕ => ((vonMangoldtClassWeight sh σ pj * rampCutoff ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, D.smoothedExplicitIntegrand σ ξ h (2 + t * I)) := by
  have hW := PerronFormula.integrable_rampMellin_vertical hξ hh
  have hnorm : ∀ (pj : ℕ × ℕ) (t : ℝ),
      ‖frobeniusPowerTerm sh σ (2 + t * I) pj * rampMellinKernel ξ h (2 + t * I)‖ =
        ‖frobeniusPowerTerm sh σ 2 pj‖ * ‖rampMellinKernel ξ h (2 + t * I)‖ := by
    intro pj t
    rw [norm_mul, PerronFormula.norm_dirichletTerm_vertical]
  have hint : ∀ pj : ℕ × ℕ,
      Integrable fun t : ℝ => frobeniusPowerTerm sh σ (2 + t * I) pj * rampMellinKernel ξ h (2 + t * I) := by
    intro pj
    refine Integrable.mono' (hW.norm.const_mul ‖frobeniusPowerTerm sh σ 2 pj‖) ?_
      (ae_of_all _ fun t => (hnorm pj t).le)
    exact (PerronFormula.measurable_dirichletTerm_vertical σ pj).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hsum : Summable fun pj : ℕ × ℕ =>
      ∫ t : ℝ, ‖frobeniusPowerTerm sh σ (2 + t * I) pj * rampMellinKernel ξ h (2 + t * I)‖ := by
    have e : (fun pj : ℕ × ℕ =>
        ∫ t : ℝ, ‖frobeniusPowerTerm sh σ (2 + t * I) pj * rampMellinKernel ξ h (2 + t * I)‖) =
          fun pj => ‖frobeniusPowerTerm sh σ 2 pj‖ * ∫ t : ℝ, ‖rampMellinKernel ξ h (2 + t * I)‖ := by
      funext pj
      simp_rw [hnorm]
      exact integral_const_mul _ _
    rw [e]
    exact (PerronFormula.summable_norm_dirichletTerm_two D σ).mul_right _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have hTsumMulEq : ∀ t : ℝ, ∑' pj : ℕ × ℕ, frobeniusPowerTerm sh σ (2 + t * I) pj * rampMellinKernel ξ h (2 + t * I) =
      D.smoothedExplicitIntegrand σ ξ h (2 + t * I) := by
    intro t
    have hs := D.seriesHasSum σ (2 + t * I) (by norm_num)
    rw [tsum_mul_right, hs.tsum_eq]
    simp only [LogDerivDecomposition.smoothedExplicitIntegrand, logDeriv_apply]
  simp_rw [hTsumMulEq] at hS
  convert hS.mul_left (1 / (2 * (Real.pi : ℂ))) using 1
  funext pj
  exact (PerronFormula.perron_integral_term hξ hh σ pj).symm

end ZetaTheory
