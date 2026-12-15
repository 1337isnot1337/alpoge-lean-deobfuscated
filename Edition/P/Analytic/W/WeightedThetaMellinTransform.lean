/- Reading edition
Evaluates the Mellin transform of the averaged theta series minus its constant term for Re
s > 1 using gamma factors and a signed norm series.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions
import P.Analytic.F.FundamentalConeNormSummability
import P.Analytic.U.UnitFoldingOverFundamentalCone
import P.Analytic.T.ThetaMellinTransformEvaluation
import P.Analytic.A.AveragedThetaContinuityAndDecay
import P.Analytic.A.AveragedThetaNonzeroDecomposition

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem real_sign_mul_self (x : ℝ) : complexSign x * complexSign x = 1 := by
  unfold complexSign; split_ifs <;> norm_num

private theorem place_sign_mul_self (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    realPlaceSignProduct A x * realPlaceSignProduct A x = 1 := by
  unfold realPlaceSignProduct
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ real_sign_mul_self _

private theorem real_sign_mul_eq_abs (x : ℝ) : complexSign x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold complexSign
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem mellin_exponent_re (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    shiftedSignExponent K A (s.re : ℂ) = (((shiftedSignExponent K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [shiftedSignExponent]

private theorem norm_mellin_integrand_eq_signed (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    ((‖(t : ℂ) ^ (shiftedSignExponent K A s - 1) *
        (realPlaceExpFactor A y * gaussianTerm2 A a (fun v ↦ t * expLogPlaceCoord y v))‖ : ℝ) : ℂ) =
      realPlaceSignProduct A a * ((t : ℂ) ^ (shiftedSignExponent K A (s.re : ℂ) - 1) *
        (realPlaceExpFactor A y * gaussianTerm2 A a (fun v ↦ t * expLogPlaceCoord y v))) := by
  have h1 : shiftedSignExponent K A (s.re : ℂ) - 1 = (((shiftedSignExponent K A s).re - 1 : ℝ) : ℂ) := by
    rw [mellin_exponent_re]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow ht.le]
  simp only [realPlaceExpFactor, gaussianTerm2, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Complex.norm_exp, norm_prod, Complex.sub_re, Complex.one_re]
  have h2 : realPlaceSignProduct A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold realPlaceSignProduct; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ real_sign_mul_eq_abs _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

section
open scoped Classical

private theorem lintegral_norm_mellin_integrand (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (shiftedSignExponent K A s - 1) *
        (realPlaceExpFactor A p.2 * gaussianTerm2 A a (fun v ↦ p.1 * expLogPlaceCoord p.2 v))‖ₑ
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archimedeanGammaFactor A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|Algebra.norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hI := (theta_mellin_integral_eq_gamma_factor A s hs a ha).1
  have hRealPartSpec := (theta_mellin_integral_eq_gamma_factor A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Set.Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (shiftedSignExponent K A s - 1) *
        (realPlaceExpFactor A p.2 * gaussianTerm2 A a (fun v ↦ p.1 * expLogPlaceCoord p.2 v))‖ : ℝ) : ℂ) =
      realPlaceSignProduct A a * ((p.1 : ℂ) ^ (shiftedSignExponent K A (s.re : ℂ) - 1) *
        (realPlaceExpFactor A p.2 * gaussianTerm2 A a (fun v ↦ p.1 * expLogPlaceCoord p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact norm_mellin_integrand_eq_signed A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (shiftedSignExponent K A s - 1) *
        (realPlaceExpFactor A p.2 * gaussianTerm2 A a (fun v ↦ p.1 * expLogPlaceCoord p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archimedeanGammaFactor A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, hRealPartSpec]
    linear_combination (((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archimedeanGammaFactor A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * place_sign_mul_self A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (shiftedSignExponent K A s - 1) *
        (realPlaceExpFactor A p.2 * gaussianTerm2 A a (fun v ↦ p.1 * expLogPlaceCoord p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hc, ofReal_norm, enorm_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

end

private theorem continuous_gaussian_integrand (A : Finset {v : InfinitePlace K // v.IsReal}) (b : K) :
    Continuous (fun p : ℝ × logSpace K ↦
      realPlaceExpFactor A p.2 * gaussianTerm2 A b (fun v ↦ p.1 * expLogPlaceCoord p.2 v)) := by
  have hl := continuous_logPlaceCoord (K := K)
  unfold realPlaceExpFactor gaussianTerm2 expLogPlaceCoord
  fun_prop

private theorem measurable_mellin_integrand (A : Finset {v : InfinitePlace K // v.IsReal}) (c : ℂ) (b : K) :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (realPlaceExpFactor A p.2 * gaussianTerm2 A b (fun v ↦ p.1 * expLogPlaceCoord p.2 v))) :=
  ((Complex.measurable_ofReal.comp measurable_fst).pow_const c).mul
    (continuous_gaussian_integrand A b).measurable

private instance instCountableNumberField : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem ne_zero_of_mem_fundamentalCone (x : K) (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

theorem mellin_averaged_theta_sub_const (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * realPlaceSignProduct A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A) (shiftedSignExponent K A s) ∧
    mellin (fun t ↦ averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A) (shiftedSignExponent K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archimedeanGammaFactor A s *
        weightedConeSeries (S : Set K) (fun a ↦ w a * realPlaceSignProduct A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (shiftedSignExponent K A s - 1) *
    (realPlaceExpFactor A p.2 * gaussianTerm2 A b (fun v ↦ p.1 * expLogPlaceCoord p.2 v))) with hGEq2
  have hGMeasurable : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (measurable_mellin_integrand A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [hGEq2]
    rw [thetaIntegrand_unit_shift, ← hunit ε a ha]
    ring
  have hConePointSpec2 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archimedeanGammaFactor A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [hGEq2, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp only [← enorm_mul]
    rw [lintegral_norm_mellin_integrand A s hs0 a (ne_zero_of_mem_fundamentalCone _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [hConePointSpec2]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archimedeanGammaFactor A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (summable_cone_norm_neg_rpow S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := integral_tsum_fundamentalDomain_eq_cone (volume.restrict (Set.Ioi 0)) S G
    (fun b ↦ (hGMeasurable b).aestronglyMeasurable) hinv hfin
  have hU' := tsum_lintegral_fundamentalDomain_eq_cone (volume.restrict (Set.Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (hGMeasurable b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (Set.univ ×ˢ unitLatticeFundamentalDomain K) =
      (volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitLatticeFundamentalDomain K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have hSumIntegralNorm : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitLatticeFundamentalDomain K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have hIntegralTsum2 := integral_tsum (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitLatticeFundamentalDomain K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (hGMeasurable b).aestronglyMeasurable) hSumIntegralNorm
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitLatticeFundamentalDomain K))) := fun b ↦
    ⟨(hGMeasurable b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitLatticeFundamentalDomain K)))) b)
      (lt_top_iff_ne_top.mpr hSumIntegralNorm)⟩
  have hTermIntegral : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫ p, G b p ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitLatticeFundamentalDomain K))) =
        ∫ t, ∫ y, G b (t, y) ∂(volume.restrict (unitLatticeFundamentalDomain K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (unitLatticeFundamentalDomain K))) (volume.restrict (Set.Ioi 0)) :=
    fun b ↦ (hGMeasurable b).aestronglyMeasurable.integral_prod_right'
  have hLintegralNormEq : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (unitLatticeFundamentalDomain K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLatticeFundamentalDomain K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ lintegral_prod _ (hGMeasurable b).enorm.aemeasurable
  have hTsumLintegral : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (unitLatticeFundamentalDomain K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top hSumIntegralNorm (ENNReal.tsum_le_tsum fun b ↦ by
      rw [hLintegralNormEq]; exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have hIntegralTsum := integral_tsum hgm hTsumLintegral
  have hAeTsum : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLatticeFundamentalDomain K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (hGMeasurable b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLatticeFundamentalDomain K)))
      fun b ↦ ((hGMeasurable b).enorm.lintegral_prod_right').aemeasurable]
    simp only [← hLintegralNormEq]
    exact hSumIntegralNorm
  have hAeOnPos : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (t : ℂ) ^ (shiftedSignExponent K A s - 1) • (averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitLatticeFundamentalDomain K)) := by
    filter_upwards [hAeTsum, ae_restrict_mem measurableSet_Ioi] with t hTsum hSq
    have ht : (0 : ℝ) < t := hSq
    have hc : (t : ℂ) ^ (shiftedSignExponent K A s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have hGFormula : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (shiftedSignExponent K A s - 1) *
        (w b * (realPlaceExpFactor A y * gaussianTerm2 A b (fun v ↦ t * expLogPlaceCoord y v))) := fun b y ↦ by
      simp only [hGEq2]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (unitLatticeFundamentalDomain K)) =
        ‖(t : ℂ) ^ (shiftedSignExponent K A s - 1)‖ₑ * ∫⁻ y in unitLatticeFundamentalDomain K,
          ‖w b * (realPlaceExpFactor A y * gaussianTerm2 A (b : K) (fun v ↦ t * expLogPlaceCoord y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [hGFormula, enorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in unitLatticeFundamentalDomain K,
        ‖w b * (realPlaceExpFactor A y * gaussianTerm2 A (b : K) (fun v ↦ t * expLogPlaceCoord y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (enorm_ne_zero.mpr hc)] at hTsum
      exact lt_irrefl _ hTsum
    rw [averagedTheta_sub_baseMargin_eq_tsum S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [hGFormula]
    exact (integral_const_mul _ _).symm
  have hMellinEq : mellin (fun t ↦ averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A) (shiftedSignExponent K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitLatticeFundamentalDomain K))
        ∂(volume.restrict (Set.Ioi 0)) := integral_congr_ae hAeOnPos
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (shiftedSignExponent K A s - 1) •
        (averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A)) (Set.Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((continuousOn_averaged_theta S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (shiftedSignExponent K A s - 1) • (averagedThetaSeries (S : Set K) w A t - thetaConstantTerm K w A)‖ₑ
          ∂(volume.restrict (Set.Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (unitLatticeFundamentalDomain K))‖ₑ
          ∂(volume.restrict (Set.Ioi 0)) := lintegral_congr_ae (hAeOnPos.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (unitLatticeFundamentalDomain K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (unitLatticeFundamentalDomain K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr hTsumLintegral
  · rw [hMellinEq, hIntegralTsum]
    simp only [← hTermIntegral]
    rw [← hIntegralTsum2, hU]
    have hConePointSpec : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archimedeanGammaFactor A s *
            ((w a * realPlaceSignProduct A a) * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [hGEq2]
      rw [integral_const_mul, (theta_mellin_integral_eq_gamma_factor A s hs0 a (ne_zero_of_mem_fundamentalCone _ a.2.2)).2]
      ring
    rw [tsum_congr hConePointSpec, tsum_mul_left]
    rfl


end HeckeAnalysis

end Deduction2
