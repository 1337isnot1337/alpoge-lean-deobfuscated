/- Reading edition
Computes the Mellin integral of a signed theta term over (0,∞) times log space via an
exponential change of variables, obtaining Gamma factors, a sign product and |N(a)|^(−s).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.H.HeckeThetaAndTraceDualDefinitions
import P.Analytic.H.HeckeThetaLogCoordinates
import P.Analytic.H.HeckeThetaTermDefinitions
import P.Analytic.T.ThetaMellinGammaFactors
import P.Analytic.L.LogSpaceChangeOfVariables
import P.Analytic.L.LogarithmicPlaceCoordinates

namespace Deduction2

namespace HeckeAnalysis

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical


private lemma sum_half_indicator_eq (A : Finset {v : InfinitePlace K // v.IsReal})
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    ext v
    simp
  rw [hf, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.Embedding.coe_subtype]
  ring

private lemma exp_change_theta_integrand (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    ((Real.exp τ : ℝ) : ℂ) * (((Real.exp τ : ℝ) : ℂ) ^ (shiftedSignExponent K A s - 1) *
      (realPlaceExpFactor A y * gaussianTerm2 A a (fun v ↦ Real.exp τ * expLogPlaceCoord y v))) =
      thetaMellinIntegrand A s a (fun v ↦ τ + logPlaceCoord y v) := by
  have hExpTauCastNeZero : ((Real.exp τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos τ).ne'
  rw [cpow_def_of_ne_zero hExpTauCastNeZero, ← Complex.ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hsum : ∑ v : InfinitePlace K, ((v.mult : ℂ) * s / 2 +
      (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) *
      ((τ + logPlaceCoord y v : ℝ) : ℂ) =
      shiftedSignExponent K A s * τ + ∑ w ∈ A, ((logPlaceCoord y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, sum_half_indicator_eq]
    simp_rw [Complex.ofReal_add, add_div]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (logPlaceCoord y v : ℂ)) =
        (Module.finrank ℚ K : ℂ) * s / 2 * τ := by
      have hm : ∑ v : InfinitePlace K, ((v.mult : ℝ) * logPlaceCoord y v : ℝ) = 0 :=
        sum_mult_logPlaceCoord_eq_zero y
      have hm' : ∑ v : InfinitePlace K, (v.mult : ℂ) * (logPlaceCoord y v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hm
      have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
        rw [← InfinitePlace.sum_mult_eq]
        push_cast
        rfl
      calc ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (logPlaceCoord y v : ℂ))
          = (s / 2 * τ) * ∑ v : InfinitePlace K, (v.mult : ℂ) +
            s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (logPlaceCoord y v : ℂ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ = _ := by rw [hn, hm']; ring
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    unfold shiftedSignExponent
    ring
  unfold thetaMellinIntegrand realPlaceExpFactor gaussianTerm2
  rw [hsum]
  push_cast
  simp_rw [← Complex.ofReal_exp]
  rw [← Complex.exp_sum, Complex.exp_add (shiftedSignExponent K A s * τ), Complex.ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((expLogPlaceCoord y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (logPlaceCoord y x : ℂ)) := by
    intro x
    rw [expLogPlaceCoord, Complex.ofReal_exp, Complex.exp_add]
  simp_rw [hu]
  have he : cexp ((τ : ℂ) * (shiftedSignExponent K A s - 1)) = cexp (shiftedSignExponent K A s * τ) / cexp (τ : ℂ) := by
    rw [← Complex.exp_sub]
    ring_nf
  rw [he]
  field_simp

private noncomputable def expDensity (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma measurable_expDensity : Measurable expDensity :=
  Real.measurable_exp.real_toNNReal

private lemma map_exp_withDensity_eq_restrict :
    (volume.withDensity (fun τ ↦ (expDensity τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
    Measure.restrict_apply hS]
  have hPosPartEqExpImage : S ∩ Set.Ioi 0 = Real.exp '' (Real.exp ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨Real.log x, by simpa [Real.exp_log (Set.mem_Ioi.mp hx0)] using hx,
        Real.exp_log (Set.mem_Ioi.mp hx0)⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hτ, Real.exp_pos τ⟩
  rw [hPosPartEqExpImage, ← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul
    (Real.measurable_exp hS) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  congr 1
  funext x
  simp [expDensity, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]

private lemma measurableEmbedding_exp : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
    (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log
    (fun x ↦ Real.log_exp x)

private lemma prod_restrict_eq_map_withDensity :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (expDensity p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  rw [← map_exp_withDensity_eq_restrict, ← prod_withDensity_left (measurable_expDensity.coe_nnreal_ennreal : Measurable
    (fun τ ↦ (expDensity τ : ENNReal))), ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

theorem theta_mellin_integral_eq_gamma_factor (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (shiftedSignExponent K A s - 1) *
        (realPlaceExpFactor A p.2 * gaussianTerm2 A a (fun v ↦ p.1 * expLogPlaceCoord p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (shiftedSignExponent K A s - 1) *
        (realPlaceExpFactor A p.2 * gaussianTerm2 A a (fun v ↦ p.1 * expLogPlaceCoord p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * archimedeanGammaFactor A s * realPlaceSignProduct A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, hIntegralSpec⟩ := integral_thetaMellinIntegrand A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ expDensity p.1) :=
    measurable_expDensity.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    measurableEmbedding_exp.prodMap MeasurableEmbedding.id
  have key : ∀ p : ℝ × logSpace K, expDensity p.1 • (((Real.exp p.1 : ℝ) : ℂ) ^
      (shiftedSignExponent K A s - 1) * (realPlaceExpFactor A p.2 * gaussianTerm2 A a
        (fun v ↦ Real.exp p.1 * expLogPlaceCoord p.2 v))) =
      thetaMellinIntegrand A s a (fun v ↦ p.1 + logPlaceCoord p.2 v) := by
    intro p
    rw [NNReal.smul_def, Complex.real_smul, expDensity, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact exp_change_theta_integrand A s a p.1 p.2
  rw [prod_restrict_eq_map_withDensity]
  constructor
  · rw [hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas]
    refine ((integrable_shifted_logCoord_iff _).mpr hint).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (key p).symm
  · rw [hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
    have hc : ∫ p : ℝ × logSpace K, expDensity p.1 • (fun q : ℝ × logSpace K ↦ (q.1 : ℂ) ^
        (shiftedSignExponent K A s - 1) * (realPlaceExpFactor A q.2 * gaussianTerm2 A a
          (fun v ↦ q.1 * expLogPlaceCoord q.2 v))) (Prod.map Real.exp id p)
          ∂((volume : Measure ℝ).prod (volume : Measure (logSpace K))) =
        ∫ p : ℝ × logSpace K, thetaMellinIntegrand A s a (fun v ↦ p.1 + logPlaceCoord p.2 v) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ key p)
    rw [hc, integral_shifted_logCoord_eq, hIntegralSpec]
    push_cast
    rw [inv_pow]
    field_simp

end HeckeAnalysis

end Deduction2
