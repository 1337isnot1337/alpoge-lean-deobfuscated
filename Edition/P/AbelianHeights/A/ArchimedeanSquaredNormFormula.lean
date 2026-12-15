/- Reading edition
Relates the real determinant of a complex derivative to the squared modulus of its complex
determinant, together with norm identities, to derive the archimedean squared-norm formula
from chart bounds.
-/

module
public import P.AbelianHeights.T.TopFormDescentAndHeightCriteria
import P.AbelianHeights.T.ThetaSeriesMeasureTheory

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MeasureTheory ThetaAnalysis

variable {g : ℕ}

private lemma nnnorm_sq_mul_comm (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

private lemma normSq_mul_nnnorm_sq (f d : ℂ) :
    ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 = (‖f * d‖₊ : ENNReal) ^ 2 := by
  rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
    ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

private lemma real_det_fderiv_eq_normSq_det {X : (Fin g → ℂ) → Fin g → ℂ} {u : Fin g → ℂ}
    (hX : DifferentiableAt ℂ X u) :
    ((fderiv ℂ X u).restrictScalars ℝ).det = Complex.normSq
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det := by
  have hdx : ∀ j, DifferentiableAt ℂ (fun v => X v j) u := differentiableAt_pi.1 hX
  have hFderivPi : fderiv ℂ X u = ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => X v j) u :=
    fderiv_pi hdx
  rw [det_restrictScalars_eq_normSq, hFderivPi]
  rfl

theorem arch_sq_norm_formula_of_chart_bounds : archSqNormFormulaOfChartBounds := by
  intro hPD hCA hAux hEval hCoeffMem g M hM L _ F _ _ ρ s τ σ ε m c hGood hRhoPos hc
  obtain ⟨m', hle, hm, hcoeff, hEvalSpec⟩ := hEval g M hM L F ρ hRhoPos m
  have hIndependentOfM : modelJacobianFunction hM m s τ σ ε = modelJacobianFunction hM m' s τ σ ε := by
    funext z
    simp only [modelJacobianFunction, hm, hcoeff]
  have hc' : ∀ᵐ z, modelJacobianFunction hM m' s τ σ ε z = c := by rwa [← hIndependentOfM]
  rw [hCoeffMem g L _ m m' hle hm hcoeff s]
  obtain ⟨U, X, H, hU, hUProp, hX, hH, hRel, hSub, hUSpec⟩ :=
    hAux g M hM L F ρ s τ σ ε m' hGood hEvalSpec
  have hτ : sourceSiegel τ := hGood.1
  set P := periodParallelotope τ (M : ℝ) with hPEq
  have hA : MeasurableSet P := (hPD g τ M hτ).1
  have hUPMeas : MeasurableSet (U ∩ P) := hU.measurableSet.inter hA
  have hAeMatrixEq : ∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
    filter_upwards [hRel, hc'] with u hd hcu hu
    rw [hd hu, hcu]
  have hVolumeInter : volume (U ∩ P) = volume P := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc volume P ≤ volume (U ∩ P ∪ P \ U) := measure_mono fun u hu => by
          by_cases h : u ∈ U
          · exact Or.inl ⟨h, hu⟩
          · exact Or.inr ⟨hu, h⟩
      _ ≤ volume (U ∩ P) + volume (P \ U) := measure_union_le _ _
      _ = volume (U ∩ P) := by rw [hUProp, add_zero]
  refine le_antisymm ?_ ?_
  ·
    have hae : ∀ᵐ u ∂(volume.restrict (U ∩ P)),
        (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
      filter_upwards [ae_restrict_mem hUPMeas, ae_restrict_of_ae hAeMatrixEq] with u hu hpu
      rw [nnnorm_sq_mul_comm, hpu hu.1]
    calc m'.archSqNorm2 s
        ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono hSub
      _ ≤ ∫⁻ u in U ∩ P, (‖(Matrix.of fun j k : Fin g =>
            fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
            (‖H u‖₊ : ENNReal) ^ 2 :=
          hCA g U P X H hU hA hX hH.continuousOn
      _ = ∫⁻ _ in U ∩ P, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ P) := setLIntegral_const _ _
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume P := by rw [hVolumeInter]
  ·
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    set N := toMeasurable volume {u | ¬ (u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c)} with hN
    have hNNull : volume N = 0 := by
      rw [hN, measure_toMeasurable]
      exact hAeMatrixEq
    set S := (U ∩ P) \ N with hS
    have hSMeas : MeasurableSet S := hUPMeas.diff (measurableSet_toMeasurable _ _)
    have hOnS2 : ∀ u ∈ S, u ∈ U ∧ H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
      intro u hu
      refine ⟨hu.1.1, ?_⟩
      by_contra h
      exact hu.2 (subset_toMeasurable _ _ fun h' => h (h' hu.1.1))
    have hXDiffAt : ∀ u ∈ S, DifferentiableAt ℂ X u := fun u hu =>
      hX.differentiableAt (hU.mem_nhds (hOnS2 u hu).1)
    have hfd : ∀ u ∈ S, HasFDerivWithinAt X ((fderiv ℂ X u).restrictScalars ℝ) S u :=
      fun u hu => ((hXDiffAt u hu).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have hDetNeZero : ∀ u ∈ S, ((fderiv ℂ X u).restrictScalars ℝ).det ≠ 0 := by
      intro u hu h0
      rw [real_det_fderiv_eq_normSq_det (hXDiffAt u hu), Complex.normSq_eq_zero] at h0
      have hg := (hOnS2 u hu).2
      rw [h0, mul_zero] at hg
      exact hc0 hg.symm
    have hVolumeS : volume S = volume P := by
      rw [hS, measure_sdiff_null hNNull, hVolumeInter]
    have hlhs : ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 * volume S := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun hSMeas fun u hu => ?_
      rw [real_det_fderiv_eq_normSq_det (hXDiffAt u hu), normSq_mul_nnnorm_sq, (hOnS2 u hu).2]
    let incl : ∀ z : Fin g → ℂ, {u // u ∈ S ∧ X u = z} → {u // u ∈ U ∩ P ∧ X u = z} :=
      fun z u => ⟨u.1, u.2.1.1, u.2.2⟩
    have hincl : ∀ z, Function.Injective (incl z) := by
      intro z u u' h
      have h' : (incl z u).1 = (incl z u').1 := congrArg Subtype.val h
      exact Subtype.ext h'
    calc (‖c‖₊ : ENNReal) ^ 2 * volume P
        = ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
          (‖H u‖₊ : ENNReal) ^ 2 := by rw [hlhs, hVolumeS]
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ S ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_det_le_lintegral_fiber_tsum volume hSMeas hfd hDetNeZero _
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono fun z =>
            ENNReal.tsum_comp_le_tsum_of_injective (hincl z) fun u => (‖H u.1‖₊ : ENNReal) ^ 2
      _ ≤ m'.archSqNorm2 s := lintegral_mono_ae hUSpec

end ArithmeticCore.AbelianHeights2
