/- Reading edition
Combines Fourier continuity, a Cauchy–Schwarz bound for group convolutions, and
integrability of weighted energies to bound the change of the explicit-formula pairing
under adding a perturbation by its energies.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace PairingPerturbation2

noncomputable def sumTransformNormSq (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ τ : G, ‖truncFourier T (F τ) t‖ ^ 2

theorem sum_transform_norm_sq_nonneg (T : ℝ) (F : G → ℝ → ℝ) (t : ℝ) : 0 ≤ sumTransformNormSq T F t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem intervalIntegrable_fourierIntegrand {T : ℝ} {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume 0 T) (t : ℝ) :
    IntervalIntegrable (fun u => (F u : ℂ) * cexp (t * u * I)) volume 0 T :=
  IntervalIntegrable.mul_continuousOn
    (⟨hF.1.ofReal, hF.2.ofReal⟩ : IntervalIntegrable (fun u => (F u : ℂ)) volume 0 T) (by fun_prop)

theorem norm_fourierIntegrand (F : ℝ → ℝ) (t u : ℝ) : ‖(F u : ℂ) * cexp (t * u * I)‖ = |F u| := by
  rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem truncFourier_add {T : ℝ} {F H : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T)
    (hH : IntervalIntegrable H volume 0 T) (t : ℝ) :
    truncFourier T (F + H) t = truncFourier T F t + truncFourier T H t := by
  unfold truncFourier
  rw [← intervalIntegral.integral_add (intervalIntegrable_fourierIntegrand hF t)
    (intervalIntegrable_fourierIntegrand hH t)]
  congr 1
  funext u
  simp only [Pi.add_apply, ofReal_add, add_mul]

theorem continuous_truncFourier {T : ℝ} {F : ℝ → ℝ} (hF : IntervalIntegrable F volume 0 T) :
    Continuous (truncFourier T F) := by
  show Continuous fun t : ℝ => ∫ u in (0 : ℝ)..T, (F u : ℂ) * cexp (t * u * I)
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun u => |F u|) ?_ ?_
    hF.abs ?_
  · intro t
    exact (intervalIntegrable_fourierIntegrand hF t).def'.aestronglyMeasurable
  · intro t
    exact ae_of_all _ fun u _ => (norm_fourierIntegrand F t u).le
  · exact ae_of_all _ fun u _ => by fun_prop

theorem continuous_differentialNormSq {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) : Continuous (sumTransformNormSq T F) := by
  show Continuous fun t => ∑ τ : G, ‖truncFourier T (F τ) t‖ ^ 2
  exact continuous_finset_sum _ fun τ _ => ((continuous_truncFourier (hF τ)).norm.pow 2)

theorem differentialNormSq_add_le {T : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T)
    (t : ℝ) : sumTransformNormSq T (P + Q) t ≤ 2 * sumTransformNormSq T P t + 2 * sumTransformNormSq T Q t := by
  unfold sumTransformNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun τ _ => ?_
  have e : truncFourier T ((P + Q) τ) t = truncFourier T (P τ) t + truncFourier T (Q τ) t :=
    truncFourier_add (hP τ) (hQ τ) t
  rw [e]
  have h1 := norm_add_le (truncFourier T (P τ) t) (truncFourier T (Q τ) t)
  have h2 := norm_nonneg (truncFourier T (P τ) t + truncFourier T (Q τ) t)
  have h3 := mul_le_mul h1 h1 h2 (by positivity)
  nlinarith [sq_nonneg (‖truncFourier T (P τ) t‖ - ‖truncFourier T (Q τ) t‖)]

theorem norm_convolution_sum_le (a f h : G → ℂ) :
    ‖∑ σ : G, a σ * ∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤
      (∑ σ : G, ‖a σ‖) * (√(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2)) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hs := Equiv.sum_comp (Equiv.mulLeft σ) (fun τ => ‖f τ‖ ^ 2)
  simp only [Equiv.coe_mulLeft] at hs
  calc ‖∑ τ : G, f (σ * τ) * starRingEnd ℂ (h τ)‖ ≤ ∑ τ : G, ‖f (σ * τ)‖ * ‖h τ‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_mul]
    _ ≤ √(∑ τ : G, ‖f (σ * τ)‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ τ : G, ‖f τ‖ ^ 2) * √(∑ τ : G, ‖h τ‖ ^ 2) := by rw [hs]

theorem measurable_shifted_log_deriv (D : LogDerivDecomposition sh) (k : D.idx) (δ : ℝ) : Measurable (D.reLogDerivOnShiftedLine k δ) := by
  have h : Measurable (logDeriv (D.fn k)) :=
    (measurable_deriv (D.fn k)).div (D.hDifferentiable k).continuous.measurable
  show Measurable fun t : ℝ => (logDeriv (D.fn k) (1 / 2 + δ + t * I)).re
  exact Complex.measurable_re.comp (h.comp (by fun_prop))

theorem continuous_partnerOrientation (D : LogDerivDecomposition sh) {T : ℝ} (k : D.idx) {F H : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hH : ∀ τ, IntervalIntegrable (H τ) volume 0 T) :
    Continuous (D.weightedGroupCorrelation T k F H) := by
  show Continuous fun t => ∑ σ : G, D.coef σ k *
    ∑ τ : G, truncFourier T (F (σ * τ)) t * starRingEnd ℂ (truncFourier T (H τ) t)
  exact continuous_finset_sum _ fun σ _ => continuous_const.mul
    (continuous_finset_sum _ fun τ _ =>
      (continuous_truncFourier (hF _)).mul (Complex.continuous_conj.comp (continuous_truncFourier (hH τ))))

theorem norm_partner_le (D : LogDerivDecomposition sh) (T : ℝ) (k : D.idx) (F H : G → ℝ → ℝ) (t : ℝ) :
    ‖D.weightedGroupCorrelation T k F H t‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T H t)) :=
  norm_convolution_sum_le (fun σ => D.coef σ k) (fun τ => truncFourier T (F τ) t)
    (fun τ => truncFourier T (H τ) t)

theorem partner_add_sub (D : LogDerivDecomposition sh) {T : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    D.weightedGroupCorrelation T k (F + P) (F + P) t - D.weightedGroupCorrelation T k F F t =
      D.weightedGroupCorrelation T k F P t + D.weightedGroupCorrelation T k P F t + D.weightedGroupCorrelation T k P P t := by
  have e : ∀ τ, truncFourier T ((F + P) τ) t = truncFourier T (F τ) t + truncFourier T (P τ) t :=
    fun τ => truncFourier_add (hF τ) (hP τ) t
  simp only [LogDerivDecomposition.weightedGroupCorrelation, e, map_add, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem measurable_weightedNormSq (D : LogDerivDecomposition sh) (k : D.idx) (δ : ℝ) {T : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) :
    Measurable fun t => |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t :=
  (continuous_abs.measurable.comp (measurable_shifted_log_deriv D k δ)).mul (continuous_differentialNormSq hF).measurable

theorem lintegral_weighted_ne_top (D : LogDerivDecomposition sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (h : D.weightedL2Energy T δ F ≠ ⊤) (k : D.idx) :
    ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t) ≠ ⊤ := by
  intro hk
  apply h
  exact ENNReal.sum_eq_top.2 ⟨k, Finset.mem_univ _, hk⟩

theorem integrable_weightedNormSq (D : LogDerivDecomposition sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.weightedL2Energy T δ F ≠ ⊤) (k : D.idx) :
    Integrable fun t => |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t :=
  ⟨(measurable_weightedNormSq D k δ hF).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (sum_transform_norm_sq_nonneg _ _ _))).2
      (lt_top_iff_ne_top.2 (lintegral_weighted_ne_top D h k))⟩

theorem energy_toReal_eq (D : LogDerivDecomposition sh) {T δ : ℝ} {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.weightedL2Energy T δ F ≠ ⊤) :
    (D.weightedL2Energy T δ F).toReal = ∑ k, ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t := by
  show (∑ k, ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t)).toReal = _
  rw [ENNReal.toReal_sum fun k _ => lintegral_weighted_ne_top D h k]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun t => mul_nonneg (abs_nonneg _) (sum_transform_norm_sq_nonneg _ _ _))
    (measurable_weightedNormSq D k δ hF).aestronglyMeasurable).symm

theorem integrable_pairing (D : LogDerivDecomposition sh) {T δ : ℝ} (k : D.idx) {F : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (h : D.weightedL2Energy T δ F ≠ ⊤) :
    Integrable fun t => D.reLogDerivOnShiftedLine k δ t * (D.weightedGroupCorrelation T k F F t).re := by
  refine Integrable.mono' ((integrable_weightedNormSq D hF h k).const_mul (∑ σ : G, ‖D.coef σ k‖)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((measurable_shifted_log_deriv D k δ).mul
      (Complex.measurable_re.comp (continuous_partnerOrientation D k hF hF).measurable)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 := norm_partner_le D T k F F t
    rw [Real.mul_self_sqrt (sum_transform_norm_sq_nonneg _ _ _)] at h1
    calc |D.reLogDerivOnShiftedLine k δ t| * |(D.weightedGroupCorrelation T k F F t).re|
        ≤ |D.reLogDerivOnShiftedLine k δ t| * ((∑ σ : G, ‖D.coef σ k‖) * sumTransformNormSq T F t) :=
          mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans h1) (abs_nonneg _)
      _ = (∑ σ : G, ‖D.coef σ k‖) * (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t) := by ring

theorem integrable_cross_weighted (D : LogDerivDecomposition sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (hEnergyFFin : D.weightedL2Energy T δ F ≠ ⊤) (hEnergyPFin : D.weightedL2Energy T δ P ≠ ⊤) :
    Integrable fun t => |D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t)) := by
  refine Integrable.mono' ((integrable_weightedNormSq D hF hEnergyFFin k).add (integrable_weightedNormSq D hP hEnergyPFin k)) ?_
    (ae_of_all _ fun t => ?_)
  · exact ((continuous_abs.measurable.comp (measurable_shifted_log_deriv D k δ)).mul
      ((continuous_differentialNormSq hF).sqrt.mul (continuous_differentialNormSq hP).sqrt).measurable).aestronglyMeasurable
  · show ‖|D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t))‖ ≤
      |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t + |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t
    have a := Real.sqrt_nonneg (sumTransformNormSq T F t)
    have b := Real.sqrt_nonneg (sumTransformNormSq T P t)
    have ha := Real.mul_self_sqrt (sum_transform_norm_sq_nonneg T F t)
    have hb := Real.mul_self_sqrt (sum_transform_norm_sq_nonneg T P t)
    have hw := abs_nonneg (D.reLogDerivOnShiftedLine k δ t)
    rw [Real.norm_of_nonneg (by positivity)]
    have hab : √(sumTransformNormSq T F t) * √(sumTransformNormSq T P t) ≤ sumTransformNormSq T F t + sumTransformNormSq T P t := by
      nlinarith [sq_nonneg (√(sumTransformNormSq T F t) - √(sumTransformNormSq T P t))]
    nlinarith [mul_le_mul_of_nonneg_left hab hw]

theorem norm_pairing_diff_le (D : LogDerivDecomposition sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (t : ℝ) :
    ‖D.reLogDerivOnShiftedLine k δ t * (D.weightedGroupCorrelation T k (F + P) (F + P) t).re -
        D.reLogDerivOnShiftedLine k δ t * (D.weightedGroupCorrelation T k F F t).re‖ ≤
      (∑ σ : G, ‖D.coef σ k‖) * (2 * (|D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t))) +
        |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) := by
  rw [← mul_sub, ← Complex.sub_re, partner_add_sub D k hF hP t, Real.norm_eq_abs, abs_mul]
  have h1 := norm_partner_le D T k F P t
  have h2 := norm_partner_le D T k P F t
  have h3 := norm_partner_le D T k P P t
  have hSqrtMulSelf : √(sumTransformNormSq T P t) * √(sumTransformNormSq T P t) = sumTransformNormSq T P t :=
    Real.mul_self_sqrt (sum_transform_norm_sq_nonneg _ _ _)
  have hPartnerBound : |(D.weightedGroupCorrelation T k F P t + D.weightedGroupCorrelation T k P F t + D.weightedGroupCorrelation T k P P t).re| ≤
      ‖D.weightedGroupCorrelation T k F P t‖ + ‖D.weightedGroupCorrelation T k P F t‖ + ‖D.weightedGroupCorrelation T k P P t‖ :=
    (abs_re_le_norm _).trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  calc _ ≤ |D.reLogDerivOnShiftedLine k δ t| *
        ((∑ σ : G, ‖D.coef σ k‖) * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(sumTransformNormSq T P t) * √(sumTransformNormSq T F t)) +
          (∑ σ : G, ‖D.coef σ k‖) * (√(sumTransformNormSq T P t) * √(sumTransformNormSq T P t))) :=
        mul_le_mul_of_nonneg_left (hPartnerBound.trans (add_le_add (add_le_add h1 h2) h3)) (abs_nonneg _)
    _ = _ := by rw [hSqrtMulSelf]; ring

theorem cross_integral_le_sqrt (D : LogDerivDecomposition sh) {T δ : ℝ} (k : D.idx) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (hEnergyFFin : D.weightedL2Energy T δ F ≠ ⊤) (hEnergyPFin : D.weightedL2Energy T δ P ≠ ⊤) :
    ∫ t, |D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t)) ≤
      √(∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t) * √(∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) := by
  have hIntegrandFNonneg : ∀ t, 0 ≤ |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t :=
    fun t => mul_nonneg (abs_nonneg _) (sum_transform_norm_sq_nonneg _ _ _)
  have hIntegrandPNonneg : ∀ t, 0 ≤ |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t :=
    fun t => mul_nonneg (abs_nonneg _) (sum_transform_norm_sq_nonneg _ _ _)
  have hfg : ∀ t, |D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t)) =
      √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t) * √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) := by
    intro t
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul (abs_nonneg _)]
    calc |D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t))
        = (√|D.reLogDerivOnShiftedLine k δ t| * √|D.reLogDerivOnShiftedLine k δ t|) * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t)) := by
          rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = _ := by ring
  have mF : MemLp (fun t => √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_weightedNormSq D k δ hF).sqrt.aestronglyMeasurable]
    exact (integrable_weightedNormSq D hF hEnergyFFin k).congr (ae_of_all _ fun t => (Real.sq_sqrt (hIntegrandFNonneg t)).symm)
  have hMemLpP : MemLp (fun t => √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t)) (ENNReal.ofReal 2) volume := by
    rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq
      (measurable_weightedNormSq D k δ hP).sqrt.aestronglyMeasurable]
    exact (integrable_weightedNormSq D hP hEnergyPFin k).congr (ae_of_all _ fun t => (Real.sq_sqrt (hIntegrandPNonneg t)).symm)
  have e1 : ∫ t, √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t) ^ (2 : ℝ) =
      ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (hIntegrandFNonneg t)])
  have e2 : ∫ t, √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) ^ (2 : ℝ) =
      ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t :=
    integral_congr_ae (ae_of_all _ fun t => by beta_reduce; rw [Real.rpow_two, Real.sq_sqrt (hIntegrandPNonneg t)])
  calc ∫ t, |D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t))
      = ∫ t, √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t) * √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) :=
        integral_congr_ae (ae_of_all _ hfg)
    _ ≤ (∫ t, √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ t, √(|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (ae_of_all _ fun t => Real.sqrt_nonneg _) (ae_of_all _ fun t => Real.sqrt_nonneg _) mF hMemLpP
    _ = _ := by rw [e1, e2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

end PairingPerturbation2

open PairingPerturbation2 in
theorem LogDerivDecomposition.energy_add_le (D : LogDerivDecomposition sh) {T δ : ℝ} {P Q : G → ℝ → ℝ}
    (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T) (hQ : ∀ τ, IntervalIntegrable (Q τ) volume 0 T) :
    D.weightedL2Energy T δ (P + Q) ≤ 2 * D.weightedL2Energy T δ P + 2 * D.weightedL2Energy T δ Q := by
  have key : ∀ k, ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T (P + Q) t) ≤
      2 * (∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t)) +
        2 * ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T Q t) := by
    intro k
    rw [← lintegral_const_mul _ (measurable_weightedNormSq D k δ hP).ennreal_ofReal,
      ← lintegral_const_mul _ (measurable_weightedNormSq D k δ hQ).ennreal_ofReal,
      ← lintegral_add_left ((measurable_weightedNormSq D k δ hP).ennreal_ofReal.const_mul _)]
    refine lintegral_mono fun t => ?_
    have hy : 0 ≤ |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t := mul_nonneg (abs_nonneg _) (sum_transform_norm_sq_nonneg _ _ _)
    have hz : 0 ≤ |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T Q t := mul_nonneg (abs_nonneg _) (sum_transform_norm_sq_nonneg _ _ _)
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have hle := mul_le_mul_of_nonneg_left (differentialNormSq_add_le hP hQ t) (abs_nonneg (D.reLogDerivOnShiftedLine k δ t))
    calc ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T (P + Q) t)
        ≤ ENNReal.ofReal (2 * (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) +
            2 * (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T Q t)) := ENNReal.ofReal_le_ofReal (by linarith)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg h2 hy) (mul_nonneg h2 hz), ENNReal.ofReal_mul h2,
          ENNReal.ofReal_mul h2, ENNReal.ofReal_ofNat]
  calc D.weightedL2Energy T δ (P + Q)
      = ∑ k, ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T (P + Q) t) := rfl
    _ ≤ ∑ k, (2 * (∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t)) +
          2 * ∫⁻ t, ENNReal.ofReal (|D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T Q t)) :=
        Finset.sum_le_sum fun k _ => key k
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

open PairingPerturbation2 in
theorem LogDerivDecomposition.pairing_perturbation_le (D : LogDerivDecomposition sh) {T δ : ℝ} (hδ : 0 < δ) {F P : G → ℝ → ℝ}
    (hF : ∀ τ, IntervalIntegrable (F τ) volume 0 T) (hP : ∀ τ, IntervalIntegrable (P τ) volume 0 T)
    (hEnergyFFin : D.weightedL2Energy T δ F ≠ ⊤) (hEnergyPFin : D.weightedL2Energy T δ P ≠ ⊤) :
    |D.explicitFormulaPairing T δ (F + P) - D.explicitFormulaPairing T δ F| ≤
      D.coefNormSum * (2 * √((D.weightedL2Energy T δ F).toReal * (D.weightedL2Energy T δ P).toReal) +
        (D.weightedL2Energy T δ P).toReal) := by
  have hFPInt : ∀ τ, IntervalIntegrable ((F + P) τ) volume 0 T := fun τ => (hF τ).add (hP τ)
  have hSumNeTop : D.weightedL2Energy T δ (F + P) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEnergyFFin,
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hEnergyPFin⟩) (D.energy_add_le hF hP)
  have diff : D.explicitFormulaPairing T δ (F + P) - D.explicitFormulaPairing T δ F =
      ∑ k, ∫ t, (D.reLogDerivOnShiftedLine k δ t * (D.weightedGroupCorrelation T k (F + P) (F + P) t).re -
        D.reLogDerivOnShiftedLine k δ t * (D.weightedGroupCorrelation T k F F t).re) := by
    unfold LogDerivDecomposition.explicitFormulaPairing
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      (integral_sub (integrable_pairing D k hFPInt hSumNeTop) (integrable_pairing D k hF hEnergyFFin)).symm
  have nn : ∀ (H : G → ℝ → ℝ) k, 0 ≤ ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T H t :=
    fun H k => integral_nonneg fun t => mul_nonneg (abs_nonneg _) (sum_transform_norm_sq_nonneg _ _ _)
  have hIntegralFLe : ∀ k, ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t ≤ (D.weightedL2Energy T δ F).toReal := by
    intro k
    rw [energy_toReal_eq D hF hEnergyFFin]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T F t)
      (fun k _ => nn F k) (Finset.mem_univ k)
  have hIntegralPLe : ∀ k, ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t ≤ (D.weightedL2Energy T δ P).toReal := by
    intro k
    rw [energy_toReal_eq D hP hEnergyPFin]
    exact Finset.single_le_sum (f := fun k => ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t)
      (fun k _ => nn P k) (Finset.mem_univ k)
  rw [diff, Real.sqrt_mul ENNReal.toReal_nonneg, LogDerivDecomposition.coefNormSum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hA : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hc := integrable_cross_weighted D k hF hP hEnergyFFin hEnergyPFin
  have hw := integrable_weightedNormSq D hP hEnergyPFin k
  have hb : Integrable fun t => (∑ σ : G, ‖D.coef σ k‖) *
      (2 * (|D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t))) +
        |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) :=
    ((hc.const_mul 2).add hw).const_mul _
  calc |∫ t, (D.reLogDerivOnShiftedLine k δ t * (D.weightedGroupCorrelation T k (F + P) (F + P) t).re -
        D.reLogDerivOnShiftedLine k δ t * (D.weightedGroupCorrelation T k F F t).re)|
      ≤ ∫ t, (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (|D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t))) +
            |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hb (ae_of_all _ fun t => norm_pairing_diff_le D k hF hP t)
    _ = (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (∫ t, |D.reLogDerivOnShiftedLine k δ t| * (√(sumTransformNormSq T F t) * √(sumTransformNormSq T P t))) +
            ∫ t, |D.reLogDerivOnShiftedLine k δ t| * sumTransformNormSq T P t) := by
        rw [integral_const_mul, integral_add (hc.const_mul 2) hw, integral_const_mul]
    _ ≤ (∑ σ : G, ‖D.coef σ k‖) *
          (2 * (√(D.weightedL2Energy T δ F).toReal * √(D.weightedL2Energy T δ P).toReal) +
            (D.weightedL2Energy T δ P).toReal) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          (hIntegralPLe k)) hA
        exact (cross_integral_le_sqrt D k hF hP hEnergyFFin hEnergyPFin).trans (mul_le_mul (Real.sqrt_le_sqrt (hIntegralFLe k))
          (Real.sqrt_le_sqrt (hIntegralPLe k)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end ZetaTheory
