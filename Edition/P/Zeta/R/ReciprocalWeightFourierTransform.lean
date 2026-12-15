/- Reading edition
Defines the truncated Fourier transform of u0/(u0 + u), establishes continuity, decay and
an integrated square bound, and expands the modulated target transform.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

namespace ZetaTheory.SpectralPositivity

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def weightTransform (u0 T ξ : ℝ) : ℂ :=
  truncFourier T (fun u => u0 / (u0 + u)) ξ

namespace AuxiliaryEstimates8

theorem norm_cexp_real_mul_mul_I (ξ u : ℝ) : ‖cexp (ξ * u * I)‖ = 1 := by
  rw [← ofReal_mul]
  exact norm_exp_ofReal_mul_I _

theorem continuousOn_reciprocal_weight {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) :
    ContinuousOn (fun u : ℝ => u0 / (u0 + u)) (Set.uIcc 0 T) :=
  continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x hx => by
    rw [Set.uIcc_of_le hT] at hx
    exact (show 0 < u0 + x by linarith [hx.1]).ne'

theorem intervalIntegrable_weight_mul_cexp {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (s : ℝ) :
    IntervalIntegrable (fun u : ℝ => ((u0 / (u0 + u) : ℝ) : ℂ) * cexp (s * u * I)) volume 0 T :=
  ((continuous_ofReal.comp_continuousOn (continuousOn_reciprocal_weight hu0 hT)).mul
    (by fun_prop : Continuous fun u : ℝ => cexp (s * u * I)).continuousOn).intervalIntegrable

theorem integral_reciprocal_weight {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, u0 / (u0 + u) = logScaleBound u0 T := by
  calc ∫ u in (0 : ℝ)..T, u0 / (u0 + u) = u0 * ∫ u in (0 : ℝ)..T, (u0 + u)⁻¹ := by
        simp_rw [div_eq_mul_inv]
        exact intervalIntegral.integral_const_mul _ _
    _ = u0 * Real.log ((u0 + T) / (u0 + 0)) := by
        rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) u0,
          integral_inv_of_pos (by linarith) (by linarith)]
    _ = logScaleBound u0 T := by
        unfold logScaleBound
        rw [add_zero, add_div, div_self hu0.ne']

theorem hasDerivAt_reciprocal_weight {u0 x : ℝ} (hx : u0 + x ≠ 0) :
    HasDerivAt (fun y : ℝ => u0 / (u0 + y)) (-u0 / (u0 + x) ^ 2) x :=
  ((hasDerivAt_const x u0).div ((hasDerivAt_id' x).const_add u0) hx).congr_deriv (by ring)

theorem integral_weight_deriv_neg {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, u0 / (u0 + u) ^ 2 = 1 - u0 / (u0 + T) := by
  have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) T, 0 < u0 + x := fun x hx => by
    rw [Set.uIcc_of_le hT] at hx
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => -(u0 / (u0 + y)))
    (fun x hx => (hasDerivAt_reciprocal_weight (hpos x hx).ne').neg.congr_deriv (by ring))]
  · rw [add_zero, div_self hu0.ne']
    ring
  · exact (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun x hx => pow_ne_zero 2 (hpos x hx).ne').intervalIntegrable

end AuxiliaryEstimates8

open AuxiliaryEstimates8

theorem target_transform_eq_shift_sum (γ : ℝ) (ψ : G → ℂ) {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (τ : G)
    (t : ℝ) :
    truncFourier T (target γ ψ u0 T τ) t = weightTransform u0 T t + ψ τ / 2 * weightTransform u0 T (t + γ) +
      starRingEnd ℂ (ψ τ) / 2 * weightTransform u0 T (t - γ) := by
  have hw := intervalIntegrable_weight_mul_cexp hu0 hT
  unfold weightTransform truncFourier
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hw t) ((hw (t + γ)).const_mul _),
    ← intervalIntegral.integral_add ((hw t).add ((hw (t + γ)).const_mul _))
      ((hw (t - γ)).const_mul _)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hT] at hu
  have hc : starRingEnd ℂ (cexp (γ * u * I)) = cexp (-(γ * u * I)) := by
    rw [← exp_conj]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I]
    ring
  have e1 : cexp (((t + γ : ℝ) : ℂ) * u * I) = cexp (t * u * I) * cexp (γ * u * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e2 : cexp (((t - γ : ℝ) : ℂ) * u * I) = cexp (t * u * I) * cexp (-(γ * u * I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [target, ite_eq_left (show 0 ≤ u ∧ u ≤ T from hu)]
  rw [e1, e2]
  push_cast
  rw [re_eq_add_conj, map_mul, hc]
  ring

theorem weightTransform_zero {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) :
    weightTransform u0 T 0 = logScaleBound u0 T := by
  show ∫ x in (0 : ℝ)..T, ((u0 / (u0 + x) : ℝ) : ℂ) * cexp (((0 : ℝ) : ℂ) * x * I) = _
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, integral_reciprocal_weight hu0 hT]

theorem norm_weightTransform_le_mass {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) (ξ : ℝ) :
    ‖weightTransform u0 T ξ‖ ≤ logScaleBound u0 T := by
  rw [← integral_reciprocal_weight hu0 hT]
  show ‖∫ x in (0 : ℝ)..T, ((u0 / (u0 + x) : ℝ) : ℂ) * cexp (ξ * x * I)‖ ≤ _
  refine intervalIntegral.norm_integral_le_of_norm_le hT
    (Filter.Eventually.of_forall fun x hx => ?_) (continuousOn_reciprocal_weight hu0 hT).intervalIntegrable
  rw [norm_mul, norm_cexp_real_mul_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hu0.le (by linarith [hx.1]))]

theorem norm_weightTransform_le_two_div_abs {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖weightTransform u0 T ξ‖ ≤ 2 / |ξ| := by
  have hXiMulINeZero : (ξ : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hξ) I_ne_zero
  have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) T, 0 < u0 + x := fun x hx => by
    rw [Set.uIcc_of_le hT] at hx
    linarith [hx.1]
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun y : ℝ => ((u0 / (u0 + y) : ℝ) : ℂ))
      ((-u0 / (u0 + x) ^ 2 : ℝ) : ℂ) x := fun x hx =>
    (hasDerivAt_reciprocal_weight (hpos x hx).ne').ofReal_comp
  have hExpQuotientDeriv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun y : ℝ => cexp (ξ * y * I) / (ξ * I))
      (cexp (ξ * x * I)) x := fun x _ => by
    have h := ((((hasDerivAt_id' (x : ℂ)).const_mul (ξ : ℂ)).mul_const I).cexp.div_const
      ((ξ : ℂ) * I)).comp_ofReal
    refine h.congr_deriv ?_
    rw [mul_one, mul_div_assoc, div_self hXiMulINeZero, mul_one]
  have hu' : ContinuousOn (fun x : ℝ => -u0 / (u0 + x) ^ 2) (Set.uIcc 0 T) :=
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  have hIntegrationByParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hExpQuotientDeriv
    (continuous_ofReal.comp_continuousOn hu').intervalIntegrable
    ((by fun_prop : Continuous fun x : ℝ => cexp (ξ * x * I)).intervalIntegrable 0 T)
  have hExpQuotientNorm : ∀ x : ℝ, ‖cexp (ξ * x * I) / (ξ * I)‖ = 1 / |ξ| := fun x => by
    rw [norm_div, norm_cexp_real_mul_mul_I, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hg : ∫ x in (0 : ℝ)..T, u0 / (u0 + x) ^ 2 * (1 / |ξ|) =
      (1 - u0 / (u0 + T)) * (1 / |ξ|) := by
    rw [intervalIntegral.integral_mul_const, integral_weight_deriv_neg hu0 hT]
  have hC : ‖∫ x in (0 : ℝ)..T, ((-u0 / (u0 + x) ^ 2 : ℝ) : ℂ) * (cexp (ξ * x * I) / (ξ * I))‖ ≤
      (1 - u0 / (u0 + T)) * (1 / |ξ|) := by
    rw [← hg]
    refine intervalIntegral.norm_integral_le_of_norm_le hT
      (Filter.Eventually.of_forall fun x hx => ?_) ?_
    · rw [norm_mul, hExpQuotientNorm, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
        abs_of_pos hu0, abs_of_nonneg (sq_nonneg _)]
    · exact ((continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        fun x hx => pow_ne_zero 2 (hpos x hx).ne').mul continuousOn_const).intervalIntegrable
  have h1 : ‖((u0 / (u0 + T) : ℝ) : ℂ)‖ = u0 / (u0 + T) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hu0.le (by linarith))]
  have h0 : ‖((u0 / (u0 + 0) : ℝ) : ℂ)‖ = 1 := by
    rw [add_zero, div_self hu0.ne', ofReal_one, norm_one]
  show ‖∫ x in (0 : ℝ)..T, ((u0 / (u0 + x) : ℝ) : ℂ) * cexp (ξ * x * I)‖ ≤ _
  rw [hIntegrationByParts]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hC).trans (le_of_eq ?_))
  rw [norm_mul, norm_mul, hExpQuotientNorm, hExpQuotientNorm, h1, h0]
  ring

theorem continuous_weightTransform {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) :
    Continuous (weightTransform u0 T) := by
  have hc : Continuous fun u : ℝ => u0 / (u0 + max u 0) :=
    continuous_const.div (continuous_const.add (continuous_id.max continuous_const))
      fun u => (add_pos_of_pos_of_nonneg hu0 (le_max_right u 0)).ne'
  have heq : weightTransform u0 T =
      fun ξ : ℝ => ∫ u in (0 : ℝ)..T, ((u0 / (u0 + max u 0) : ℝ) : ℂ) * cexp (ξ * u * I) := by
    funext ξ
    show ∫ u in (0 : ℝ)..T, ((u0 / (u0 + u) : ℝ) : ℂ) * cexp (ξ * u * I) = _
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hT] at hu
    simp only [max_eq_left hu.1]
  have hf : Continuous fun p : ℝ × ℝ =>
      ((u0 / (u0 + max p.2 0) : ℝ) : ℂ) * cexp (p.1 * p.2 * I) :=
    (continuous_ofReal.comp (hc.comp continuous_snd)).mul (by fun_prop)
  rw [heq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (ξ u : ℝ) => ((u0 / (u0 + max u 0) : ℝ) : ℂ) * cexp (ξ * u * I)) hf 0 T

theorem lintegral_norm_weightTransform_sq_le {u0 T : ℝ} (hu0 : 0 < u0) (hT : 0 ≤ T) :
    ∫⁻ ξ : ℝ, ENNReal.ofReal (‖weightTransform u0 T ξ‖ ^ 2) ≤ ENNReal.ofReal (8 * logScaleBound u0 T) := by
  rcases hT.eq_or_lt with rfl | hT'
  · simp [weightTransform, truncFourier]
  obtain ⟨B, hBDef⟩ : ∃ B, B = logScaleBound u0 T := ⟨_, rfl⟩
  rw [← hBDef]
  have hB : 0 < B := by
    rw [hBDef]
    exact mul_pos hu0 (Real.log_pos (by have := div_pos hT' hu0; linarith))
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 2 / B := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact div_pos two_pos hB
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, ∀ x, k x = if x ≤ a then B ^ 2 else 4 * x ^ (-2 : ℝ) :=
    ⟨_, fun _ => rfl⟩
  have hKMeasurable : Measurable k := by
    rw [show k = fun x => if x ≤ a then B ^ 2 else 4 * x ^ (-2 : ℝ) from funext hk]
    exact Measurable.ite measurableSet_Iic measurable_const
      ((measurable_id.pow_const _).const_mul _)
  have hNormSqLeK : ∀ ξ : ℝ, ‖weightTransform u0 T ξ‖ ^ 2 ≤ k |ξ| := fun ξ => by
    rw [hk]
    by_cases h : |ξ| ≤ a
    · rw [ite_eq_left h]
      exact pow_le_pow_left₀ (norm_nonneg _) (hBDef ▸ norm_weightTransform_le_mass hu0 hT ξ) 2
    · rw [ite_eq_right h]
      rw [not_le] at h
      have hξ : ξ ≠ 0 := by
        rintro rfl
        rw [abs_zero] at h
        linarith
      have habs : 0 < |ξ| := abs_pos.mpr hξ
      calc ‖weightTransform u0 T ξ‖ ^ 2 ≤ (2 / |ξ|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_weightTransform_le_two_div_abs hu0 hT hξ) 2
        _ = 4 * |ξ| ^ (-2 : ℝ) := by
            rw [Real.rpow_neg habs.le, Real.rpow_two]
            ring
  have hint : Integrable (fun x : ℝ => 4 * x ^ (-2 : ℝ)) (volume.restrict (Set.Ioi a)) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by norm_num) ha0) 4
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] fun x : ℝ => 4 * x ^ (-2 : ℝ) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (by norm_num) (Real.rpow_nonneg (ha0.trans hx).le _)
  have hTailIntegral2 : ∫ x in Set.Ioi a, 4 * x ^ (-2 : ℝ) = 4 / a := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha0]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]
  have hTailIntegral : ∫⁻ x in Set.Ioi a, ENNReal.ofReal (4 * x ^ (-2 : ℝ)) = ENNReal.ofReal (4 / a) := by
    rw [← hTailIntegral2]
    exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
  have hIndicatorMeasurable : Measurable ((Set.Ici (0 : ℝ)).indicator fun x => ENNReal.ofReal (k x)) :=
    hKMeasurable.ennreal_ofReal.indicator measurableSet_Ici
  calc ∫⁻ ξ, ENNReal.ofReal (‖weightTransform u0 T ξ‖ ^ 2)
      ≤ ∫⁻ ξ, ENNReal.ofReal (k |ξ|) :=
        lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal (hNormSqLeK ξ)
    _ ≤ ∫⁻ ξ, ((Set.Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (k x)) ξ +
          (Set.Ici (0 : ℝ)).indicator (fun x => ENNReal.ofReal (k x)) (-ξ)) := by
        refine lintegral_mono fun ξ => ?_
        by_cases h : 0 ≤ ξ
        · rw [abs_of_nonneg h, Set.indicator_of_mem (Set.mem_Ici.mpr h)]
          exact le_self_add
        · rw [not_le] at h
          rw [abs_of_neg h, Set.indicator_of_mem (Set.mem_Ici.mpr (neg_nonneg.mpr h.le))
            (fun x => ENNReal.ofReal (k x))]
          exact le_add_self
    _ = 2 * ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (k x) := by
        rw [lintegral_add_left hIndicatorMeasurable,
          lintegral_neg_eq_self ((Set.Ici (0 : ℝ)).indicator fun x => ENNReal.ofReal (k x)),
          lintegral_indicator measurableSet_Ici, two_mul]
    _ ≤ 2 * ((∫⁻ _ in Set.Icc 0 a, ENNReal.ofReal (B ^ 2)) +
          ∫⁻ x in Set.Ioi a, ENNReal.ofReal (4 * x ^ (-2 : ℝ))) := by
        gcongr
        refine (lintegral_mono_set (s := Set.Ici (0 : ℝ)) (t := Set.Icc 0 a ∪ Set.Ioi a)
          fun x hx => ?_).trans
          ((lintegral_union_le _ _ _).trans (add_le_add
            (setLIntegral_mono' measurableSet_Icc fun x hx => ?_)
            (setLIntegral_mono' measurableSet_Ioi fun x hx => ?_)))
        · rcases le_or_gt x a with h | h
          · exact Set.mem_union_left _ ⟨Set.mem_Ici.mp hx, h⟩
          · exact Set.mem_union_right _ h
        · rw [hk, ite_eq_left hx.2]
        · rw [hk, ite_eq_right (not_le.mpr hx)]
    _ = ENNReal.ofReal (8 * B) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, hTailIntegral,
          ← ENNReal.ofReal_mul (sq_nonneg B),
          ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg B) ha0.le) (div_nonneg (by norm_num) ha0.le),
          show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        rw [ha]
        field_simp
        ring

end ZetaTheory.SpectralPositivity
