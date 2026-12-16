/- Reading edition
Shows analytic functions of e(a + L x + κ·E) are modelled, either when the imaginary part
exceeds log²T or when κ vanishes and the q-parameter stays bounded by one half.
-/

import Mathlib
import P.AdditionalResults.H.HeckeIncidenceCountingFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.GL.QExpansion2

noncomputable section

open Filter Topology ModularFiniteness.F

theorem expTwoPiI_add (a b : ℂ) : hIdem4 (a + b) = hIdem4 a * hIdem4 b := by
  unfold hIdem4
  rw [mul_add, Complex.exp_add]

theorem expTwoPiI_zero : hIdem4 0 = 1 := by
  simp [hIdem4]

theorem norm_expTwoPiI2 (w : ℂ) : ‖hIdem4 w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  unfold hIdem4
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem analyticAt_linear_tail {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (w0 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => L w.2.2) w0 := by
  have h := ((LinearMap.toContinuousLinearMap L).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt w0
  exact h

theorem analyticAt_expTwoPiI_linear_tail {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (w0 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => hIdem4 (L w.2.2)) w0 := by
  show AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) w0
  exact (analyticAt_const.mul (analyticAt_linear_tail L w0)).cexp'

theorem analyticAt_lam_coord {r p N : ℕ} (i : Fin r)
    (w0 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.1 i) w0 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ)))).analyticAt w0
  exact h

theorem analyticAt_characterValues {r p N : ℕ} (i : Fin p)
    (w0 : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.1 i) w0 := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt w0
  exact h

theorem neg_two_pi_mul_le_mul_neg (y a l b K C : ℝ) (hK : 0 ≤ K) (hl : l ≤ K)
    (hy : 1 + |C| + 2 * Real.pi * K ≤ y) (h : y ^ 2 < a + l + b) :
    -(2 * Real.pi * (a + b)) ≤ y * -C := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have hy1 : 1 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have h1 : y * (1 + |C| + 2 * Real.pi * K) ≤ y * y := mul_le_mul_of_nonneg_left hy hy0
  have h2 : 2 * Real.pi * K ≤ y * (2 * Real.pi * K) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) hK) hy1
  have h3 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hy0
  have h4 : y * y ≤ 2 * Real.pi * (y * y) := le_mul_of_one_le_left (mul_self_nonneg y) (by linarith)
  have h5 : 2 * Real.pi * (y * y - K) ≤ 2 * Real.pi * (a + b) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

def singleCharacterTower {ℓ : ℕ} (zeta7 : ℕ → ℂ) (κ' : Fin ℓ → ℚ) : PointFamilyParameters ℓ where
  r := 0
  p := 1
  lam := fun _ _ => 0
  c := fun m _ => hIdem4 (zeta7 m)
  κ := fun _ => κ'
  neZero3 := fun _ _ => Complex.exp_ne_zero _
  tendsto2 := tendsto_const_nhds

def shiftedParamTower {ℓ : ℕ} (q0 : ℕ → ℂ) (qs : ℂ) (h : Tendsto q0 PointCountHypotheses (𝓝 qs)) : PointFamilyParameters ℓ where
  r := 1
  p := 0
  lam := fun m _ => q0 m - qs
  c := fun _ _ => 1
  κ := fun _ _ => 0
  neZero3 := fun _ _ => one_ne_zero
  tendsto2 := tendsto_pi_nhds.mpr fun _ => by simpa using h.sub_const qs

theorem isModelled_analytic_of_large_im {N ℓ : ℕ} (T : ℕ → ℝ) (hT : baseMultiplicity T) (S : SetSequence N ℓ) (hB : Base T S)
    (zeta7 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hI : On2 S (fun m x => BoxInputIndex T m < (zeta7 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) :
    isModelledFunction T S (fun m x => φ (hIdem4 (zeta7 m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i))) := by
  refine ⟨singleCharacterTower zeta7 κ', (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
    φ (w.2.1 0 * hIdem4 (L w.2.2))), ?_, ?_⟩
  · intro C
    obtain ⟨η, hη, hEtaSpec⟩ := hB
    have hLogTendsto : Tendsto (fun m => Real.log (T m)) PointCountHypotheses atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [hEtaSpec, hI,
      hLogTendsto.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m hBoundEv hIm hErrLe14
    intro x hx
    have hOneLeTm : 1 ≤ T m := hT.2 m
    have hTPos : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hTPos.le _)]
    intro j
    simp only [PointFamilyParameters.nu2, singleCharacterTower]
    rw [← expTwoPiI_add, norm_expTwoPiI2, Real.rpow_def_of_pos hTPos, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (hBoundEv x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeTm (by linarith))
    have hImLe : (L x.1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1).im ≤ |(L x.1).im| := le_abs_self _
        _ ≤ ‖L x.1‖ := Complex.abs_im_le_norm _
        _ = ‖(LinearMap.toContinuousLinearMap L) x.1‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have hImX := hIm x hx
    rw [Complex.add_im, Complex.add_im] at hImX
    unfold BoxInputIndex at hImX
    exact neg_two_pi_mul_le_mul_neg _ _ _ _ _ _ (norm_nonneg _) hImLe hErrLe14 hImX
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
          w.2.1 0 * hIdem4 (L w.2.2)) 0 = 0 := by simp
      exact AnalyticAt.comp_of_eq (hφ 0 (Metric.mem_ball_self one_pos))
        ((analyticAt_characterValues 0 0).mul (analyticAt_expTwoPiI_linear_tail L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [PointFamilyParameters.arg, PointFamilyParameters.nu2, singleCharacterTower, one_mul]
      rw [expTwoPiI_add, expTwoPiI_add]
      ring_nf

theorem isModelled_analytic_of_small_q {N ℓ : ℕ} (T : ℕ → ℝ) (hT : baseMultiplicity T) (S : SetSequence N ℓ)
    (zeta7 : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hq : ∀ᶠ m in PointCountHypotheses, ‖hIdem4 (zeta7 m)‖ ≤ 1 / 2) :
    isModelledFunction T S (fun m x => φ (hIdem4 (zeta7 m + L x.1 +
      ∑ i, (((0 : Fin ℓ → ℚ) i : ℚ) : ℂ) * x.2 i))) := by
  have hEventuallyBall : ∀ᶠ m in PointCountHypotheses, hIdem4 (zeta7 m) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hq] with m hm
    simpa using hm
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => hIdem4 (zeta7 m)) (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr hEventuallyBall))
  have ht : Tendsto (fun m => hIdem4 (zeta7 m)) PointCountHypotheses (𝓝 qs) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have hqsMem : qs ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall] at hqs
    rw [Metric.mem_ball]
    linarith
  refine ⟨shiftedParamTower (fun m => hIdem4 (zeta7 m)) qs ht, (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
    φ ((qs + w.1 0) * hIdem4 (L w.2.2))), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have hTPos : 0 < T m := by linarith [hT.2 m]
    show ‖(shiftedParamTower (fun m => hIdem4 (zeta7 m)) qs ht).nu2 m x.2‖ ≤ T m ^ (-C)
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hTPos.le _)]
    intro j
    exact j.elim0
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
          (qs + w.1 0) * hIdem4 (L w.2.2)) 0 = qs := by simp [expTwoPiI_zero]
      exact AnalyticAt.comp_of_eq (hφ qs hqsMem)
        ((analyticAt_const.add (analyticAt_lam_coord 0 0)).mul (analyticAt_expTwoPiI_linear_tail L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [PointFamilyParameters.arg, shiftedParamTower, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, add_sub_cancel]
      rw [expTwoPiI_add]

end

end ModularFiniteness.GL.QExpansion2

namespace ModularFiniteness.GL

open ModularFiniteness.F

theorem qExpansionModelled_holds : ModularFiniteness.GL.qExpansionModelled := by
  intro N ℓ T hT S hB zeta7 L κ' φ hφ h
  rcases h with ⟨hκ, hq⟩ | hI
  · subst hκ
    exact QExpansion2.isModelled_analytic_of_small_q T hT S zeta7 L φ hφ hq
  · exact QExpansion2.isModelled_analytic_of_large_im T hT S hB zeta7 L κ' φ hφ hI

end ModularFiniteness.GL
