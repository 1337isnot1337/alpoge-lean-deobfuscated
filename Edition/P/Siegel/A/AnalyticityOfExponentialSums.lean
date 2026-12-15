/- Reading edition
Proves that sums of coefficients times exponentials of linear functionals are analytic
with termwise derivative, by building explicit multilinear power series terms and bounding
them with exponential estimates.
-/

import Mathlib
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false

namespace Siegel2.AnalyticUniformization

open scoped NNReal ENNReal

section Estimates27

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}

private noncomputable def expTermMultilinear (a : ℂ) (ℓ : E →L[ℂ] ℂ) (k : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => E) ℂ :=
  (a / k.factorial) • (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
    fun _ => ℓ

private theorem expTermMultilinear_apply_diag (a : ℂ) (ℓ : E →L[ℂ] ℂ) (k : ℕ) (y : E) :
    expTermMultilinear a ℓ k (fun _ => y) = a * ℓ y ^ k / k.factorial := by
  simp [expTermMultilinear, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const,
    List.prod_replicate]
  ring

private theorem norm_expTermMultilinear_le (a : ℂ) (ℓ : E →L[ℂ] ℂ) (k : ℕ) :
    ‖expTermMultilinear a ℓ k‖ ≤ ‖a‖ * ‖ℓ‖ ^ k / k.factorial := by
  have hPiAlgebraNormLeOne : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ ≤ 1 := by
    simp
  calc ‖expTermMultilinear a ℓ k‖
      ≤ ‖a / k.factorial‖ * ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
          fun _ => ℓ‖ := norm_smul_le _ _
    _ ≤ ‖a / k.factorial‖ * (‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ‖ * ∏ _i : Fin k, ‖ℓ‖) := by
        gcongr
        exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖a / k.factorial‖ * (1 * ∏ _i : Fin k, ‖ℓ‖) := by gcongr
    _ = ‖a‖ * ‖ℓ‖ ^ k / k.factorial := by
        simp [Finset.prod_const]
        ring

private theorem pow_div_factorial_le_exp2 {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) (k : ℕ) :
    x ^ k / k.factorial ≤ Real.exp (r * x) / r ^ k := by
  have h := Real.pow_div_factorial_le_exp (r * x) (by positivity) k
  rw [mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  calc x ^ k / k.factorial * r ^ k = r ^ k * x ^ k / k.factorial := by ring
    _ ≤ Real.exp (r * x) := h

variable (c : ι → ℂ) (ℓ : ι → E →L[ℂ] ℂ) {r : ℝ}

private theorem summable_expTermMultilinear (hr : 0 < r)
    (hs : Summable fun n => ‖c n‖ * Real.exp (r * ‖ℓ n‖)) (k : ℕ) :
    Summable fun n => expTermMultilinear (c n) (ℓ n) k := by
  refine Summable.of_norm_bounded (g := fun n => ‖c n‖ * Real.exp (r * ‖ℓ n‖) / r ^ k)
    (hs.div_const (r ^ k)) fun n => ?_
  refine (norm_expTermMultilinear_le _ _ _).trans ?_
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp2 (norm_nonneg (ℓ n)) hr k)
    (norm_nonneg _)

private theorem hasSum_expSeries_on_ball (hr : 0 < r)
    (hs : Summable fun n => ‖c n‖ * Real.exp (r * ‖ℓ n‖)) {y : E} (hy : ‖y‖ < r) :
    HasSum (fun k => (∑' n, expTermMultilinear (c n) (ℓ n) k) fun _ => y)
      (∑' n, c n * Complex.exp (ℓ n y)) := by
  set G : ℕ × ι → ℂ := fun q => c q.2 * ℓ q.2 y ^ q.1 / q.1.factorial with hG
  have hExpSeriesHasSum : ∀ n, HasSum (fun k => ‖c n‖ * ‖ℓ n y‖ ^ k / k.factorial)
      (‖c n‖ * Real.exp ‖ℓ n y‖) := fun n => by
    have h := (NormedSpace.expSeries_div_hasSum_exp ‖ℓ n y‖).mul_left ‖c n‖
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [mul_div_assoc] using h
  have hbound : ∀ n, ‖c n‖ * Real.exp ‖ℓ n y‖ ≤ ‖c n‖ * Real.exp (r * ‖ℓ n‖) := fun n => by
    gcongr
    calc ‖ℓ n y‖ ≤ ‖ℓ n‖ * ‖y‖ := (ℓ n).le_opNorm y
      _ ≤ ‖ℓ n‖ * r := by gcongr
      _ = r * ‖ℓ n‖ := mul_comm _ _
  have hDoubleSeriesSummable : Summable fun q : ι × ℕ => ‖c q.1‖ * ‖ℓ q.1 y‖ ^ q.2 / q.2.factorial := by
    rw [summable_prod_of_nonneg (fun q => by positivity)]
    refine ⟨fun n => (hExpSeriesHasSum n).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun k => by positivity) (fun n => ?_) hs
    rw [(hExpSeriesHasSum n).tsum_eq]
    exact hbound n
  have hsum : Summable G := by
    refine Summable.of_norm_bounded
      (g := fun q : ℕ × ι => ‖c q.2‖ * ‖ℓ q.2 y‖ ^ q.1 / q.1.factorial) hDoubleSeriesSummable.prod_symm
      fun q => le_of_eq ?_
    simp [hG, norm_pow]
  have hcol : ∀ k, HasSum (fun n => G (k, n)) ((∑' n, expTermMultilinear (c n) (ℓ n) k) fun _ => y) := by
    intro k
    have h := ((summable_expTermMultilinear c ℓ hr hs k).hasSum).mapL
      (ContinuousMultilinearMap.apply ℂ (fun _ : Fin k => E) ℂ fun _ => y)
    simpa [hG, expTermMultilinear_apply_diag] using h
  have hRowSum : ∀ n, HasSum (fun k => (G ∘ Equiv.prodComm ι ℕ) (n, k)) (c n * Complex.exp (ℓ n y)) := by
    intro n
    have h := (NormedSpace.expSeries_div_hasSum_exp (ℓ n y)).mul_left (c n)
    rw [← Complex.exp_eq_exp_ℂ] at h
    simpa [hG, mul_div_assoc] using h
  have hswap : HasSum (G ∘ Equiv.prodComm ι ℕ) (∑' q, G q) :=
    (Equiv.hasSum_iff (Equiv.prodComm ι ℕ)).mpr hsum.hasSum
  rw [(hswap.prod_fiberwise hRowSum).tsum_eq]
  exact hsum.hasSum.prod_fiberwise hcol

private theorem hasFPowerSeriesOnBall_expSum (hr : 0 < r)
    (hs : Summable fun n => ‖c n‖ * Real.exp (r * ‖ℓ n‖)) :
    HasFPowerSeriesOnBall (fun y => ∑' n, c n * Complex.exp (ℓ n y))
      (fun k => ∑' n, expTermMultilinear (c n) (ℓ n) k) 0 (ENNReal.ofReal r) where
  r_le := by
    rw [ENNReal.ofReal]
    refine FormalMultilinearSeries.le_radius_of_bound _ (∑' n, ‖c n‖ * Real.exp (r * ‖ℓ n‖))
      fun k => ?_
    have h : ‖∑' n, expTermMultilinear (c n) (ℓ n) k‖ ≤
        (∑' n, ‖c n‖ * Real.exp (r * ‖ℓ n‖)) / r ^ k := by
      refine tsum_of_norm_bounded (hs.hasSum.div_const (r ^ k)) fun n => ?_
      refine (norm_expTermMultilinear_le _ _ _).trans ?_
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp2 (norm_nonneg (ℓ n)) hr k)
        (norm_nonneg _)
    have hrk : 0 < r ^ k := by positivity
    calc ‖∑' n, expTermMultilinear (c n) (ℓ n) k‖ * ((r.toNNReal : ℝ) ^ k)
        = ‖∑' n, expTermMultilinear (c n) (ℓ n) k‖ * r ^ k := by rw [Real.coe_toNNReal _ hr.le]
      _ ≤ (∑' n, ‖c n‖ * Real.exp (r * ‖ℓ n‖)) / r ^ k * r ^ k := by gcongr
      _ = ∑' n, ‖c n‖ * Real.exp (r * ‖ℓ n‖) := div_mul_cancel₀ _ hrk.ne'
  r_pos := ENNReal.ofReal_pos.mpr hr
  hasSum := by
    intro y hy
    rw [Metric.eball_ofReal, mem_ball_zero_iff] at hy
    simpa using hasSum_expSeries_on_ball c ℓ hr hs hy

end Estimates27

theorem exp_series_analyticity_proof : ExpSeriesAnalyticity := by
  intro E _ _ ι c ℓ v r hr hs
  set a : ι → ℂ := fun n => c n * Complex.exp (ℓ n v) with ha
  have hsa : Summable fun n => ‖a n‖ * Real.exp (r * ‖ℓ n‖) := by
    refine hs.congr fun n => ?_
    simp [ha, Complex.norm_exp, Real.exp_add, mul_assoc]
  have hps := hasFPowerSeriesOnBall_expSum a ℓ hr hsa
  have hF : (fun y => ∑' n, c n * Complex.exp (ℓ n y)) =
      (fun y => ∑' n, a n * Complex.exp (ℓ n y)) ∘ fun y => y - v := by
    funext y
    simp only [Function.comp_apply, ha, map_sub, Complex.exp_sub, mul_assoc]
    congr 1
    funext n
    rw [mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  have hPowerSeries : HasFPowerSeriesOnBall (fun y => ∑' n, c n * Complex.exp (ℓ n y))
      (fun k => ∑' n, expTermMultilinear (a n) (ℓ n) k) v (ENNReal.ofReal r) := by
    have h := hps.comp_sub v
    rw [zero_add] at h
    rw [hF]
    exact h
  refine ⟨hPowerSeries.analyticAt, fun z => ?_⟩
  rw [hPowerSeries.hasFPowerSeriesAt.hasFDerivAt.fderiv, continuousMultilinearCurryFin1_apply]
  have hSnocConst : (Fin.snoc (0 : Fin 0 → E) z : Fin 1 → E) = fun _ => z := by
    funext i
    fin_cases i
    rfl
  rw [hSnocConst]
  have h := ((summable_expTermMultilinear a ℓ hr hsa 1).hasSum).mapL
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin 1 => E) ℂ fun _ => z)
  convert h using 1
  · funext n
    simp [expTermMultilinear_apply_diag, ha]
    ring
  · rfl

end Siegel2.AnalyticUniformization
