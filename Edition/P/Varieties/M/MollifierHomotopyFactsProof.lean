/- Reading edition
Combines the ∂̄ identities and convolution estimates with compact support indicators from
valuation comparison to prove the mollifier and homotopy operator facts.
-/

import P.Varieties.F.FormModelAxiomsAndEstimates
import P.Varieties.M.MollifierHomotopyFormula

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel

theorem mollifierHomotopyFacts_of_laws : DelBarIdentities → ConvolutionEstimates → MollifierHomotopyFacts := by
  intro hD hA
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨κ, h1, h2, h3, h4, h5⟩ := integralEstimate.exists_smooth_bump_circle_invariant n
    exact ⟨κ, ⟨isCompact_closedBall _ _, h1, h2⟩, h3, h4, h5⟩
  intro n V _ _ _ G κ hκ
  haveI : CompleteSpace V := FiniteDimensional.complete ℂ V
  have hKappaCont : Continuous κ := hκ.test.2.1.continuous
  have hKappaSupp : ∀ y ∉ closedBall (0 : Fin n → ℂ) 1, κ y = 0 := hκ.test.2.2
  have ev : ∀ z, κ (-z) = κ z := fun z => by
    have h := hκ.circleInvariant (-1) z (by simp)
    rwa [neg_one_smul] at h
  obtain ⟨Φ, hΦ⟩ := integralEstimate.exists_wirtinger_combination_map G.a G.b
  obtain ⟨ι, hι⟩ := integralEstimate.exists_real_restriction_clm G.i
  obtain ⟨B, hB⟩ := integralEstimate.exists_real_bilinear_of_sesq G.q
  have hd : ∀ (f : E n → V) (y : E n), G.fullOperator f y = Φ (fderiv ℝ f y) := fun f y => (hΦ (fderiv ℝ f y)).symm
  refine ⟨‖ι‖, fun ε hε K f hf => ?_⟩
  have hh : ∀ g : E n → V, Continuous g →
      G.hom κ ε g = fun y => ∫ p, (κ p.1 • -ι p.1) (g (y - p.2 • p.1)) ∂integralEstimate.radialProdMeasure n ε := by
    intro g hg
    funext y
    rw [← integralEstimate.neg_integral_interval_eq_integral_prod hKappaCont hKappaSupp hε.le ι hg y]
    simp only [FormFiberModel.hom, hι]
  have hfc : Continuous f := hf.2.1.continuous
  have m1 : Measurable fun z : E n => ε • z := (continuous_const_smul ε).measurable
  have hSmulMeas : Measurable fun p : E n × ℝ => p.2 • p.1 := (continuous_snd.smul continuous_fst).measurable
  have A1 := hA n V V (E n) volume (fun z => ε • z) K f m1 hf
  have A2 := hA n V V (E n × ℝ) (integralEstimate.radialProdMeasure n ε) (fun p => p.2 • p.1) K f hSmulMeas hf
  have ci : Continuous fun p : E n × ℝ => -ι p.1 := (ι.continuous.comp continuous_fst).neg
  obtain ⟨t1, d1⟩ := A1.2 (fun z => κ z • ContinuousLinearMap.id ℝ V) ε
    (integralEstimate.integrable_bump_smul hKappaCont hKappaSupp (g := fun _ => ContinuousLinearMap.id ℝ V) continuous_const)
    (Eventually.of_forall fun z h => integralEstimate.hNormLe20 hKappaSupp hε.le le_rfl h)
  obtain ⟨t2, d2⟩ := A2.2 (fun p => κ p.1 • -ι p.1) ε (integralEstimate.integrable_kernel_smul_prod hKappaCont hKappaSupp ε ci) (integralEstimate.ae_norm_smul_le_of_support hKappaSupp ε fun p => -ι p.1)
  have hMollSmooth : IsTestFunction (cthickening ε K) (mollify2 κ ε f) := t1
  have hFderivMoll : ∀ y X, fderiv ℝ (mollify2 κ ε f) y X = ∫ z, κ z • fderiv ℝ f (y - ε • z) X := d1
  have hSmoothG : IsTestFunction K (G.fullOperator f) := by
    refine ⟨hf.1, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
    · have h := hD n V G f y hf.2.1.contDiffAt
      exact h.1.add h.2.1
    · have h : f =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hf.1.isClosed.isOpen_compl.mem_nhds hy] with w hw using hf.2.2 w hw
      rw [hd, h.fderiv_eq]
      simp
  have hHomotopy : ∀ w X, ι X (Φ (fderiv ℝ f w)) + Φ (ι X ∘L fderiv ℝ f w) = fderiv ℝ f w X := by
    intro w X
    obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hD n V G f w hf.2.1.contDiffAt
    have h1 : (fun z => G.i X (f z)) = ι X ∘ f := funext fun z => (hι X (f z)).symm
    have h2 := ((ι X).hasFDerivAt.comp w (hf.2.1.differentiable (by simp) w).hasFDerivAt).fderiv
    have h3 := h X
    rw [hd, hd, h1, h2, ← hι] at h3
    exact h3
  refine ⟨hMollSmooth, by rw [hh f hfc]; exact t2, ?_, ?_, hSmoothG, ?_, ?_, fun K' f' c hf' => ⟨?_, ?_, ?_⟩⟩
  · have hKappaInt : Integrable κ := hKappaCont.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 1) hKappaSupp)
    have h := A1.1 κ (mollify2 κ ε f) hKappaInt hκ.nonneg hMollSmooth.2.1.continuous
      fun y => integralEstimate.norm_kernel_integral_le hκ.nonneg fun z => f (y - ε • z)
    rwa [hκ.mass, one_mul] at h
  · have h := A2.1 (fun p => κ p.1 • ‖ι‖) _ (integralEstimate.integrable_kernel_smul_prod hKappaCont hKappaSupp ε (g := fun _ => ‖ι‖) continuous_const)
      (fun p => mul_nonneg (hκ.nonneg p.1) (norm_nonneg ι)) t2.2.1.continuous
      fun y => integralEstimate.norm_integral_prod_le hKappaCont hKappaSupp hκ.nonneg ε ι hfc y
    rw [integralEstimate.integral_kernel_const hKappaCont hKappaSupp hκ.mass hε.le] at h
    rw [hh f hfc]
    exact h
  · funext y
    rw [hd, integralEstimate.map_integral_fderiv_mollify hKappaCont hKappaSupp ε Φ hf.2.1 y (hFderivMoll y)]
    simp only [mollify2, hd]
  · funext y
    rw [hh f hfc, hh _ hSmoothG.2.1.continuous, Pi.add_apply, Pi.sub_apply]
    simp only [hd]
    exact integralEstimate.mollifier_homotopy_formula hKappaCont hKappaSupp hκ.mass hε.le ι Φ hf.2.1 hHomotopy y (d2 y)
  · have hf4 : Continuous f' := hf'.2.1.continuous
    funext y
    have hRelC := integralEstimate.integrable_bump_smul hKappaCont hKappaSupp (g := fun z => c • f (y - ε • z)) (by fun_prop)
    have hRelF2 := integralEstimate.integrable_bump_smul hKappaCont hKappaSupp (g := fun z => f' (y - ε • z)) (by fun_prop)
    simp only [mollify2, Pi.add_apply, Pi.smul_apply, smul_add]
    rw [integral_add hRelC hRelF2, ← integral_smul]
    simp only [smul_comm c (κ _)]
  · have hf4 : Continuous f' := hf'.2.1.continuous
    have hc : Continuous (c • f) := hfc.const_smul c
    rw [hh _ (hc.add hf4), hh f hfc, hh f' hf4]
    funext y
    have hRelC := integralEstimate.integrable_homotopy_integrand hKappaCont hKappaSupp ε ι hc y
    have hRelF2 := integralEstimate.integrable_homotopy_integrand hKappaCont hKappaSupp ε ι hf4 y
    have e : ∀ (p : E n × ℝ) (v : V), (κ p.1 • -ι p.1) (c • v) = c • (κ p.1 • -ι p.1) v := by
      intro p v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, hι, map_smul, smul_neg,
        smul_comm c (κ _)]
    simp only [Pi.add_apply, map_add]
    rw [integral_add hRelC hRelF2]
    simp only [Pi.smul_apply, e, integral_smul]
  · simp only [mollify2, ← hB]
    exact integralEstimate.mollifier_self_adjoint hKappaCont hKappaSupp ev ε B hf.1 hf'.1 hfc hf'.2.1.continuous hf.2.2 hf'.2.2

end ProjectiveVarieties2.OperatorModel
