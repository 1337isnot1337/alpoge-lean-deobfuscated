/- Reading edition
Proves holomorphy of j and Δ on the upper half plane, their SL2(ℤ) transformation laws,
exponential decay of Δ, analyticity of 1/j at the cusp, and surjectivity of j.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.M.ModularConstructionOfLegendrePeriods

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.J.JAnalyticFacts

open UpperHalfPlane ModularForm Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem differentiableOn_E4 : DifferentiableOn ℂ (fun z => E₄ (ofComplex z)) upperHalf :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo E₄)

theorem differentiableOn_discriminant : DifferentiableOn ℂ (fun z => discriminant (ofComplex z)) upperHalf :=
  UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo CuspForm.discriminant)

theorem differentiableOn_jComplex : DifferentiableOn ℂ jComplex upperHalf :=
  (differentiableOn_E4.pow 3).div differentiableOn_discriminant (fun _ _ => discriminant_ne_zero _)

theorem j_invariant_and_discriminant_transform (γ : SL(2, ℤ)) (τ : ℍ) : jScaled (γ • τ) = jScaled τ ∧
    discriminant (γ • τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ 12 * discriminant τ := by
  have hd : denom (γ : GL (Fin 2) ℝ) τ = (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) := by simp [denom]
  have hE : E₄ (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (4 : ℤ) * E₄ τ :=
    SlashInvariantForm.slash_action_eqn'' E₄ (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hD : discriminant (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * discriminant τ :=
    SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (MonoidHom.mem_range.mpr ⟨γ, rfl⟩) τ
  have hDenomNeZero : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  simp only [zpow_ofNat] at hE hD
  refine ⟨?_, ?_⟩
  · unfold jScaled
    rw [hE, hD]
    field_simp
  · rw [hD, hd]

theorem exists_discriminant_exp_bound (minIm : ℝ) (hy0 : 0 < minIm) : ∃ C : ℝ, ∀ τ : ℍ, minIm ≤ τ.im →
    ‖discriminant τ‖ ≤ C * Real.exp (-2 * Real.pi * τ.im) := by
  set F := UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) with hFDef
  have hFDiffOn : DifferentiableOn ℂ F (ball 0 1) := fun q hq =>
    (ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt
  have hF0 : F 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  set r := Real.exp (-2 * Real.pi * minIm) with hr
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (show -2 * Real.pi * minIm < 0 by nlinarith [Real.pi_pos])
    rwa [Real.exp_zero] at h
  have hg : ContinuousOn (dslope F 0) (closedBall 0 r) :=
    (continuousOn_dslope (closedBall_mem_nhds (0 : ℂ) (Real.exp_pos _))).mpr
      ⟨hFDiffOn.continuousOn.mono (closedBall_subset_ball hr1),
        ModularFormClass.differentiableAt_cuspFunction CuspForm.discriminant one_pos
          one_mem_strictPeriods_SL (by simp)⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hg
  refine ⟨M, fun τ hτ => ?_⟩
  set q := Function.Periodic.qParam 1 (τ : ℂ) with hqDef2
  have hq : ‖q‖ = Real.exp (-2 * Real.pi * τ.im) := by
    rw [hqDef2, Function.Periodic.norm_qParam]
    simp
  have hqr : q ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, hq, hr, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have heq : discriminant τ = F q :=
    (SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
      one_ne_zero).symm
  have hFEqMulDslope : F q = q * dslope F 0 q := by
    have := sub_smul_dslope F 0 q
    simp only [sub_zero, hF0, smul_eq_mul] at this
    exact this.symm
  rw [heq, hFEqMulDslope, norm_mul, hq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ hqr) (Real.exp_pos _).le

def G (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 (⇑CuspForm.discriminant) q /
    UpperHalfPlane.cuspFunction 1 (⇑E₄) q ^ 3

theorem cusp_function_eq_G_of_ne_zero (q : ℂ) (hq : q ≠ 0) : ModularUnlikelyIntersections.P.discriminantRatioCuspFunction q = G q := by
  simp only [ModularUnlikelyIntersections.P.discriminantRatioCuspFunction, G, UpperHalfPlane.cuspFunction,
    Function.Periodic.cuspFunction_eq_of_nonzero _ _ hq, Function.comp_apply]
  rfl

theorem E4_cuspFunction_zero : UpperHalfPlane.cuspFunction 1 (⇑E₄) 0 = 1 := by
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)]
  exact CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.tendsto_E4_at_im_infty.limUnder_eq

theorem analytic_at_G_zero : AnalyticAt ℂ G 0 :=
  (ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL).div
    ((ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).pow 3)
    (by rw [E4_cuspFunction_zero]; norm_num)

theorem G_zero : G 0 = 0 := by
  simp only [G, E4_cuspFunction_zero, CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL, zero_div]

theorem cusp_function_zero : ModularUnlikelyIntersections.P.discriminantRatioCuspFunction 0 = 0 := by
  have h1 : ModularUnlikelyIntersections.P.discriminantRatioCuspFunction 0 = limUnder (𝓝[≠] (0 : ℂ)) ModularUnlikelyIntersections.P.discriminantRatioCuspFunction :=
    Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne _ _
  rw [h1]
  apply Tendsto.limUnder_eq
  have hG : Tendsto G (𝓝[≠] 0) (𝓝 0) := by
    have := analytic_at_G_zero.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
    rwa [G_zero] at this
  exact hG.congr' (eventually_nhdsWithin_of_forall fun q hq => (cusp_function_eq_G_of_ne_zero q hq).symm)

theorem inverseJ_cusp_eq_ratio : ModularUnlikelyIntersections.P.discriminantRatioCuspFunction = G := by
  funext q
  by_cases hq : q = 0
  · rw [hq, cusp_function_zero, G_zero]
  · exact cusp_function_eq_G_of_ne_zero q hq

theorem analyticAt_inverseJ_cusp : AnalyticAt ℂ ModularUnlikelyIntersections.P.discriminantRatioCuspFunction 0 := by
  rw [inverseJ_cusp_eq_ratio]
  exact analytic_at_G_zero

end

end ModularUnlikelyIntersections.J.JAnalyticFacts

namespace ModularUnlikelyIntersections.J.JAnalyticFacts

open UpperHalfPlane ModularForm Filter Topology Metric

noncomputable section

theorem E4_norm_ge_half_high : ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := by
  have h := CyclicIsogenyBounds.PeriodMethod.ModularPeriodConstruction.tendsto_E4_at_im_infty.eventually
    (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp h
  refine ⟨A, fun τ hτ => ?_⟩
  have h1 : dist (E₄ τ) 1 < 1 / 2 := hA τ hτ
  rw [Complex.dist_eq, ← norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (1 : ℂ) (E₄ τ)
  rw [norm_one] at h2
  linarith

theorem coordinateTail : ∃ minHeight C : ℝ, ∀ z : ℂ, minHeight ≤ z.im →
    jComplex z * ModularUnlikelyIntersections.P.discriminantRatioCuspFunction (expTwoPiI z) = 1 ∧ 2 * Real.pi * z.im - C ≤ Real.log ‖jComplex z‖ := by
  obtain ⟨A, hA⟩ := E4_norm_ge_half_high
  obtain ⟨C1, hC1⟩ := exists_discriminant_exp_bound 1 one_pos
  refine ⟨max A 1, Real.log (8 * C1), fun z hz => ?_⟩
  have hOneLeZIm : 1 ≤ z.im := le_trans (le_max_right _ _) hz
  have hzpos : 0 < z.im := by linarith
  set τ : ℍ := ⟨z, hzpos⟩ with hτ
  have hTauImEqZIm : τ.im = z.im := rfl
  have hFuncEqTau : jComplex z = jScaled τ := by
    unfold jComplex
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hzpos]
  have hE : (1 / 2 : ℝ) ≤ ‖E₄ τ‖ := hA τ (le_trans (le_max_left _ _) hz)
  have hE4NeZero : E₄ τ ≠ 0 := fun h => by
    rw [h, norm_zero] at hE
    norm_num at hE
  have hΔ : discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hq : expTwoPiI z = Function.Periodic.qParam 1 (τ : ℂ) := ModularUnlikelyIntersections.expTwoPiI_eq_qParam z
  have hh : ModularUnlikelyIntersections.P.discriminantRatioCuspFunction (expTwoPiI z) = discriminant τ / E₄ τ ^ 3 := by
    rw [hq, cusp_function_eq_G_of_ne_zero _ (Function.Periodic.qParam_ne_zero _), G,
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ one_mem_strictPeriods_SL
        one_ne_zero,
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hFuncEqTau, hh]
    unfold jScaled
    field_simp
  · rw [hFuncEqTau]
    have hD := hC1 τ (by rw [hTauImEqZIm]; exact hOneLeZIm)
    rw [hTauImEqZIm] at hD
    have hNormDiscPos : 0 < ‖discriminant τ‖ := norm_pos_iff.mpr hΔ
    have hExpNegPos := Real.exp_pos (-2 * Real.pi * z.im)
    have hC1Pos : 0 < C1 := by
      by_contra hc
      have hc' := not_lt.mp hc
      nlinarith
    have hOneEighthLeNormE4Cube : (1 / 8 : ℝ) ≤ ‖E₄ τ‖ ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hE 3
      norm_num at this ⊢
      linarith
    have hnj : ‖jScaled τ‖ = ‖E₄ τ‖ ^ 3 / ‖discriminant τ‖ := by
      unfold jScaled
      rw [norm_div, norm_pow]
    have hExpPos := Real.exp_pos (2 * Real.pi * z.im)
    have hExpDivLeNorm : Real.exp (2 * Real.pi * z.im) / (8 * C1) ≤ ‖jScaled τ‖ := by
      rw [hnj, div_le_div_iff₀ (by positivity) hNormDiscPos]
      have hm : Real.exp (2 * Real.pi * z.im) * Real.exp (-2 * Real.pi * z.im) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * z.im + -2 * Real.pi * z.im = 0 by ring,
          Real.exp_zero]
      calc Real.exp (2 * Real.pi * z.im) * ‖discriminant τ‖
          ≤ Real.exp (2 * Real.pi * z.im) * (C1 * Real.exp (-2 * Real.pi * z.im)) :=
            mul_le_mul_of_nonneg_left hD hExpPos.le
        _ = C1 := by rw [mul_left_comm, hm, mul_one]
        _ ≤ ‖E₄ τ‖ ^ 3 * (8 * C1) := by nlinarith
    have hLogLeLogNorm := Real.log_le_log (by positivity) hExpDivLeNorm
    rw [Real.log_div hExpPos.ne' (by positivity), Real.log_exp] at hLogLeLogNorm
    linarith

theorem surjectivity_of_jScaled : ModularUnlikelyIntersections.P.JSurjective := by
  intro c
  obtain ⟨τ, hτ⟩ := CyclicIsogenyBounds.PeriodMethod.modular_ratio_surjective c
  refine ⟨τ, ?_⟩
  unfold jScaled
  rw [hτ, mul_div_assoc, div_self (discriminant_ne_zero τ), mul_one]

end

end ModularUnlikelyIntersections.J.JAnalyticFacts

namespace ModularUnlikelyIntersections.J

theorem jInvariantProperties : ModularUnlikelyIntersections.P.JInvariantProperties :=
  ⟨⟨JAnalyticFacts.differentiableOn_jComplex, JAnalyticFacts.differentiableOn_discriminant⟩, JAnalyticFacts.j_invariant_and_discriminant_transform, JAnalyticFacts.exists_discriminant_exp_bound,
    JAnalyticFacts.analyticAt_inverseJ_cusp, JAnalyticFacts.cusp_function_zero, JAnalyticFacts.coordinateTail⟩

theorem jScaled_surjective : ModularUnlikelyIntersections.P.JSurjective := JAnalyticFacts.surjectivity_of_jScaled

end ModularUnlikelyIntersections.J
