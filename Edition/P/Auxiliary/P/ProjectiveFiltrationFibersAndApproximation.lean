/- Reading edition
Relates projective filtrations to their fibers, proves convergence of fiber Gram pairings,
and establishes approximation by generated filtrations with degree control and lower
semicontinuity.
-/

module

public import P.Auxiliary.P.ProjectiveFiltrationDegreeAndEvaluation
import P.Auxiliary.A.ApproximationByGeneratedFiltrations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

private theorem tendsto_pairing_eval_cofinite (ξ η : ProjectiveFiltration Λ M) :
    Tendsto (fun s => pairing2 (ξ.eval2 s) (η.eval2 s)) cofinite (𝓝 (pairing2 ξ η)) :=
  Filtration2.tendsto_gram_map (L' := M.Sub Unit) (l := cofinite) ApproximableFamily.ev ApproximableFamily.val_apply2 ApproximableFamily.top_apply2
    (fun x y => ApproximableFamily.tendsto_val_inf_apply x y) ξ η

namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M) (f : ℕ)
theorem genericFiber_generatedFiltration (s : OnePoint K) : (c.generatedFiltration Λ f).eval2 s = c.eval2 (point2 (Λ.exists_root_of_pow_eq f s)) := rfl
theorem gram_generatedFiltration : pairing2 (c.generatedFiltration Λ f) (c'.generatedFiltration Λ f) = c.genericInner c' :=
  tendsto_nhds_unique (tendsto_pairing_eval_cofinite _ _)
    ((c.tendsto_fiber_gram_generic_inner c').comp (Function.LeftInverse.injective (Λ.up_down2 f)).tendsto_cofinite)
theorem localPairing_generatedFiltration (s : OnePoint K) (z : M.F) :
    ProjectiveFiltration.localPairing s z (c.generatedFiltration Λ f) = c.localPairing (chartMatrix (Λ.exists_root_of_pow_eq f s)) (Λ.Q f • z) / Λ.Q f := by
  have const : ∀ S, (SaturatedFamily.const S).normalizedEvalAt Λ f s z = ApproximableFamily.localPairing s z (ApproximableFamily.constantLift Λ S) := fun S => by
    rw [← ApproximableFamily.extension_gen s z f _ (SaturatedFamily.const_finiteDegree_and_degree_zero S).1, GrowthApproximation.gen_eq_constantLift_of_eq_const rfl]
  have top : ApproximableFamily.localPairing s z (⊤ : ApproximableFamily Λ M) = z.mean2 := by rw [← ApproximableFamily.const_top, ApproximableFamily.extension_basic, Filtration2.inner_indicator_top]
  have step : ∀ a, ApproximableFamily.localPairing s z ((c.generatedFiltration Λ f).step a) = (c.step a).normalizedEvalAt Λ f s z := fun a =>
    ApproximableFamily.extension_gen s z f _ (c.deg a)
  have int := GrowthApproximation.integrable_step_sub c (·.normalizedEvalAt Λ f s z) (by rw [const, ApproximableFamily.extension_basic, Filtration2.indicator_bot, inner_zero_left2])
  rw [const, ApproximableFamily.const_top] at int
  rw [ProjectiveFiltration.localPairing, Filtration2.integratedDegree_eq_integral_of_int (by simpa only [step] using int), SaturatedFiltration.localPairing, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  have hQ : (Λ.Q f : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (Λ.qpow_pos f).ne'
  simp only [step, top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false, Filtration2.degree_smul, sub_div, ite_div, zero_div,
    mul_div_cancel_left₀ _ hQ, SaturatedFamily.normalizedEvalAt]
theorem generatedFiltration_finite_degree_le : (c.generatedFiltration Λ f).HasFiniteDegree2 ∧ (c.generatedFiltration Λ f).degree4 ≤ c.degree4 / Λ.Q f := by
  have le : (c.generatedFiltration Λ f).extendedDegree ≤ ENNReal.ofReal (c.degree4 / Λ.Q f) := by
    rw [SaturatedFiltration.degree4, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((GrowthApproximation.integrable_step_degree c).div_const _)
      (.of_forall fun a => div_nonneg (c.step a).degree_nonneg (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => ApproximableFamily.energy_gen_le f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le,
    ENNReal.toReal_le_of_le_ofReal (div_nonneg c.degree_nonneg (Λ.Q f).coe_nonneg) le⟩
end SaturatedFiltration
namespace ProjectiveFiltration
variable (ξ η : ProjectiveFiltration Λ M) (s : OnePoint K) (z z' : M.F)
theorem exists_analytic_tangent_curve {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.generatedFiltration Λ f) ≤ ε ∧ dist η (c'.generatedFiltration Λ f) ≤ ε := by
  obtain ⟨f, hf, ⟨c, hc⟩, c', hc'⟩ := ((eventually_ge_atTop f₀).and
    ((GrowthApproximation.eventually_exists_generated_approx ξ hε).and (GrowthApproximation.eventually_exists_generated_approx η hε))).exists
  exact ⟨f, hf, c, c', hc, hc'⟩
theorem exists_approx_with_degree_bound (h : ξ.HasFiniteDegree2) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : SaturatedFiltration M, dist ξ (c.generatedFiltration Λ f) ≤ ε ∧ c.degree4 / Λ.Q f ≤ ξ.degree4 + ε :=
  ((eventually_ge_atTop f₀).and (GrowthApproximation.eventually_generated_approx_degree_le h hε)).exists
theorem extendedDegree_le_liminf (x : ℕ → ProjectiveFiltration Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.extendedDegree ≤ liminf (fun n => (x n).extendedDegree) atTop :=
  le_of_forall_lt_imp_le_of_dense fun c hc => le_liminf_of_le (by isBoundedDefault)
    ((h.eventually (GrowthApproximation.lowerSemicontinuous_extendedDegree ξ c hc)).mono fun _ => le_of_lt)
theorem measure_genericFiber : (ξ.eval2 s).extendedGroupLaw = ξ.extendedGroupLaw := Filtration2.distribution_map ..
theorem normFromZero_genericFiber : norm2 (ξ.eval2 s) = norm2 ξ := (Filtration2.inner_le_map_and_norm_map _ _ _ ξ ξ).2
theorem eval_smul_of_ne_zero (a : ℝ≥0) : (a • ξ).eval2 s = a • ξ.eval2 s := Filtration2.map_smul2 ..
theorem gram_le_gram_genericFiber : pairing2 ξ η ≤ pairing2 (ξ.eval2 s) (η.eval2 s) := (Filtration2.inner_le_map_and_norm_map _ _ _ ξ η).1
theorem dist_genericFiber_le : dist (ξ.eval2 s) (η.eval2 s) ≤ dist ξ η :=
  ((Filtration2.lipschitz_map (ApproximableFamily.ev s) (ApproximableFamily.val_apply2 s) (ApproximableFamily.top_apply2 s)).dist_le_mul ξ η).trans_eq (by simp)
theorem tendsto_gram_genericFiber : Tendsto (fun s => pairing2 (ξ.eval2 s) (η.eval2 s)) cofinite (𝓝 (pairing2 ξ η)) :=
  LocalModels.tendsto_pairing_eval_cofinite ξ η
theorem genericFiber_box_of_gram_le (h : pairing2 (ξ.eval2 s) (η.eval2 s) ≤ pairing2 ξ η) : eval2 (ξ ⊞₂ η) s = ξ.eval2 s ⊞₂ η.eval2 s :=
  Filtration2.map_box_of_inner_eq _ _ _ ξ η (h.antisymm (gram_le_gram_genericFiber ξ η s))
theorem ext_genericFiber (h : ∀ s, ξ.eval2 s = η.eval2 s) : ξ = η :=
  Filtration2.ext (funext fun a => ApproximableFamily.ext fun s => congrArg (·.step a) (h s))
theorem genericFiber_constantLift : (constantLift Λ z).eval2 s = z := rfl
theorem gram_constantLift : pairing2 (constantLift Λ z) (constantLift Λ z') = pairing2 z z' := Filtration2.inner_map _ _ _ ApproximableFamily.const_inf z z'
theorem constantLift_smul (a : ℝ≥0) : constantLift Λ (a • z) = a • constantLift Λ z := Filtration2.map_smul2 ..
theorem extendedDegree_constantLift : (constantLift Λ z).extendedDegree = 0 := (lintegral_congr fun a => ApproximableFamily.energy_basic_eq_zero (z.step a)).trans lintegral_zero
end ProjectiveFiltration
end LocalModels
end AuxiliaryTheory
