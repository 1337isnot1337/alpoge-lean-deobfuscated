/- Reading edition
Uses characteristic functions to prove Gaussian convergence for weighted independent
copies of centered square-integrable random vectors with vanishing weights, including
expectations of continuous functions of at most linear growth.
-/

module
public import P.Analytic.S.SingleModuleReexportH
import P.Auxiliary.T.TruncatedMomentConvergence
import P.Auxiliary.C.CentralLimitProductAsymptotics
import P.Auxiliary.P.PlanarGaussianPairs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

def SystemTransform.VanishingWeights (W : ℕ → SystemTransform) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def SystemTransform.extendedGroupLaw (W : SystemTransform) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section Probabilistic
open ProbabilityTheory MomentConvergence
variable (W : SystemTransform) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem measurable_weighted_sum : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem weighted_sum_is_probability : IsProbabilityMeasure (W.extendedGroupLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_weighted_sum W).aemeasurable).2 inferInstance

private theorem memLp_two_weighted_sum (h2 : MemLp id 2 μ) : MemLp id 2 (W.extendedGroupLaw μ) := by
  rw [SystemTransform.extendedGroupLaw, memLp_map_measure_iff aestronglyMeasurable_id (measurable_weighted_sum W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval _ c)).const_smul (W.w c)

private theorem char_fun_dual_weighted_sum (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.extendedGroupLaw μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [charFunDual_apply, SystemTransform.extendedGroupLaw, integral_map (measurable_weighted_sum W).aemeasurable
    (by fun_prop : Continuous fun v => Complex.exp (L v * Complex.I)).aestronglyMeasurable]
  simp_rw [map_sum, map_smul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
      (fun (c : W.s) z => Complex.exp (((W.w c • L z : ℝ) : ℂ) * Complex.I)),
    ← Finset.prod_coe_sort W.s]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [charFun_map_eq_charFunDual_smul, charFunDual_apply]
  rfl

private theorem integral_dual_eq_zero (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  rw [ContinuousLinearMap.integral_comp_id_comm (h2.integrable one_le_two) L, h0, map_zero]

private theorem integral_dual_sq_weighted_sum (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.extendedGroupLaw μ = ∫ z, L z ^ 2 ∂μ := by
  have hS := measurable_weighted_sum W
  have hL : Measurable L := L.continuous.measurable
  have := weighted_sum_is_probability W (μ := μ)
  have hMeanZero : ∫ z, z ∂W.extendedGroupLaw μ = 0 := by
    rw [SystemTransform.extendedGroupLaw, integral_map (f := fun z => z) hS.aemeasurable aestronglyMeasurable_id,
      integral_finsetSum (f := fun (c : W.s) (ω : W.s → ℝ × ℝ) => W.w c • ω c) _ fun c _ =>
      ((h2.comp_measurePreserving (measurePreserving_eval _ c)).integrable one_le_two).smul (W.w c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← (measurePreserving_eval (fun _ : W.s => μ) c).map_eq,
      integral_map (measurePreserving_eval (fun _ : W.s => μ) c).measurable.aemeasurable
        measurable_id'.aestronglyMeasurable] at h0
    rw [integral_smul, h0, _root_.smul_zero]
  have hLinearComp : (L ∘ fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c) =
      ∑ c : W.s, fun ω => W.w c * L (ω c) := by
    funext ω
    simp [Finset.sum_apply]
  have hVarEq : Var[L; W.extendedGroupLaw μ] = Var[L; μ] := by
    rw [SystemTransform.extendedGroupLaw, variance_map hL.aemeasurable hS.aemeasurable, hLinearComp,
      variance_sum_pi fun c : W.s => (memLp_two_dual h2 L).const_mul (W.w c)]
    simp_rw [variance_const_mul, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul]
  rw [variance_of_integral_eq_zero hL.aemeasurable (integral_dual_eq_zero (memLp_two_weighted_sum W h2) hMeanZero L),
    variance_of_integral_eq_zero hL.aemeasurable (integral_dual_eq_zero h2 h0 L)] at hVarEq
  simpa using hVarEq

private theorem tendsto_char_fun_dual_weighted_sum {W : ℕ → SystemTransform} (hW : SystemTransform.VanishingWeights W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).extendedGroupLaw μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : Measurable L := L.continuous.measurable
  have : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 ‹_›
  have hMemLp : MemLp id 2 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).2 (memLp_two_dual h2 L)
  have hMapMeanZero : ∫ x, x ∂(μ.map L) = 0 :=
    (integral_map (f := fun x : ℝ => x) hL.aemeasurable aestronglyMeasurable_id).trans
      (integral_dual_eq_zero h2 h0 L)
  have hMapSecondMoment : ∫ x, x ^ 2 ∂(μ.map L) = ∫ z, L z ^ 2 ∂μ :=
    integral_map hL.aemeasurable (continuous_pow 2).aestronglyMeasurable
  simp_rw [char_fun_dual_weighted_sum]
  rw [← hMapSecondMoment]
  exact tendsto_weighted_prod_gaussian (s := fun i => (W i).s) (w := fun i => (W i).w) (fun i => (W i).sq)
    (fun ε hε => (hW ε hε).mono fun i hi c hc => by rw [abs_of_pos ((W i).pos c hc)]; exact hi c hc)
    (fun t => norm_charFun_le_one t) (integral_nonneg fun x => sq_nonneg x)
    (charFun_sub_gaussian_isLittleO _ hMemLp hMapMeanZero)

end Probabilistic

theorem SystemTransform.VanishingWeights.weighted_planar_central_limit {W : ℕ → SystemTransform} (hW : SystemTransform.VanishingWeights W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).extendedGroupLaw μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hpq, hqr⟩ := MomentConvergence.exists_triangular_factor fun s t => by
    rw [← MomentConvergence.integral_linear_combination_sq h2 s t]
    exact integral_nonneg fun z => sq_nonneg _
  refine ⟨p, q, r, hp, hpq, hqr, fun f C hf hC => ?_⟩
  have := fun i => weighted_sum_is_probability (W i) (μ := μ)
  have hSecondMoment : ∀ L : StrongDual ℝ (ℝ × ℝ), ∫ z, L z ^ 2 ∂μ =
      (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 := fun L => by
    rw [show (fun z => L z ^ 2) = _ from funext fun z => by rw [MomentConvergence.dual_apply_pair L z],
      MomentConvergence.integral_linear_combination_sq h2, ← hp, ← hpq, ← hqr]
    ring
  have hProdLaw := MomentConvergence.tendsto_integral_of_charFunDual (ν := fun i => (W i).extendedGroupLaw μ)
    (basePoint5 := MomentConvergence.gaussianPair p q r) fun L => by
      rw [MomentConvergence.charFunDual_gaussianPair, ← hSecondMoment L]
      exact tendsto_char_fun_dual_weighted_sum hW h2 h0 L
  rw [← MomentConvergence.integral_gaussianPair p q r hf]
  refine MomentConvergence.tendsto_integral_of_second_moment hProdLaw hf
    (fun i => MomentConvergence.memLp_two_of_linear_growth (memLp_two_weighted_sum (W i) h2) hf hC)
    (MomentConvergence.memLp_two_of_linear_growth (MomentConvergence.memLp_two_id_gaussianPair p q r) hf hC)
    (B := 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ))) fun i => ?_
  have h1 := integral_dual_sq_weighted_sum (W i) h2 h0 (.fst ℝ ℝ ℝ)
  have h2' := integral_dual_sq_weighted_sum (W i) h2 h0 (.snd ℝ ℝ ℝ)
  simp at h1 h2'
  simpa [h1, h2'] using MomentConvergence.integral_sq_le_of_linear_growth (memLp_two_weighted_sum (W i) h2) hf hC

end AuxiliaryTheory
