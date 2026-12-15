/- Reading edition
Defines antisymmetric test fields built from ∂̄-derivatives of test functions and shows a
field on a cover is closed exactly when it is L²-orthogonal to all lifted test fields.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace weighted_projection_step

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open Hyperbolic2 (ComplexVec normSq2 exists_conjugating wirtingerDbar restrictToVar isTestFunctionOn)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def antisymTestField (θ : ComplexVec n → ℂ) (j k : Fin n) (z : ComplexVec n) : ComplexVec n :=
  conj (wirtingerDbar θ z (restrictToVar j)) • restrictToVar k - conj (wirtingerDbar θ z (restrictToVar k)) • restrictToVar j

lemma pair_antisymTestField (w : ComplexVec n) (θ : ComplexVec n → ℂ) (j k : Fin n) (z : ComplexVec n) :
    pair2 w (antisymTestField θ j k z) = w k * wirtingerDbar θ z (restrictToVar j) - w j * wirtingerDbar θ z (restrictToVar k) := by
  simp [pair2, antisymTestField, restrictToVar, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
    apply_ite (starRingEnd ℂ), mul_ite]

def antisymTestSet (C : MeasuredChart Y n) : Set (Y → ComplexVec n) :=
  {t | ∃ (O : Set (ComplexVec n)) (σ : ComplexVec n → Y) (θ : ComplexVec n → ℂ) (j k : Fin n),
    C.IsLocalSection O σ ∧ isTestFunctionOn O θ ∧ t = C.lift O σ (antisymTestField θ j k)}

lemma integral_pair_lift (C : MeasuredChart Y n) (hG : C.Good) (hm : C.CoverMeasureFacts) (hg : C.ChartProperties) {O : Set (ComplexVec n)}
    {σ : ComplexVec n → Y} (hs : C.IsLocalSection O σ) (f : ComplexVec n → ComplexVec n) (w : Y → ComplexVec n) :
    ∫ x, pair2 (w x) (C.lift O σ f x) ∂C.μ = ∫ y in O, pair2 (w (σ y)) (f y) := by
  have := hG.borel
  have hmeas : MeasurableSet (σ '' O) := (hg.hAddition3 O σ hs).1.measurableSet
  have hIndicator : (fun x => pair2 (w x) (C.lift O σ f x)) =
      (σ '' O).indicator (fun x => pair2 (w x) (f (C.p x))) := by
    funext x
    by_cases hx : x ∈ σ '' O
    · simp [MeasuredChart.lift, Set.indicator_of_mem hx]
    · simp [MeasuredChart.lift, Set.indicator_of_notMem hx, pair2]
  rw [hIndicator, integral_indicator hmeas, (hm.hAddition3 ℂ O σ _ hs).1]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  simp [hs.2.2.2 y hy]


lemma integral_pair_lift_antisym (C : MeasuredChart Y n) (hG : C.Good) (hm : C.CoverMeasureFacts) (hg : C.ChartProperties) {O : Set (ComplexVec n)}
    {σ : ComplexVec n → Y} (hs : C.IsLocalSection O σ) (θ : ComplexVec n → ℂ) (j k : Fin n) (w : Y → ComplexVec n) :
    ∫ x, pair2 (w x) (C.lift O σ (antisymTestField θ j k) x) ∂C.μ =
      ∫ y in O, (w (σ y) k * wirtingerDbar θ y (restrictToVar j) - w (σ y) j * wirtingerDbar θ y (restrictToVar k)) := by
  rw [integral_pair_lift C hG hm hg hs]
  simp only [pair_antisymTestField]

lemma orthogonal_of_closed (C : MeasuredChart Y n) (hG : C.Good) (hm : C.CoverMeasureFacts) (hg : C.ChartProperties) {v : Y → ComplexVec n}
    (hWitness : C.Closed2 v) : ∀ t ∈ antisymTestSet C, ∫ x, pair2 (v x) (t x) ∂C.μ = 0 := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_pair_lift_antisym C hG hm hg hs]
  have h := hWitness O σ hs θ hθ j k
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero] at h
  exact neg_eq_zero.mp h.symm

lemma closed_of_orthogonal (C : MeasuredChart Y n) (hG : C.Good) (hm : C.CoverMeasureFacts) (hg : C.ChartProperties) {α : Y → ComplexVec n}
    (hα : ∀ t ∈ antisymTestSet C, ∫ x, pair2 (α x) (t x) ∂C.μ = 0) : C.Closed2 α := by
  intro O σ hs θ hθ j k
  have h := hα _ ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  rw [integral_pair_lift_antisym C hG hm hg hs] at h
  simp only [Function.comp_apply, Pi.zero_apply, zero_mul, integral_zero]
  rw [h, neg_zero]

lemma antisymTestField_smooth_support (chartFacts : SecondOrderComplexCalculus) {O : Set (ComplexVec n)} (hO : IsOpen O) {θ : ComplexVec n → ℂ}
    (hθ : isTestFunctionOn O θ) (j k : Fin n) :
    ContDiff ℝ ∞ (antisymTestField θ j k) ∧ HasCompactSupport (antisymTestField θ j k) ∧
      tsupport (antisymTestField θ j k) ⊆ O := by
  have hc : ∀ i : Fin n, isTestFunctionOn O (fun z => conj (wirtingerDbar θ z (restrictToVar i))) := fun i =>
    (chartFacts.parts n O (fun _ => 1) (fun z => wirtingerDbar θ z (restrictToVar i)) 0 hO contDiffOn_const
      (chartFacts.parts n O (fun _ => 1) θ (restrictToVar i) hO contDiffOn_const hθ).2.2.2.1).2.1
  refine ⟨((hc j).1.smul contDiff_const).sub ((hc k).1.smul contDiff_const),
    ((hc j).2.1.smul_right (f' := fun _ => restrictToVar k)).sub
      ((hc k).2.1.smul_right (f' := fun _ => restrictToVar j)), ?_⟩
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · exact (tsupport_smul_subset_left _ _).trans (hc j).2.2
  · exact (tsupport_smul_subset_left _ _).trans (hc k).2.2

lemma memLp_of_mem_antisymTestSet (C : MeasuredChart Y n) (chartFacts : SecondOrderComplexCalculus) (hm : C.CoverMeasureFacts) (hg : C.ChartProperties) :
    ∀ t ∈ antisymTestSet C, MemLp t 2 C.μ := by
  rintro t ⟨O, σ, θ, j, k, hs, hθ, rfl⟩
  obtain ⟨h1, h2, h3⟩ := antisymTestField_smooth_support chartFacts hs.1 hθ j k
  have hl := hg.lift (ComplexVec n) O σ (antisymTestField θ j k) hs h1 h2 h3
  exact (hm.cont (ComplexVec n) _ (hg.smooth (ComplexVec n) _ hl.1).1).2.1 _ 2 hl.2.1

lemma pderiv_congr_of_eventually_eq {g g' : ComplexVec n → ℂ} {y : ComplexVec n} (h : g =ᶠ[𝓝 y] g') : dbar g y = dbar g' y := by
  funext j
  simp only [dbar, wirtingerDbar, h.fderiv_eq]

lemma isTest_conj (chartFacts : SecondOrderComplexCalculus) {O : Set (ComplexVec n)} (hO : IsOpen O) {θ : ComplexVec n → ℂ}
    (hθ : isTestFunctionOn O θ) : isTestFunctionOn O (fun z => conj (θ z)) :=
  (chartFacts.parts n O (fun _ => 1) θ 0 hO contDiffOn_const hθ).2.1

lemma memLp_and_closed_grading_lift (C : MeasuredChart Y n) (hm : C.CoverMeasureFacts) (hg : C.ChartProperties) (hSmooth36 : C.Approximation3) (chartFacts : SecondOrderComplexCalculus)
    {O : Set (ComplexVec n)} {σ : ComplexVec n → Y} (hs : C.IsLocalSection O σ) {θ : ComplexVec n → ℂ} (hθ : isTestFunctionOn O θ) :
    MemLp (C.dbar2 (C.lift O σ (fun z => conj (θ z)))) 2 C.μ ∧
      C.Closed2 (C.dbar2 (C.lift O σ (fun z => conj (θ z)))) := by
  have hc := isTest_conj chartFacts hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hf := hSmooth36.dbar2 _ hl.1
  have hex := hSmooth36.exact _ hf.1
  exact ⟨(hm.cont (ComplexVec n) _ (hg.smooth (ComplexVec n) _ hex.1).1).2.1 _ 2 (hf.2 _ hl.2.1), hex.2⟩

lemma integral_pair_grading_lift_conj (C : MeasuredChart Y n) (hG : C.Good) (hm : C.CoverMeasureFacts) (hg : C.ChartProperties) (chartFacts : SecondOrderComplexCalculus)
    (starFacts : FirstOrderComplexCalculus) {O : Set (ComplexVec n)} {σ : ComplexVec n → Y} (hs : C.IsLocalSection O σ)
    {θ : ComplexVec n → ℂ} (hθ : isTestFunctionOn O θ) (w : Y → ComplexVec n) :
    ∫ x, pair2 (C.dbar2 (C.lift O σ (fun z => conj (θ z))) x) (w x) ∂C.μ =
      conj (∫ y in O, ∑ j, w (σ y) j * exists_conjugating θ y (restrictToVar j)) := by
  have := hG.borel
  have hc := isTest_conj chartFacts hs.1 hθ
  have hl := hg.lift ℂ O σ (fun z => conj (θ z)) hs hc.1 hc.2.1 hc.2.2
  have hmeas : MeasurableSet (σ '' O) := (hg.hAddition3 O σ hs).1.measurableSet
  have hae : (fun x => pair2 (C.dbar2 (C.lift O σ (fun z => conj (θ z))) x) (w x)) =ᵐ[C.μ]
      (σ '' O).indicator (fun x => pair2 (dbar (fun z => conj (θ z)) (C.p x)) (w x)) := by
    filter_upwards [hm.aeMemDomain] with x hx
    by_cases hMem156 : x ∈ σ '' O
    · rw [Set.indicator_of_mem hMem156, MeasuredChart.dbar2, pderiv_congr_of_eventually_eq ((hl.2.2 x hx).1 hMem156)]
    · rw [Set.indicator_of_notMem hMem156, MeasuredChart.dbar2, pderiv_congr_of_eventually_eq ((hl.2.2 x hx).2 hMem156)]
      simp [dbar, wirtingerDbar, pair2]
  rw [integral_congr_ae hae, integral_indicator hmeas, (hm.hAddition3 ℂ O σ _ hs).1, ← integral_conj]
  refine setIntegral_congr_fun hs.1.measurableSet (fun y hy => ?_)
  have hst : ∀ v, wirtingerDbar (fun z => conj (θ z)) y v = conj (exists_conjugating θ y v) :=
    fun v => (starFacts.star n θ y v).2
  simp only [hs.2.2.2 y hy, pair2, dbar, hst, map_sum, map_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end weighted_projection_step

theorem weighted_projection_step : WeightedProjectionStep := by
  intro boundedSlopeInput project n Y _ _ C ψ c a v b hG hψ hModel ha hLogHeightDiv hWitness hvc
  have hg : C.ChartProperties := boundedSlopeInput.germ n Y C hG
  have hm : C.CoverMeasureFacts := boundedSlopeInput.mass n Y C hG
  have hSmooth36 : C.Approximation3 := boundedSlopeInput.form n Y C hG
  obtain ⟨α, hMassFin, hKey, hNormPos, hAlphaP⟩ := project n Y C.μ ψ c (weighted_projection_step.antisymTestSet C)
    a (hm.cont ℝ ψ hψ).1 (hm.aeMemDomain.mono fun x hx => hModel x hx)
    (weighted_projection_step.memLp_of_mem_antisymTestSet C boundedSlopeInput.second hm hg) ha
  refine ⟨α, hMassFin, weighted_projection_step.closed_of_orthogonal C hG hm hg hKey, ?_, hNormPos,
    hAlphaP v hWitness (weighted_projection_step.orthogonal_of_closed C hG hm hg hvc)⟩
  intro O σ hs θ hθ
  obtain ⟨hL, hSecond⟩ := weighted_projection_step.memLp_and_closed_grading_lift C hm hg hSmooth36 boundedSlopeInput.second hs hθ
  have key := hAlphaP _ hL (weighted_projection_step.orthogonal_of_closed C hG hm hg hSecond)
  rw [weighted_projection_step.integral_pair_grading_lift_conj C hG hm hg boundedSlopeInput.second boundedSlopeInput.first hs hθ,
    weighted_projection_step.integral_pair_grading_lift_conj C hG hm hg boundedSlopeInput.second boundedSlopeInput.first hs hθ] at key
  have hConjEq := (starRingEnd ℂ).injective key
  rw [hLogHeightDiv O σ hs θ hθ]
  simp only [Function.comp_apply] at hConjEq ⊢
  rw [hConjEq]

end ArithmeticCore.MilnorWood2.TensorValuationExtension
