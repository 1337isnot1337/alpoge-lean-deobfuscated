/- Reading edition
Bounds the expected squared approximation error of sampled filtrations and uses injective
samples and discretization to compare evaluations under dimension preserving maps.
-/

module

public import P.PrimeCoordinates.A.AffineChartGenericFiberData
import P.PrimeCoordinates.G.GenericFiberApproximationOfMinimizers

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone GenericFiberSampling
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.mass2 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem sample_correction_nonneg (σ) : 0 ≤ chartDegreeWeight hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [chartDegreeWeight_of_injective hM h]
    exact mul_nonneg (sq_nonneg _) (saturatedFiltration_degree_nonneg _)
  · rw [chartDegreeWeight_of_not_injective hM h]
omit [Nonempty ι] in
theorem sample_filtration_bounded (σ s) : IsBoundedBy (genericFiberPoint hM ν ϑ r z σ s) (r * ϑ) := genericFiberPoint_bounded hM σ s
omit [Nonempty ι] in
theorem norm_sample_filtration_eq (σ s s') : norm2 (genericFiberPoint hM ν ϑ r z σ s) = norm2 (genericFiberPoint hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)]
    simp only [norm_sq_genericFiberPoint hM h, firstMoment_genericFiberPoint hM h, chart_fiber_norm_sq]
  · rw [genericFiberPoint_of_not_injective hM h, genericFiberPoint_of_not_injective hM h]
omit [Nonempty ι] in
theorem gram_le_sample_of_step_gram_eq (hComparisonStep : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : IsDiscreteBounded z₀ ϑ (r * ϑ)) (hu : ∀ i a, pairing2 (Filtration2.indicator2 ((z i).step a)) u = pairing2 (Filtration2.indicator2 (z₀.step a)) u) (s : K) :
    pairing2 z₀ u ≤ pairing2 (genericFiberPoint hM ν ϑ r z σ s) u := by
  have pos := LocalModels.scaled_adjoint_product_nonneg (chartData3 _ h (component2 ϑ r z σ)) _ (pointToModel_ne_zero s) u
  rw [gram_eq_sum_of_discrete_bounded hComparisonStep h₀, inner_comm (genericFiberPoint hM ν ϑ r z σ s), gram_genericFiberPoint hM h, inner_comm u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem first_moment_sample_of_step_val_eq (hComparisonStep : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : IsDiscreteBounded z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (genericFiberPoint hM ν ϑ r z σ s).mean2 = z₀.mean2 := by
  have hm : mass2 (M.Sub Unit) = 1 := hM
  have clippedFloor := gram_eq_sum_of_discrete_bounded hComparisonStep h₀ (Filtration2.const 1)
  simp only [Filtration2.average_const, inner_comm _ (Filtration2.const 1), Filtration2.inner_const_left, Filtration2.degree_indicator, hm, one_mul, mul_one] at clippedFloor
  rw [firstMoment_genericFiberPoint hM h, clippedFloor]
  simp only [component2, stepWindow, hu]
  rfl

private theorem entropy_sub_rowEntropy_le {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem small_power_collision_bound {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem expected_sample_defect_le (hComparisonStep : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (norm2 (genericFiberPoint hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, pairing2 (z i) (genericFiberPoint hM ν ϑ r z σ (ν i))) + chartDegreeWeight hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (expect_sample_score_le hM hComparisonStep hν hz).trans (entropy_sub_rowEntropy_le (by norm_num) (fiber_bound_nonneg hν) hπ)
theorem exists_sample_error_bound (L : EvaluationTransfer M hM) (hComparisonStep : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) {ξ : Filtration2 L.S} (hξ : L.IsStrictMinimizer ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (genericFiberPoint hM ν ϑ r z σ s) (L.evalAt s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := fiber_bound_nonneg hν
  have hπ₁ := small_power_collision_bound one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := exists_uniform_sample_error_bound hComparisonStep hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (entropy_sub_rowEntropy_le (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : FiniteRankModel.{0} K} (hN : N.mass2 = 1) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)

omit [Infinite K] in
private theorem dist_mapFiltration (x y : M.F) : dist (FiniteRankModel.mapFiltration φ hφ x) (FiniteRankModel.mapFiltration φ hφ y) = dist x y :=
  Filtration2.dist_map_of_preserves_inf _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem sample_filtration_map (hComparisonStep : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    genericFiberPoint hN ν ϑ r (fun i => FiniteRankModel.mapFiltration φ hφ (z i)) σ s = FiniteRankModel.mapFiltration φ hφ (genericFiberPoint hM ν ϑ r z σ s) := by
  have hom := LocalModels.support_genericFiber_map_le φ hφ (chartData3 _ h (component2 ϑ r z σ))
    (chartData3 _ h (component2 ϑ r (fun i => FiniteRankModel.mapFiltration φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [genericFiberPoint_of_injective hN h, genericFiberPoint_of_injective hM h, hom]
    ext1
    funext a
    simp only [FiniteRankModel.mapFiltration, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hComparisonStep.ne', Filtration2.step_map]
  · ext1
    funext a
    change (Filtration2.indicator2 (φ.app Unit (component2 ϑ r z σ v))).step a = φ.app Unit ((Filtration2.indicator2 (component2 ϑ r z σ v)).step a)
    simp only [Filtration2.step_indicator]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem exists_growth_data_of_samples (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := small_power_collision_bound two_ne_zero (by norm_num) (fiber_bound_nonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * badLocus ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, badLocus ν σ) ≤ 1 / 4 := (expect_badLocus_le hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [badLocus, h] using hσ⟩
  · simp only [badLocus, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem dist_map_eval_le_of_discrete (L : EvaluationTransfer M hM) (L' : EvaluationTransfer N hN) (hComparisonStep : 0 < ϑ) (hν : HasBoundedFibers ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ))
    (hz' : ∀ i, IsDiscreteBounded (FiniteRankModel.mapFiltration φ hφ (z i)) ϑ (r * ϑ)) {ξ : Filtration2 L.S} {combined : Filtration2 L'.S} (hξ : L.IsStrictMinimizer ν ϑ z ξ)
    (hXi : L'.IsStrictMinimizer ν ϑ (fun i => FiniteRankModel.mapFiltration φ hφ (z i)) combined) (s : K) :
    dist (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ξ)) (L'.evalAt s combined) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := exists_sample_error_bound hM L hComparisonStep hν hπ hz hξ
  obtain ⟨e', offset2, e₁', e₂'⟩ := exists_sample_error_bound hN L' hComparisonStep hν hπ hz' hXi
  obtain ⟨σ, h, hσ⟩ := exists_growth_data_of_samples hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (offset2 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← dist_mapFiltration φ hφ] at h₁
  rw [sample_filtration_map hM hN φ hφ hComparisonStep h] at h₂
  refine (dist_triangle_left _ _ (FiniteRankModel.mapFiltration φ hφ (genericFiberPoint hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (FiniteRankModel.mapFiltration φ hφ (genericFiberPoint hM ν ϑ r z σ s)) (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ξ)) -
    dist (FiniteRankModel.mapFiltration φ hφ (genericFiberPoint hM ν ϑ r z σ s)) (L'.evalAt s combined))]
end Compare

omit hM in
private theorem exists_nearby_discretized_minimizer {hM : M.mass2 = 1} (L : EvaluationTransfer M hM) (hComparisonStep : (0 : ℝ) < ϑ) (hν : HasBoundedFibers ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, IsBoundedBy (z i) R) {ξ : Filtration2 L.S}
    (hξ : L.IsStrictMinimizer ν ϑ z ξ) : ∃ ζ, L.IsStrictMinimizer ν ϑ (fun i => (z i).discretize ϑ 0 hComparisonStep) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : mass2 (M.Sub Unit) = 1 := hM
  have hπ₀ := fiber_bound_nonneg hν
  have hπ₁ := small_power_collision_bound one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.exists_constrained_minimizer hν hComparisonStep (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (discretize_isDiscreteBounded hComparisonStep (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.profile_le_add_abs hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using Filtration2.dist_discretize_le (θ := 0) hComparisonStep (z i)

theorem evaluation_transfer_map_bound {N : FiniteRankModel.{0} K} (hN : N.mass2 = 1) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (L : EvaluationTransfer M hM) (L' : EvaluationTransfer N hN)
    (hComparisonStep : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, IsBoundedBy (z i) R) {ξ : Filtration2 L.S} {combined : Filtration2 L'.S} (hξ : L.IsStrictMinimizer ν ϑ z ξ)
    (hXi : L'.IsStrictMinimizer ν ϑ (fun i => FiniteRankModel.mapFiltration φ hφ (z i)) combined) (s : K) :
    dist (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ξ)) (L'.evalAt s combined) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := hComparisonStep
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, IsBoundedBy (FiniteRankModel.mapFiltration φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := exists_nearby_discretized_minimizer L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := exists_nearby_discretized_minimizer L' pos hν hπ hr' hz' hXi
  have clippedFloor := dist_map_eval_le_of_discrete hM hN φ hφ L L' hComparisonStep hν hπ (by exact_mod_cast hr₁)
    (fun i => discretize_isDiscreteBounded pos (hz i) hr') (fun i => discretize_isDiscreteBounded pos (hz' i) hr') hζ hζ' s
  have h₁ := (dist_mapFiltration φ hφ _ _).trans_le ((L.dist_evalAt_le s ξ ζ).trans d)
  have h₂ := (L'.dist_evalAt_le s combined ζ').trans d'
  have h₃ := dist_triangle4_right (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ξ)) (L'.evalAt s combined) (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ζ)) (L'.evalAt s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end AuxiliaryTheory.PrimeCoordinates
