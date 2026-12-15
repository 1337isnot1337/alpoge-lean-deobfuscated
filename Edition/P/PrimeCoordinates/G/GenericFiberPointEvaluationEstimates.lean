/- Reading edition
Bounds the expected squared deviation of generic fiber points over random injective index
choices by 5rϑ². Compares these points with evaluations of strict minimizers in evaluation
transfers, including under norm-preserving homomorphisms.
-/

module

public import P.PrimeCoordinates.S.ShearChartsAndGenericFiberPoints
import P.PrimeCoordinates.P.PenalizedCorrelationMinimizerApproximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone GenericFiberSampling
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.mass2 = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem sample_correction_nonneg (σ) : 0 ≤ chartDegreeWeight hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [chartDegreeWeight_of_injective hM h]; exact mul_nonneg (sq_nonneg _) (saturatedFiltration_degree_nonneg _)
  · rw [chartDegreeWeight_of_not_injective hM h]
omit [Nonempty ι] in
theorem sample_filtration_bounded (σ s) : IsBoundedBy (genericFiberPoint hM ν ϑ r z σ s) (r * ϑ) := genericFiberPoint_bounded hM σ s
omit [Nonempty ι] in
theorem norm_sample_filtration_eq (σ s s') : norm2 (genericFiberPoint hM ν ϑ r z σ s) = norm2 (genericFiberPoint hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · refine (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 ?_
    rw [norm_sq_genericFiberPoint hM h, norm_sq_genericFiberPoint hM h, firstMoment_genericFiberPoint hM h, firstMoment_genericFiberPoint hM h, chart_fiber_norm_sq,
      chart_fiber_norm_sq]
  · rw [genericFiberPoint_of_not_injective hM h, genericFiberPoint_of_not_injective hM h]
omit [Nonempty ι] in
theorem gram_le_sample_of_step_gram_eq (hTheta13 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ u : M.F) (h₀ : IsDiscreteBounded z₀ ϑ (r * ϑ))
    (hu : ∀ i a, pairing2 (Filtration2.indicator2 ((z i).step a)) u = pairing2 (Filtration2.indicator2 (z₀.step a)) u) (s : K) :
    pairing2 z₀ u ≤ pairing2 (genericFiberPoint hM ν ϑ r z σ s) u := by
  have key : ∑ v : Fin (2 * r), pairing2 (Filtration2.indicator2 (z₀.step (((v : ℕ) + 1 - r) * ϑ))) u ≤
      pairing2 ((inducedGrading hM h (component2 ϑ r z σ)).eval2 (s, 1)) u :=
    (Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm).trans_le
      (LocalModels.scaled_adjoint_product_nonneg (chartData3 (ν ∘ σ) h (component2 ϑ r z σ)) (s, 1) (pointToModel_ne_zero s) u)
  have := mul_le_mul_of_nonneg_left key ϑ.coe_nonneg
  rw [gram_eq_sum_of_discrete_bounded hTheta13 h₀ u, inner_comm _ u, gram_genericFiberPoint hM h, inner_comm u]
  exact (add_le_add_iff_left _).2 this
omit [Nonempty ι] in
theorem first_moment_sample_of_step_val_eq (hTheta13 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ : M.F) (h₀ : IsDiscreteBounded z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a))
    (s : K) : (genericFiberPoint hM ν ϑ r z σ s).mean2 = z₀.mean2 := by
  have hValTop : val (⊤ : M.Sub Unit) = 1 := hM
  have e := gram_eq_sum_of_discrete_bounded hTheta13 h₀ (Filtration2.indicator2 ⊤)
  simp only [Filtration2.inner_indicator_indicator, inf_top_eq, Filtration2.degree_indicator, hValTop] at e
  rw [inner_comm, Filtration2.indicator_top, Filtration2.inner_const_left, one_mul] at e
  rw [firstMoment_genericFiberPoint hM h, e, mul_one]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun v _ => hu (σ v) _))
private theorem bound_le {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have := Nat.cast_nonneg (α := ℝ) r
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (pow_nonneg this 4) hπ₀))
    (sq_nonneg (ϑ : ℝ)), mul_nonneg (mul_nonneg this (sub_nonneg.2 hπ)) (sq_nonneg (ϑ : ℝ))]
private theorem small_power_collision_bound {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π)
    (hπ : 80 * r ^ 3 * π ≤ 1) : 80 * r ^ m * π ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hm₀]
  · have : (r : ℝ) ^ m ≤ r ^ 3 := pow_le_pow_right₀ (by exact_mod_cast hr) hm
    nlinarith
private theorem two_mul_pi_le_one_of_cube_bound (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) : 2 * r * π ≤ 1 := by
  have := small_power_collision_bound one_ne_zero (by norm_num) hπ₀ hπ
  rw [pow_one] at this
  nlinarith [mul_nonneg (Nat.cast_nonneg r) hπ₀]
theorem expected_sample_defect_le (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (norm2 (genericFiberPoint hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, pairing2 (z i) (genericFiberPoint hM ν ϑ r z σ (ν i))) + chartDegreeWeight hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (expect_sample_score_le hM hTheta13 hν hz).trans (bound_le (by norm_num) (fiber_bound_nonneg hν) hπ)
theorem exists_sample_error_bound (L : EvaluationTransfer M hM) (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ)) {ξ : Filtration2 L.S} (hξ : L.IsStrictMinimizer ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (genericFiberPoint hM ν ϑ r z σ s) (L.evalAt s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := fiber_bound_nonneg hν
  obtain ⟨err, p, m, d⟩ := exists_uniform_sample_error_bound hTheta13 hν (two_mul_pi_le_one_of_cube_bound hπ₀ hπ) hz hξ
  exact ⟨err, p, m.trans (bound_le (by norm_num) hπ₀ hπ), d⟩
section Compare
variable {N : FiniteRankModel.{0} K} (hN : N.mass2 = 1) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A)
omit [Infinite K] in
private theorem dist_map_eq (x y : M.F) :
    dist (FiniteRankModel.mapFiltration φ hφ x) (FiniteRankModel.mapFiltration φ hφ y) = dist x y :=
  (FiniteRankModel.isometry_isoTransfer φ hφ).dist_eq x y
omit [Fintype ι] [Nonempty ι] in
private theorem sample_filtration_map (hTheta13 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (s : K) : genericFiberPoint hN ν ϑ r (fun i => FiniteRankModel.mapFiltration φ hφ (z i)) σ s =
      FiniteRankModel.mapFiltration φ hφ (genericFiberPoint hM ν ϑ r z σ s) := by
  rw [genericFiberPoint_of_injective hN h, genericFiberPoint_of_injective hM h, inducedGrading,
    LocalModels.support_genericFiber_map_le φ hφ (chartData3 (ν ∘ σ) h (component2 ϑ r z σ)) _ rfl
      (fun v => (Filtration2.map_indicator _ _ _ _).symm), ← FiniteRankModel.isoTransfer_smul]
  exact Filtration2.ext (funext fun a => rfl)
omit [Field K] [Infinite K] in
private theorem exists_injective_le_two_mul (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ} (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) :
    ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  by_contra! hNonzero
  have low : ∀ σ, 2 * B - 2 * B * badLocus ν σ ≤ f σ := fun σ => by
    by_cases h : Function.Injective (ν ∘ σ)
    · simp [badLocus, h, (hNonzero σ h).le]
    · simp [badLocus, h, h₀ σ]
  have e := Finset.expect_le_expect (s := Finset.univ) fun σ _ => low σ
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at e
  have b := mul_le_mul_of_nonneg_left (expect_badLocus_le (r := r) hν) hB.le
  have c := mul_le_mul_of_nonneg_left (small_power_collision_bound two_ne_zero (by norm_num) (fiber_bound_nonneg hν) hπ)
    hB.le
  nlinarith
private theorem dist_map_eval_le_of_discrete (L : EvaluationTransfer M hM) (L' : EvaluationTransfer N hN) (hTheta13 : 0 < ϑ)
    (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, IsDiscreteBounded (z i) ϑ (r * ϑ))
    (hz' : ∀ i, IsDiscreteBounded (FiniteRankModel.mapFiltration φ hφ (z i)) ϑ (r * ϑ)) {ξ : Filtration2 L.S} {compositeMap : Filtration2 L'.S}
    (hξ : L.IsStrictMinimizer ν ϑ z ξ) (hMinimizerMapped : L'.IsStrictMinimizer ν ϑ (fun i => FiniteRankModel.mapFiltration φ hφ (z i)) compositeMap) (s : K) :
    dist (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ξ)) (L'.evalAt s compositeMap) ≤ 7 * √r * ϑ := by
  obtain ⟨e₁, p₁, m₁, d₁⟩ := exists_sample_error_bound hM L hTheta13 hν hπ hz hξ
  obtain ⟨e₂, p₂, m₂, d₂⟩ := exists_sample_error_bound hN L' hTheta13 hν hπ hz' hMinimizerMapped
  have hB : (0 : ℝ) < 10 * r * ϑ ^ 2 := by
    have : (0 : ℝ) < ϑ := hTheta13
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  obtain ⟨σ, hσ, hf⟩ := exists_injective_le_two_mul hν hπ hB (f := fun σ => e₁ σ + e₂ σ)
    (fun σ => add_nonneg (p₁ σ) (p₂ σ)) (by simp only [Finset.expect_add_distrib]; linarith)
  have a₁ := d₁ σ hσ s
  have a₂ := d₂ σ hσ s
  rw [sample_filtration_map hM hN φ hφ hTheta13 hσ s] at a₂
  have hTriangle := dist_triangle (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ξ))
    (FiniteRankModel.mapFiltration φ hφ (genericFiberPoint hM ν ϑ r z σ s)) (L'.evalAt s compositeMap)
  rw [dist_map_eq, dist_comm (L.evalAt s ξ)] at hTriangle
  have hS : (7 * √(r : ℝ) * ϑ) ^ 2 = 49 * r * ϑ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  refine hTriangle.trans (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ϑ.coe_nonneg)).2
  rw [hS]
  nlinarith [sq_nonneg (dist (genericFiberPoint hM ν ϑ r z σ s) (L.evalAt s ξ) -
    dist (FiniteRankModel.mapFiltration φ hφ (genericFiberPoint hM ν ϑ r z σ s)) (L'.evalAt s compositeMap))]
end Compare
omit hM in
private theorem exists_nearby_discretized_minimizer {hM : M.mass2 = 1} (L : EvaluationTransfer M hM) (hTheta13 : (0 : ℝ) < ϑ)
    (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ)
    (hz : ∀ i, IsBoundedBy (z i) R) {ξ : Filtration2 L.S} (hξ : L.IsStrictMinimizer ν ϑ z ξ) :
    ∃ ζ, L.IsStrictMinimizer ν ϑ (fun i => (z i).discretize ϑ 0 hTheta13) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : mass2 (M.Sub Unit) = 1 := hM
  have h₂ := two_mul_pi_le_one_of_cube_bound (fiber_bound_nonneg hν) hπ
  obtain ⟨ζ, hζ, -⟩ := L.exists_strict_minimizer hν hTheta13 (R := r * ϑ) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ hTheta13.le]) _
    fun i => (discretize_isDiscreteBounded hTheta13 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.distBound2 hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using Filtration2.dist_discretize_le hTheta13 (z i) (θ := 0)
theorem evaluation_transfer_map_bound {N : FiniteRankModel.{0} K} (hN : N.mass2 = 1) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (L : EvaluationTransfer M hM)
    (L' : EvaluationTransfer N hN) (hTheta13 : 0 < ϑ) (hν : HasBoundedFibers ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (hz : ∀ i, IsBoundedBy (z i) R) {ξ : Filtration2 L.S}
    {compositeMap : Filtration2 L'.S} (hξ : L.IsStrictMinimizer ν ϑ z ξ)
    (hMinimizerMapped : L'.IsStrictMinimizer ν ϑ (fun i => FiniteRankModel.mapFiltration φ hφ (z i)) compositeMap) (s : K) :
    dist (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ξ)) (L'.evalAt s compositeMap) ≤ 9 * √r * ϑ := by
  have hThetaPos : (0 : ℝ) < ϑ := hTheta13
  have r₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith : 1 * (ϑ : ℝ) ≤ r * ϑ) hThetaPos
  have hR' : R ≤ r * ϑ := by linarith
  have hMapBounded : ∀ x : M.F, IsBoundedBy x R → IsBoundedBy (FiniteRankModel.mapFiltration φ hφ x) R := fun x hx =>
    ⟨(congrArg (φ.app Unit) hx.1).trans φ.app_top,
      fun a ha => (congrArg (φ.app Unit) (hx.2 a ha)).trans φ.app_bot⟩
  obtain ⟨ζ, hζ, hZetaNear⟩ := exists_nearby_discretized_minimizer L hThetaPos hν hπ hR' hz hξ
  obtain ⟨ζ', hζ', hZetaPrimeNear⟩ := exists_nearby_discretized_minimizer L' hThetaPos hν hπ hR'
    (z := fun i => FiniteRankModel.mapFiltration φ hφ (z i)) (fun i => hMapBounded _ (hz i)) hMinimizerMapped
  have c := dist_map_eval_le_of_discrete hM hN φ hφ L L' hTheta13 hν hπ ((Nat.cast_pos (α := ℝ)).1 (by linarith))
    (fun i => discretize_isDiscreteBounded hThetaPos (hz i) hR')
    (fun i => discretize_isDiscreteBounded hThetaPos (hMapBounded _ (hz i)) hR') hζ hζ' s
  have t := dist_triangle4 (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ξ)) (FiniteRankModel.mapFiltration φ hφ (L.evalAt s ζ))
    (L'.evalAt s ζ') (L'.evalAt s compositeMap)
  rw [dist_map_eq] at t
  have e₁ := (L.dist_evalAt_le s ξ ζ).trans hZetaNear
  have e₂ := (L'.dist_evalAt_le s ζ' compositeMap).trans ((dist_comm ζ' compositeMap).trans_le hZetaPrimeNear)
  have := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 r₁) hThetaPos.le
  linarith
end AuxiliaryTheory.PrimeCoordinates
