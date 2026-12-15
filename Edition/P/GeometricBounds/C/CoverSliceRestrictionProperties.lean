/- Reading edition
Shows that restricting a finite cover to a slice with nonzero discriminant preserves
holomorphic functions, regular functions, and regular weights, and proves mutual additive
comparability between the ambient and slice growth weights.
-/

import P.GeometricBounds.G.GenericHyperplaneSlices

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace SliceProperties

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X (n + 1)} {a : ComplexVec (n + 1)}

theorem holomorphic_slice (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.IsRegularAlong f) :
    (U.slice a).IsRegularAlong f := by
  refine ((sh n X _ (slice_isFiniteCover sh hU ha)).2.2.2.2.1 f).2 fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (mem_slice_domain_iff U a x).1 hx
  obtain ⟨r, hr, σ, hσ, e⟩ := exists_local_section_ball sh hU hxU
  refine ⟨_, _, local_section_comp_affine_graph U a hσ, ?_, ?_, ?_⟩
  · rw [mem_preimage, hx']
    exact mem_ball_self hr
  · rw [Function.comp_apply, hx', e]
  · exact (hf _ _ hσ).comp (differentiable_affine_graph a).differentiableOn fun _ hz => hz

theorem regular_slice (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.IsRegularFunction f) :
    (U.slice a).IsRegularFunction f := by
  obtain ⟨b, C, hC, h⟩ := (regular_bound_eventually hf).exists
  obtain ⟨K, hK, hle⟩ := exists_affine_graph_growth_bound a
  refine regular_of_growth_bound (holomorphic_slice sh hU ha hf.1) (a := b) (m := b * (U.Δ.totalDegree + 1))
    (C := C * K ^ (b * (U.Δ.totalDegree + 1))) fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (mem_slice_domain_iff U a x).1 hx
  rw [eval_slice_delta, hx', mul_assoc, ← mul_pow]
  refine (h x hxU).trans ?_
  have := hle ((U.slice a).p x)
  rw [hx'] at this
  gcongr
  exact (one_add_sum_norm_sq_pos _).le

theorem regular_weight_slice (sh : BranchedDomainBasicProperties) (hU : U.IsFiniteCover) (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (hB : U.IsLogSumOfSquares B) :
    (U.slice a).IsLogSumOfSquares B := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, W, fun i => regular_slice sh hU ha (hW i), fun x hx => h x hx.1⟩

omit [TopologicalSpace X] in
theorem alpha_le_slice_alpha : (U.slice a).Le U.α (U.slice a).α := by
  obtain ⟨K, hK, hle⟩ := exists_affine_graph_growth_bound a
  refine ⟨Real.log K, fun x hx => ?_⟩
  have := hle ((U.slice a).p x)
  rw [((mem_slice_domain_iff U a x).1 hx).2] at this
  rw [BranchedDomain.α, BranchedDomain.α, add_comm _ (Real.log K),
    ← Real.log_mul (one_pos.trans_le hK).ne' (one_add_sum_norm_sq_pos _).ne']
  exact Real.log_le_log (one_add_sum_norm_sq_pos _) this

omit [TopologicalSpace X] in
theorem slice_alpha_le_alpha : (U.slice a).Le (U.slice a).α U.α := by
  refine ⟨0, fun x hx => ?_⟩
  have := sum_norm_sq_le_affine_graph a ((U.slice a).p x)
  rw [((mem_slice_domain_iff U a x).1 hx).2] at this
  rw [add_zero]
  exact Real.log_le_log (one_add_sum_norm_sq_pos _) (by linarith)

end SliceProperties

end ArithmeticCore.MilnorWood2.ChartCover2
