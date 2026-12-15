/- Reading edition
Computes the real determinant of complex multiplication and integrates weighted fiber sums
for holomorphic maps with nowhere vanishing derivative using the squared derivative norm.
-/

import P.GeometricBounds.A.AreaFormulaForLocallyInjectiveMaps

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.FiberIntegration
open Hyperbolic2 (ComplexVec normSq2)

theorem real_det_complex_mul_eq_norm_sq (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ c := by
    ext
    simp [mul_comm]
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

theorem complex_fiber_sum_area_formula {f : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O)
    (hf' : ∀ s ∈ O, deriv f s ≠ 0) {h : ℂ → ℝ≥0∞} (hh : ContinuousOn h O) :
    (Measurable fun z => ∑' s : ↥(O ∩ f ⁻¹' {z}), h s) ∧
      ∫⁻ z, ∑' s : ↥(O ∩ f ⁻¹' {z}), h s = ∫⁻ s in O, h s * ‖deriv f s‖ₑ ^ 2 := by
  have hd : ∀ s ∈ O, HasStrictDerivAt f (deriv f s) s := fun s hs =>
    (hf.analyticAt (hO.mem_nhds hs)).hasStrictDerivAt
  have hi : ∀ s ∈ O, ∃ V ∈ 𝓝 s, InjOn f V := fun s hs =>
    ⟨_, (hd s hs).eventually_left_inverse (hf' s hs), fun a ha b hb e => by
      rw [← ha.out, ← hb.out, e]⟩
  obtain ⟨hm, he⟩ := fiber_sum_area_formula_of_locally_inj volume hO.measurableSet
    (fun s hs => (hd s hs).hasDerivAt.hasFDerivAt.restrictScalars ℝ) hi hh.domRestrict.measurable
  refine ⟨hm, he.trans (lintegral_congr fun s => ?_)⟩
  rw [real_det_complex_mul_eq_norm_sq, abs_of_nonneg (by positivity), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, mul_comm]

end ArithmeticCore.MilnorWood2.ChartCover2.FiberIntegration
