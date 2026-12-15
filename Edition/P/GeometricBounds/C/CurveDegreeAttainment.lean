/- Reading edition
Shows on one dimensional finite covers that a boundary weight satisfies a degree predicate
for its associated degree, and assembles chart and regularity facts into the packaged
curve statement.
-/

import P.GeometricBounds.N.NonnegativeWeightDegree

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace CurveDegree

theorem curve_degree_property (polynomialGrowth2 : RegularFunctionFacts) (en : CuspChartsExist) (el : CuspChartFacts) {X : Type} [TopologicalSpace X]
    {C : BranchedDomain X 1} (hC : C.IsFiniteCover) {φ : X → ℝ} (hφ : C.IsAdmissibleFunction φ) : C.HasLogarithmicFiberSumGrowth φ (C.degree3 φ) := by
  obtain ⟨k, β, e, σ, r, hE⟩ := en X C hC
  obtain ⟨-, -, -, horder, hDiscEvalNeZero, -⟩ := el X C k β e σ r hC hE
  choose a ha using fun i => horder φ i hφ
  have h := hDiscEvalNeZero φ a ((polynomialGrowth2 1 X C hC).2.2.2.2.2.2.2.2 φ hφ).1 ha
  rwa [degree_eq_of_has_degree hC.1 h]

end CurveDegree

open CurveDegree in
theorem curve_degree_result : ReductionFromCuspChartsAndRegularity := by
  intro sh _ polynomialGrowth2 en el X _ C hC
  refine ⟨fun _ _ => degree_eq_of_has_degree hC.1, degree_eq_of_has_degree hC.1 (hasDegree_base_weight sh hC), fun f hf h₀ => ?_, fun B hB => ?_,
    fun φ hφ => ?_⟩
  · obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_ne_zero hC.1
    have hSomeNeNone : MvPolynomial.eval (fun _ => ξ 0) C.Δ ≠ 0 := by
      rwa [show (fun _ : Fin 1 => ξ 0) = ξ from funext fun i => congrArg ξ (Subsingleton.elim _ _)]
    exact degree_eq_of_has_degree hC.1 (log_norm_sq_regular_has_degree_zero sh polynomialGrowth2 hC hf hSomeNeNone fun x hx => h₀ x hx.1).1
  · exact degree_nonneg_of_bounded_derivations sh polynomialGrowth2 hC hB (curve_degree_property polynomialGrowth2 en el hC (Submodule.subset_span hB))
  · have h := curve_degree_property polynomialGrowth2 en el hC hφ
    refine ⟨h, fun c => degree_eq_of_has_degree hC.1 (hasDegree_smul hC c h), fun ψ hψ => ?_, fun X' _ π d hπ =>
      degree_eq_of_has_degree (C := C.pull π) hC.1 (hasDegree_pull hC h hπ)⟩
    have h' := curve_degree_property polynomialGrowth2 en el hC hψ
    exact ⟨degree_eq_of_has_degree hC.1 (hasDegree_add hC h h'), fun ⟨_, hc⟩ =>
      degree_le_of_pointwise_le sh hC h h' finite_empty fun _ _ x hx => hc x hx.1⟩

end ArithmeticCore.MilnorWood2.ChartCover2
