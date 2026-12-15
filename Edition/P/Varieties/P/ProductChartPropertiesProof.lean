/- Reading edition
Shows that product manifolds carry charts given coordinatewise by the factor charts, with
compatible size bounds, deducing these properties from the bundled prime selection
hypotheses.
-/

import P.Varieties.B.BlockDiagonalCoordinateMaps
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties2.OperatorModel
open primeSelection2 in
theorem product_chart_properties : ChartAnalysisLaws → ProductChartProperties := fun _ n r X Y π hp => by
  have chartAt_pair : ∀ y, IsProductChart2 π (fun i => chartAt (E n) (π y i)) (chartAt (E (r * n)) y) := hp.chartAt_pair
  refine ⟨fun c => ⟨⟨_, mk_isProductChart π c⟩, fun c' h hc => ⟨holomorphic chartAt_pair h hc, fun y hy w => ?_⟩⟩,
    fun ν => ⟨fun y => blockOp fun i => ν (π y i), fun c c' W y h hl => ?_, fun a ha y w => ?_⟩⟩
  · rw [(chart_derivs_blockDiag chartAt_pair h hc hy).1, (chart_derivs_blockDiag chartAt_pair h hc hy).2]
    exact ⟨rfl, rfl⟩
  · replace h : IsProductChart2 π c c' := h
    have hc := fun i => (hl i).1
    have hy := h.mem_productChart_source.2 fun i => (hl i).2.1
    refine ⟨holomorphic chartAt_pair h hc, hy, (h.ev hy fun i => (hl i).2.2).mono ?_⟩
    rintro _ ⟨x, hx, rfl, q⟩
    have e : chartEndo (fun y => blockOp fun i => ν (π y i)) c' (c' x) = blockOp fun i => chartEndo ν (c i) (c i (π x i)) := by
      unfold chartEndo
      rw [(chart_derivs_blockDiag chartAt_pair h hc hx).1, (chart_derivs_blockDiag chartAt_pair h hc hx).2, c'.left_inv hx, blockDiag_comp, blockDiag_comp]
      exact congrArg blockOp (funext fun i => by rw [(c i).left_inv (h.mem_productChart_source.1 hx i)])
    rw [e]
    simp only [← h.at hx] at q ⊢
    refine ⟨contDiffAt_blockwise fun i => (q i).1, ?_⟩
    have f := (hasFDerivAt_blockwise (𝕜 := ℝ) fun i => (q i).1.differentiableAt (by simp)).fderiv
    refine Eq.trans ?_ (congrArg complexLinearPart3 f).symm
    rw [complexLinearPart_blockDiag, complexLinearPart_blockDiag, funext fun i => (q i).2]
  · rw [hp.g, hp.g, complexLinearPart_blockDiag, blockOp_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [blockSplit_join]; exact ha _ _
end ProjectiveVarieties2.OperatorModel
