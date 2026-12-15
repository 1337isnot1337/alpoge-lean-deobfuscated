/- Reading edition
Proves that the chart data predicate on a base frame is eventually transferred along
families of field homomorphisms that are compatible with places.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.F.FrameAndSpecializationLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem eventually_normalized_frame_data : FrameTransferOfBoxEstimates := by
  intro sp I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z s b e hf
  obtain ⟨j, l, l', h1, h2, h3⟩ := hf.x
  have hb (w : ℕ) (hw : w ∈ auxiliaryWeights n₀ n₁) : ∀ᶠ i in U, IsSectionBasis (X i) w (fun j => Φ i (e w j)) ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
        ∀ a j, weightedFiberMoment (X i) (fun j => Φ i (z j)) (J j) (Φ i (e w a)) = if a = j then 1 else 0 := by
    obtain ⟨h4, J, h5, hBasisSpec⟩ := hf.basis w hw
    filter_upwards [(sp.forms2 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w).2 (hf.genus2 ▸ hf.low.1)
      (by have := mem_weights_bounds hf.low.2.1 hf.low.2.2 hw; omega) _ _ h4,
      eventually_all.mpr fun j => eventually_natCast_not_mem_range_iff hl.const b (J j).1, eventually_map_ite_one_zero hl.const, eventually_all.mpr fun a =>
      eventually_all.mpr fun j => (sp.bounds10 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z (J j) (e w a)] with i a1 a2 a3 hEval64
    exact ⟨a1, J, fun j => ⟨(h5 j).1, (a2 j).mpr (h5 j).2⟩, fun a j => by rw [hEval64, hBasisSpec, a3]⟩
  filter_upwards [(eventually_all_finset _).mpr hb, (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2, hX,
    eventually_map_shifted_inv_sub hl (z j) l l', (sp.selection4 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1,
    eventually_all.mpr fun j => hl.const.eventually_ne_zero2 (hf.ne j), eventually_index_weight_eq sp hl hX] with i a1 a2 a3 hEval64 hBranchIff2 hGrowth10 a7
  refine ⟨hf.low, a2.trans hf.genus2, ⟨j, l, l', h1, h2, by rw [a3, h3, hEval64]⟩, hBranchIff2.mpr hf.branch, hGrowth10, ⟨?_, hf.vanishing_weights.2⟩, a1⟩
  have := hf.vanishing_weights.1
  rwa [IsEvaluationBound, ← a7] at this

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
