/- Reading edition
Combines branch norm agreement with controlled approximations to show scaled basis
elements lie in the weighted section sets and scaled sections lie in their integral span.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem local_scaling_estimate : InfiniteDepthScalingReduction := by
  intro T h1 L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb w n e δ κ hw hκ ⟨n1, hNOneSpec⟩
  have hFormAt := h1 L Ω F t₀ hB X β hg s b hb w hw
  refine ⟨fun j => ?_, fun q hq => ?_⟩
  · have m : κ • e j ∈ X.R w 0 := n1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have := (hNOneSpec (Pi.single j κ)).2
    rw [show ∑ i, (Pi.single j κ : Fin n → Ω) i • e i = κ • e j by simp [Pi.single_apply], hFormAt _ m] at this
    refine ⟨m, NNReal.coe_le_coe.mp (this.trans (le_trans ?_ hκ))⟩
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)) (Real.exp_pos _).le
    by_cases h : i = j <;> simp [h, valuationReal]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (n1 ▸ hq.1)
    rw [Finset.smul_sum]
    refine sum_mem_integral_span _ _ fun i _ => smul_smul κ (a i) (e i) ▸ smul_mem_integral_span ?_ (subset_integralSpan ⟨i, rfl⟩)
    have := (le_ciSup (Finite.bddAbove_range fun i => valuationReal β.1 (a i)) i).trans (hNOneSpec a).1
    rw [hFormAt _ hq.1] at this
    rw [map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (this.trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (NNReal.coe_le_coe.mpr hq.2))) (NNReal.coe_nonneg _)).trans hκ

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
