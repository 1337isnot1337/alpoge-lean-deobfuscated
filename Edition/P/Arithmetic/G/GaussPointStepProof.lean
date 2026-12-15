/- Reading edition
Proves the Gauss point step from the ground hypothesis by splitting into a pointwise
nonvanishing derivative claim and a statement about submodules indexed by a chart.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem gauss_point_step : GaussPointStep := by
  intro G L Ω F _ _ _ _ _ _ t hB X b
  refine ⟨fun w z h => ?_, fun S V hV i => ?_⟩
  · have hz : X.D z ≠ 0 := by
      obtain ⟨D, hD⟩ := G.saturated_of_lift_base.valMul2 Ω F z fun e he => by
        have := (h e).2
        rw [he, sub_self, map_zero] at this
        exact absurd (this ▸ le_max_left _ _) (by simp)
      intro h0
      rw [G.saturated_of_lift_base.valInv Ω F X.D D X.x X.hD] at hD
      simp [h0] at hD
    refine ⟨hz, fun f => ?_⟩
    rw [div_eq_inv_mul]
    exact (G.taylorGaussNorm L Ω F t hB b w z h).2.1 (((X.D z)⁻¹ • X.D).restrictScalars ℤ) (fun c => by simp) (by simp [hz]) f
  · have hRedBound : ∀ f, V.v i f ≤ 1 → (∀ c, V.red i f ≠ algebraMap L (S.K i) c) → IsGaussValuation2 b.1 (V.v i) f := by
      intro f hf hn c
      refine ⟨hV.ext i c, ?_⟩
      rcases le_or_gt (b.1 c) 1 with hc | hc
      · obtain ⟨l, hl⟩ := (G.degreeSub.mean L Ω t hB).residue b c hc
        have hc' : V.v i (algebraMap Ω F c) ≤ 1 := by rwa [hV.ext]
        rw [max_eq_left hc, hV.val_eq_one_iff_reduce_ne_zero (hV.val_sub_le_one2 hf hc'), hV.red_sub hf hc',
          hV.reduce_algebraMap_of_close (b.valuation_algebra_map_le_one12 l) hl]
        exact sub_ne_zero.2 (hn l)
      · rw [max_eq_right hc.le, Valuation.map_sub_eq_of_lt_right, hV.ext]
        rw [hV.ext]
        exact hf.trans_lt hc
    have first := hRedBound _ (hV.frame i).1 fun c h => by
      have := (S.X i).hD
      rw [← (hV.frame i).2, h] at this
      simp at this
    exact ⟨first, (G.taylorGaussNorm L Ω F t hB b _ _ first).1, hRedBound⟩

end ArithmeticCore.ValuedFunctionFields.LocalData
