/- Reading edition
Proves a weight normalization step by decomposing given data into a generator and
transformation, then checking positivity, degree and weight conditions.
-/

import P.SurfaceInequalities.F.FrameReductionStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

theorem weight_normalization_step : GoodSplitIndependenceReduction := by
  intro hCriterion hAuxLemma F K _ _ _ _ _ _ n C X Y g ν l hX hY hC
  obtain ⟨G, T, h1, h2⟩ := hC
  obtain ⟨hc0, hD, hw⟩ := (hAuxLemma K X).2.2 Y
  have hcR : C.IsDefinedOver F (Y.D X.x) := fun γ hγ => by rw [(hCriterion F K n C).1 Y hY γ X.x, hX γ hγ]
  refine ⟨fun w j => G w j * Y.D X.x ^ w, T, fun w hwMem16 => ⟨(hw w).2.2 _ (G w) (h1 w hwMem16).1, fun j γ hγ => by
    rw [map_mul, map_pow, (h1 w hwMem16).2 j γ hγ, hcR γ hγ]⟩, fun v hv => ?_⟩
  obtain ⟨hA, hB⟩ := h2 v hv
  refine ⟨fun w hwMem16 a U ha hMemU => ?_, fun V hV => ?_⟩
  · obtain ⟨V, hV, hU⟩ := hA w hwMem16 a U ha hMemU
    refine ⟨V, hV, fun u hu => ?_⟩
    have hs : ∑ j, a j • (G w j * Y.D X.x ^ w) = (∑ j, a j • G w j) * Y.D X.x ^ w := by
      rw [Finset.sum_mul]; congr 1; funext j; rw [smul_mul_assoc]
    have e : (Y.D u / u) ^ w / ∑ j, a j • (G w j * Y.D X.x ^ w) = (X.D u / u) ^ w / ∑ j, a j • G w j := by
      rw [hD u, hs, mul_div_assoc, mul_pow, mul_comm (Y.D X.x ^ w),
        mul_div_mul_right _ _ (pow_ne_zero w hc0)]
    rw [e]; exact hU u hu
  · obtain ⟨θ, hThetaSpec, hThetaProp, hThetaLeG, hThetaMem⟩ := hB V hV
    have hwTheta := (hw 1).2.1 _ θ hThetaProp
    rw [pow_one] at hwTheta
    refine ⟨θ * Y.D X.x, mul_ne_zero hThetaSpec hc0, hwTheta, fun w hwMem16 j => ?_, fun hT => ?_⟩
    · rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact hThetaLeG w hwMem16 j
    · obtain ⟨h3, h4⟩ := hThetaMem hT
      refine ⟨fun w hwMem16 j => ?_, fun j hj => (hw 2).2.1 _ _ (h4 j hj)⟩
      rw [mul_pow, mul_div_mul_right _ _ (pow_ne_zero w hc0)]; exact h3 w hwMem16 j

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
