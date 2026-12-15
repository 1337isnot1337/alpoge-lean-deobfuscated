/- Reading edition
Combines imported existence results for a transcendental element and an extension of Ω⟮z⟯
to deduce a further statement about valued function fields, under hypotheses that are only
named here.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem function_field_reduction_assembly : GaussPointsFiniteStep := by
  intro hR hE hG hL L Ω F _ _ _ _ _ b hb z hz _
  obtain ⟨w₀, h₀⟩ := hR L Ω F b hb z hz
  obtain ⟨w, hw⟩ := hE Ω⟮z⟯ F w₀
  have h : IsGaussValuation2 b w z := fun c =>
    ⟨(hw (algebraMap Ω _ c)).trans (h₀ c).1, (hw (AdjoinSimple.gen Ω z - algebraMap Ω _ c)).trans (h₀ c).2⟩
  have g := hG L Ω F b hb w z h
  obtain ⟨n, v, hvSpec, hl⟩ := hL L Ω F b hb Ω⟮z⟯ _ g.1
  exact ⟨n, v, hvSpec, fun w' => (g.2.1 w').trans (hl w')⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
