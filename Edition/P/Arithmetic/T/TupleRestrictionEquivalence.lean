/- Reading edition
Combines hypotheses on centers, bounds and base fields to establish both directions of a
restriction criterion for tuples on an adapted model.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

theorem tuple_restriction_of_center_and_bounds : LocalGlobalAgreementStep := by
  intro centre fixed_of_congr_three orderExpansion hInput logDerivativeControl baseField
    L K _ _ _ _ X Δ n p m τ f hΔ
  constructor
  · rintro ⟨hp, hr, ht⟩
    refine ⟨hp, hr, fun i O hO => ?_⟩
    obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
    obtain ⟨z, ι, hzSpec19, hRowSpec⟩ := ht i b q hq
    exact hInput L K X Δ n p m b q z ι _ O hΔ.2.2.1 hzSpec19 hRowSpec hsub
  · intro hF
    obtain ⟨E, τ₀, f₀, hE, -, hDescends, hτ, hf⟩ := baseField L K X Δ p m τ f hF
    obtain rfl : (fun a => (τ₀ a : K)) = τ := funext hτ
    obtain rfl : (fun i => (f₀ i : K)) = f := funext hf
    obtain ⟨Y, -, hY⟩ := fixed_of_congr_three L K X E hΔ.2.1 hE
    refine ⟨hF.1, hF.2.1, fun i b q hq => ?_⟩
    obtain ⟨z, ι, hzSpec19⟩ := hΔ.2.2.2 b q hq
    exact ⟨z, ι, hzSpec19, orderExpansion L K X Δ n p m E Y τ₀ (f₀ i) b q z ι hΔ hY hDescends
      (logDerivativeControl L K X Δ p m E Y τ₀ f₀ ⟨τ₀, hDescends⟩ hF i) hq hzSpec19⟩

end ArithmeticCore.PluriformRegularity
