/- Reading edition
Combines the supplied existence statements for two auxiliary scalars in a valuation
comparison involving a family, a derivation, and approximation data.
-/

import P.Arithmetic.S.SpecializationValueCalculus

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly
open FrameCrossProducts

theorem valuation_comparison_of_gamma_tau (h : HypWithGeneralPosition) : UniformSizePowerBound := by
  intro K L _ _ _ _ Φ d S W U hW hUSpec
  obtain ⟨γ, g⟩ := h.existsGamma K L Φ d S
  obtain ⟨τ, c⟩ := h.existsTau K L Φ d S W hW
  obtain ⟨y, n, -, e⟩ := c U fun a => (hUSpec a).2
  obtain ⟨m, hm, V, s, hsSpec, u, r⟩ := Φ.isAmple ⊤ y trivial
  obtain ⟨v, hvSpec⟩ := ex (isUnitAt_of_specializes n.1 u).2.1
  refine ⟨m, hm, v * γ y ^ m, γ y, size g n, by rw [map_mul, valuation_eq_one6 n u hvSpec, one_mul, map_pow], fun U' c' => ?_⟩
  obtain ⟨z, n', sp, -⟩ := c U' c'
  refine ⟨γ z, size g n', ?_⟩
  have w := mul hvSpec (pow ((g y n.1).2.1 z n'.1) m)
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (weight_ne_zero (pointed_family_compatibility _).2.1 y))] at w
  have := (U'.valuation_le_one_iff _).2 (mem_of_support_monomials_mem2 (n'.2 _ (r z (sp.mem_open V.2 (e hUSpec ▸ hsSpec))).1) w)
  rwa [div_pow, ← mul_div_assoc, map_div₀, map_pow,
    div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using (g z n'.1).1)) _)] at this

end ArithmeticCore.Pipeline.Localization5
