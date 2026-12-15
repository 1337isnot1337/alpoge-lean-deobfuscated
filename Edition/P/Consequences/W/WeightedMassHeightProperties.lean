/- Reading edition
Combines nonnegativity, coordinate and coefficient height estimates, and invariance under
rescaling and field embeddings into the weighted mass height properties.
-/

module
public import P.Consequences.W.WeightedMassBasicProperties
public import P.Consequences.N.NormalizedHeightUnderFieldExtension
public import P.Consequences.W.WeightedMonomialHeightEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2

theorem weighted_mass_height_properties : WeightedMassHeightProperties := by
  obtain ⟨C, hC, h⟩ := weighted_mass_height_bounds
  refine ⟨C, hC, fun F _ _ a b x y hy hΔ => ⟨weightedMass_nonneg a b x, (h F a b x y hy hΔ).1,
    fun u hu => weightedMass_scale_invariant hu a b x, (h F a b x y hy hΔ).2, fun E _ _ f => ?_⟩⟩
  have h := normalized_log_height_map_eq f ![x ^ 6, a ^ 3, b ^ 2]
  have hf : f ∘ ![x ^ 6, a ^ 3, b ^ 2] = ![f x ^ 6, f a ^ 3, f b ^ 2] := by
    ext i; fin_cases i <;> simp
  rw [hf] at h
  simp only [weightedPointHeight2]
  rw [mul_comm (12 : ℝ), mul_comm (12 : ℝ), ← div_div, ← div_div, h]

end ArithmeticResults.Integral
