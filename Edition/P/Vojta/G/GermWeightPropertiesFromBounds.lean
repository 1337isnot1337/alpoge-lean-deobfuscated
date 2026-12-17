/- Reading edition
Assembles imported weighted monotonicity, germ coordinate and derivation bounds,
weighted evaluation from size bounds, and local realizability from admissibility to
establish weight and local realizability properties for germs.
-/

module
public import P.Vojta.G.GermSizeAndExtensionStatements
import P.Vojta.W.WeightedGermMonotonicity
import P.Vojta.G.GermCoordinateAndDerivationBounds
import P.Vojta.G.GermDerivationBasisExpansion
import P.Vojta.W.WeightedPolynomialEvaluationClosure
import P.Vojta.N.NonvanishingOfSizedGermValues
import P.Vojta.R.ReciprocalPolynomialGermBounds
import P.Vojta.S.SmallRelationWithSimpleRoot
import P.Vojta.P.PolynomialRelationChainRule
import P.Vojta.G.GermDerivativeSizeClosure
import P.Vojta.A.AdmissibleSpecializationRestriction
import P.Vojta.A.AdmissibilityImpliesLocalRealizability

@[expose] public section

namespace ArithmeticCore.V.AtlasAssembly

theorem germ_weight_properties_of_bounds : GermPropertiesReduction := by
  intro hInv hGood F _ _ 𝒢 a X L
  have hAux := derivation_expansion_of_extensionality hInv
  have hWeightedEvaluation := weighted_evaluation_of_size_bounds hGood
  refine ⟨fun X' L' f h₁ h₂ h₃ hf ↦ weighted_monotonicity F 𝒢 X L X' L' f h₁ h₂ h₃ hf,
    fun hX ↦ germ_coordinate_bounds F 𝒢 X L hX, hAux F 𝒢,
    fun ι _ y P h₁ h₂ h₃ h₄ h₅ h₆ ↦ hWeightedEvaluation F 𝒢 a X L ι y P h₁ h₂ h₃ h₄ h₅ h₆, ?_,
    fun f v h₁ h₂ h₃ ↦ weighted_derivative_of_relation weighted_monotonicity germ_coordinate_bounds hAux hWeightedEvaluation val_ne_zero_of_locally_realizable
      weighted_inverse_of_val_ne_zero exists_small_simple_relation derivation_of_polynomial_relation F 𝒢 a X L f v h₁ h₂ h₃, ?_⟩
  · intro f hR hf
    have hX : 1 ≤ X := le_trans (by norm_num) hR.2.2.1
    have hValNeZero := val_ne_zero_of_locally_realizable F 𝒢 a X L f hR hf
    exact ⟨hValNeZero, weighted_inverse_of_val_ne_zero F 𝒢 X L f hX hf hValNeZero⟩
  · intro L' J hD
    refine ⟨(admissible_specialization_restrict F 𝒢 a X L L' J hD).1, fun a₁ L₁ L₁' h₁ h₂ h₃ ↦
      ⟨fun h₄ ↦ (admissible_specialization_restrict F 𝒢 a X L L' J hD).2 a₁ L₁ L₁' h₁ h₂ h₃ h₄,
        fun k hk ↦ (locally_realizable_of_admissible3 F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).1 hk,
        fun k hk ↦ (locally_realizable_of_admissible3 F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).2 hk⟩⟩

end ArithmeticCore.V.AtlasAssembly
