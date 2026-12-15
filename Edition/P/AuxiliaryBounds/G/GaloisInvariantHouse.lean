/- Reading edition
Proves that the house of an algebraic number, the maximum absolute value over complex
embeddings, is unchanged by any Galois automorphism, including when acting on algebraic
integers.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.TransferCost
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem house_galois_le (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) ≤ NumberField.house x := by
  unfold NumberField.house
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro φ
  rw [NumberField.canonicalEmbedding.apply_at]
  exact NumberField.norm_embedding_le_house x (φ.comp τ.toRingEquiv.toRingHom)

theorem house_galois_eq (τ : L ≃ₐ[ℚ] L) (x : L) :
    NumberField.house (τ x) = NumberField.house x := by
  refine le_antisymm (house_galois_le τ x) ?_
  simpa using house_galois_le τ.symm (τ x)

theorem house_galois_smul_integer_eq (τ : L ≃ₐ[ℚ] L) (u : 𝓞 L) :
    NumberField.house (((τ • u : 𝓞 L)) : L) = NumberField.house (u : L) := by
  have h : (((τ • u : 𝓞 L)) : L) = τ (u : L) := rfl
  rw [h, house_galois_eq]

end ZeroEstimates.Field.Quantitative2.TransferCost
