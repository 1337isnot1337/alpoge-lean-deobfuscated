/- Reading edition
Establishes the pairing condition for two collections of lattice and group data by
identifying their common parameter and obtaining a witnessing map.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.T.ThetaEmbeddingProducts
set_option autoImplicit false

theorem CanonicalHeights2.P.pairing5 : CanonicalHeights2.TensorProductThetaEmbedding := by
  intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' hPrimeMap y' F' hPrimeAux
  subst hPrimeAux
  obtain ⟨Φ, hΦ⟩ := CanonicalHeights2.P.ThetaEmbeddingProducts.split g g'
  obtain ⟨H₂, s⟩ := CanonicalHeights2.P.ThetaEmbeddingProducts.exists_product_embedding_data Φ (⟨⟨ϑ, F.hTheta30, F.ne, F.val⟩⟩ : CanonicalHeights2.Scheme2 e' Λ u H y)
    (⟨⟨hPrimeMap, F'.hTheta30, F'.ne, F'.val⟩⟩ : CanonicalHeights2.Scheme2 e' Λ' u' H' y')
  refine ⟨_, _, H₂, CanonicalHeights2.P.ThetaEmbeddingProducts.base_product Φ F.base F'.base, s, fun z z' => ⟨?_, fun p => ?_⟩⟩
  · rw [CanonicalHeights2.P.ThetaEmbeddingProducts.mem_product_lattice_iff, hΦ]
  · rw [CanonicalHeights2.P.ThetaEmbeddingProducts.mem_product_level_iff, hΦ]
