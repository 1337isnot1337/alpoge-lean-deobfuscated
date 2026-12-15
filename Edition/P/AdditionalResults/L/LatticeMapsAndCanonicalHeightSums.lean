/- Reading edition
Combines height comparison and algebraic hypotheses to construct group homomorphisms from
lattice maps and establish additivity of canonical heights for paired coordinates.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.T.ThetaEmbeddingProducts
set_option autoImplicit false

open Matrix in
theorem CanonicalHeights2.P.lattice_maps_and_height_additivity (hk : CanonicalHeights2.ProjectiveHeightLaws) (theta_height_consequence_of_comparison : CanonicalHeights2.ThetaCanonicalHeightApproximation) (canonical_height_le_of_form_relation : CanonicalHeights2.CanonicalHeightComparisonOfForms) (alg : CanonicalHeights2.ThetaAlgebraicityFromTorsion) : CanonicalHeights2.ThetaPullbackAndHeightAdditivity := by
  refine ⟨?_, ?_⟩
  · intro g I G _ _ e Λ u H ϑ y F g' I' G' _ _ e' Λ' u' H' thetaPrime y' F' hPair N hN
    subst hPair
    obtain ⟨f, hf⟩ := CanonicalHeights2.P.ThetaEmbeddingProducts.hom F.base F'.base N hN fun z a m => by
      obtain ⟨c, η, k⟩ := alg g G e' Λ u F.base I I' H _ ϑ (fun z => thetaPrime (N *ᵥ z)) y F.hTheta30 (CanonicalHeights2.P.ThetaEmbeddingProducts.theta_type_pullback F'.hTheta30 N hN)
        (fun z => ⟨F.ne z, F'.ne _⟩) F.val F.inj (fun z n hn l => by
          obtain ⟨a', ha'⟩ := F'.base.tor (N *ᵥ z) n hn (by
            have k := hN _ l
            have k' : N *ᵥ (n • z) = n • N *ᵥ z := map_nsmul (Matrix.mulVecLin N) n z
            rwa [k'] at k)
          obtain ⟨c, hc⟩ := F'.val _ _ ha'
          exact ⟨c, _, hc⟩) z a m
      exact F'.all _ c η k
    exact ⟨f, hf, CanonicalHeights2.P.ThetaEmbeddingProducts.embedding_data_pullback ⟨⟨thetaPrime, F'.hTheta30, F'.ne, F'.val⟩⟩ N hN f hf⟩
  · intro g G _ e Λ u B I I' _ _ H H' y y' s s'
    exact ⟨CanonicalHeights2.P.ThetaEmbeddingProducts.embedding_data_tensor s s', CanonicalHeights2.P.ThetaEmbeddingProducts.canonical_height_eq_and_tensor_add hk theta_height_consequence_of_comparison canonical_height_le_of_form_relation B s s'⟩
