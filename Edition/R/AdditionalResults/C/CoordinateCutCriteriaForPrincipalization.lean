/- Reading edition
Combines the smooth coordinate cut criterion and both block inclusion results with
comparison hypotheses to establish a property of the construction induced by
principalization.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateSubspacesFromSmoothEquations
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.A.AffineOriginAndBlockInclusionIdeals
import R.AdditionalResults.S.StableAffineEmbeddingIndependence
import R.AdditionalResults.H.HomogeneousAffineEmbeddings
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem smooth_coordinate_cut_criterion : SmoothCoordinateCutCriterion.{u} := by
  intro k _ X X' q _ τ _ c h
  exact locally_coordinate_of_smooth_equations q τ c h

theorem block_cuts_of_affine_projection_smooth (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    BlockInclusionCoordinateCuts.{u} := by
  intro k _ n m
  exact ⟨smooth_coordinates_leftBlockInclusion hSmooth31 k n m, smooth_coordinates_rightBlockInclusion hSmooth31 k n m⟩

theorem principalization_coordinate_criterion (algorithm3 : PrincipalizationAlgorithm.{u})
    (hAlg : PrincipalizationRequirements algorithm3) (hw : inducesBlowups algorithm3) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hcmp : StableAffineEmbeddingEquivalence.{u}) :
    (inducedReducedAlgorithm algorithm3 hw).IsIndependentOfEmbedding :=
  induced_embedding_independence algorithm3 hAlg hw hSmooth31 hcmp
    smooth_coordinate_cut_criterion (block_cuts_of_affine_projection_smooth hSmooth31)

end SchemeGeometry

end
