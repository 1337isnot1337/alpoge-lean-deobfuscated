/- Reading edition
Establishes that the affine resolution rule built from the principalization algorithm is
compatible with open immersions, étale covers, field extensions and smooth morphisms of
fixed relative dimension.
-/

import Mathlib
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.E.EventualAffineEmbeddingEquations
import R.AdditionalResults.C.CoordinateCutCriteriaForPrincipalization
import R.AdditionalResults.I.InducedAlgorithmBaseChangeCompat
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.I.InducedAlgorithmBasicProperties
import R.AdditionalResults.S.SmoothLocalEquationsForGraphExtensions
import R.AdditionalResults.L.LiftedJacobianDeterminantEvaluation
import R.AdditionalResults.H.HomogeneousEmbeddingSelectorCompatibility
import R.AdditionalResults.E.EmbeddingSelectorChartCompatibility
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem affine_smooth_auxiliary_holds (hSmooth31 : AffineSpaceProjectionSmooth.{u}) :
    EventualAffineEmbeddingProperty.{u} :=
  local_equations_of_graph_hypothesis hSmooth31 smooth_jacobian_basic_open

theorem affine_rule_open_compat_of_aux
    (A : PrincipalizationAlgorithm.{u})
    (hAlg : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hex : affineTotalStepsAreBlowups A hClosedEmbed hBoundary5 hSmooth31)
    (hcmp : StableAffineEmbeddingEquivalence.{u}) (hS : EventualAffineEmbeddingProperty.{u}) :
    AffineOpenImmersionCompatibility (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex) := by
  have h := with_selector_open_immersion_compat (inducedReducedAlgorithm A hw)
    (homogeneousAffineEmbeddingSelector hClosedEmbed hBoundary5 hSmooth31)
    (principalization_coordinate_criterion A hAlg hw hSmooth31 hcmp)
    (induced_alg_smooth_pullback_compat A hAlg hw)
    (induced_reduced_has_nonunit_centers A hw) hS hSmooth31 smooth_has_empty_snc_boundary
  rw [homogeneous_affine_selector_eq,
    with_selector_eq_affine_resolution A hw hClosedEmbed hBoundary5 hSmooth31 hex] at h
  exact h

theorem affine_rule_etale_compat_of_aux
    (A : PrincipalizationAlgorithm.{u})
    (hAlg : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hex : affineTotalStepsAreBlowups A hClosedEmbed hBoundary5 hSmooth31)
    (hcmp : StableAffineEmbeddingEquivalence.{u}) (hS : EventualAffineEmbeddingProperty.{u}) :
    AffineEtaleCoverCompatibility (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex) := by
  have h := with_selector_etale_cover_compat (inducedReducedAlgorithm A hw)
    (homogeneousAffineEmbeddingSelector hClosedEmbed hBoundary5 hSmooth31)
    (principalization_coordinate_criterion A hAlg hw hSmooth31 hcmp)
    (induced_alg_smooth_pullback_compat A hAlg hw)
    (induced_reduced_has_nonunit_centers A hw) hS hSmooth31 smooth_has_empty_snc_boundary
  rw [homogeneous_affine_selector_eq,
    with_selector_eq_affine_resolution A hw hClosedEmbed hBoundary5 hSmooth31 hex] at h
  exact h

theorem affine_rule_open_compat (A : PrincipalizationAlgorithm.{u})
    (hAlg : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hex : affineTotalStepsAreBlowups A hClosedEmbed hBoundary5 hSmooth31)
    (hcmp : StableAffineEmbeddingEquivalence.{u}) :
    AffineOpenImmersionCompatibility (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex) :=
  affine_rule_open_compat_of_aux A hAlg hw hClosedEmbed hBoundary5
    hSmooth31 hex hcmp (affine_smooth_auxiliary_holds hSmooth31)

theorem affine_rule_etale_compat (A : PrincipalizationAlgorithm.{u})
    (hAlg : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hex : affineTotalStepsAreBlowups A hClosedEmbed hBoundary5 hSmooth31)
    (hcmp : StableAffineEmbeddingEquivalence.{u}) :
    AffineEtaleCoverCompatibility (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex) :=
  affine_rule_etale_compat_of_aux A hAlg hw hClosedEmbed hBoundary5
    hSmooth31 hex hcmp (affine_smooth_auxiliary_holds hSmooth31)

theorem affine_rule_field_ext_compat (A : PrincipalizationAlgorithm.{u})
    (hAlg : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hex : affineTotalStepsAreBlowups A hClosedEmbed hBoundary5 hSmooth31)
    (hcmp : StableAffineEmbeddingEquivalence.{u}) :
    IsFieldExtensionCompatible (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex) := by
  have h := field_extension_compatible_selector (inducedReducedAlgorithm A hw)
    (homogeneousAffineEmbeddingSelector hClosedEmbed hBoundary5 hSmooth31)
    (principalization_coordinate_criterion A hAlg hw hSmooth31 hcmp)
    (induced_alg_field_extension_compat A hAlg hw) smooth_has_empty_snc_boundary
  rw [homogeneous_affine_selector_eq,
    with_selector_eq_affine_resolution A hw hClosedEmbed hBoundary5 hSmooth31 hex] at h
  exact h

theorem affine_rule_smooth_pullback (A : PrincipalizationAlgorithm.{u})
    (hAlg : PrincipalizationRequirements A) (hw : inducesBlowups A)
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hBoundary5 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (hex : affineTotalStepsAreBlowups A hClosedEmbed hBoundary5 hSmooth31)
    (hcmp : StableAffineEmbeddingEquivalence.{u})
    (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) (hDimV : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.LocallyOfFiniteType hDimV] [AlgebraicGeometry.QuasiCompact hDimV]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ hDimY = hDimV) :
    isPullbackAfterOmittingEmptyCenters u (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex k V hDimV)
      (affineResolutionAlgorithm A hClosedEmbed hBoundary5 hSmooth31 hex k Y hDimY) := by
  have h := smooth_pullback_compat_affine (inducedReducedAlgorithm A hw)
    (homogeneousAffineEmbeddingSelector hClosedEmbed hBoundary5 hSmooth31)
    (principalization_coordinate_criterion A hAlg hw hSmooth31 hcmp)
    (induced_alg_smooth_pullback_compat A hAlg hw)
    (induced_reduced_has_nonunit_centers A hw)
    (affine_smooth_auxiliary_holds hSmooth31) hSmooth31 smooth_has_empty_snc_boundary
    k Y V hDimY hDimV u r hu
  rw [homogeneous_affine_selector_eq] at h
  rw [← with_selector_eq_affine_resolution A hw hClosedEmbed hBoundary5 hSmooth31 hex,
    EmbeddedBlowupAlgorithm.with_embedding_selector_apply, EmbeddedBlowupAlgorithm.with_embedding_selector_apply]
  exact h

end SchemeGeometry
