/- Reading edition
Combines Noetherian preservation, power series correction and recursive resolution
constructions to define a principalization algorithm and establish its requirements under
additional hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.I.InductiveBuilderPrincipalization
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem blowup_preserves_noetherian : BlowupPreservesNoetherian.{u} := by
  repeat intro _
  rename_i h
  exact noetherian_of_blowup h

def resolutionComponents (hres : BlowupRestrictionProperty.{u}) : InductiveBuilder.{u} where
  powerSeriesCorrection := fun T alg j =>
    BoundaryStepCompatibility.buildResolution hres blowup_preserves_noetherian T alg j
  nodeData := fun T rc => boundaryResidualResolution resolutionData_iso_invariant T rc
  nodePositions2 := fun T rc => CoordinateCoverResolution.resolve2 resolutionData_iso_invariant T rc

def principalizationAlgorithm (hres : BlowupRestrictionProperty.{u})
    (hRadical8 : SmoothCenterRadical.{u}) : PrincipalizationAlgorithm.{u} :=
  (resolutionComponents hres).toAlgorithm hRadical8

theorem principalization_requirements (hres : BlowupRestrictionProperty.{u})
    (hB : (resolutionComponents hres).IsValid) (hRadical8 : SmoothCenterRadical.{u})
    (hClosedEmbed : BuilderPushforwardCompatible.{u} (resolutionComponents hres)) :
    PrincipalizationRequirements (principalizationAlgorithm hres hRadical8) :=
  InductiveBuilder.toAlgorithm_requirements (resolutionComponents hres) hB hRadical8 hClosedEmbed

end SchemeGeometry

end
