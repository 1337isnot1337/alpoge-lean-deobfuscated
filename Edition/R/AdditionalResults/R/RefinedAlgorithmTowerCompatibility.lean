/- Reading edition
Combines blowup hypotheses with isomorphism transport axioms to show that the residual
boundary resolution and the refined resolution algorithm are tower compatible with a given
algorithm up to dimension n.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.B.BlowupSequencePullbackLength
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.ResolutionCompatibilityUnderFieldExtension
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundaryResidualResolutionCertificates
import R.AdditionalResults.B.BoundaryResidualResolutionFlatBaseChange
import R.AdditionalResults.E.EmptyBoundaryResidualSequenceIso
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.R.ResidualOrderDescentAndTermination
import R.AdditionalResults.R.ReindexedPullbackDataRoundTrip
import R.AdditionalResults.B.BaseChangeSquareProperties
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.B.BoundaryAlgorithmFieldBaseChange
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace RefineTowerCompatibility

private theorem pullbackHypothesis_of_blowupHypotheses (hG : ResolutionBlowupHypotheses.{u}) :
    OrderStableUnderFieldExtension.{u} := by
  intro T hT L _ _ f B b pB hpB IntBoundedEntries EB hEB Q a b' hpb A y
  subst hpB
  have hQ : IsPullback
      (Limits.pullback.fst b (Limits.pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))
      (Limits.pullback.snd b (Limits.pullback.fst T.structureMap2 (fieldSpecMap T.base L f))) b
      (Limits.pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) :=
    IsPullback.of_hasPullback _ _
  let E : Q ≅ Limits.pullback (b ≫ T.structureMap2) (fieldSpecMap T.base L f) :=
    hpb.isoIsPullback B (Limits.pullback T.structureMap2 (fieldSpecMap T.base L f)) hQ ≪≫
      Limits.pullbackRightPullbackFstIso T.structureMap2 (fieldSpecMap T.base L f) b
  have he : E.hom ≫ Limits.pullback.fst (b ≫ T.structureMap2) (fieldSpecMap T.base L f) = a := by
    simp [E, Iso.trans_hom]
  have hcomp : A.comap a =
      (A.comap
        (Limits.pullback.fst (b ≫ T.structureMap2) (fieldSpecMap T.base L f))).comap E.hom := by
    rw [← he]
    simp [Scheme.IdealSheafData.comap_comp]
  have h1 : orderAt (A.comap a) y
      = orderAt (A.comap (Limits.pullback.fst (b ≫ T.structureMap2) (fieldSpecMap T.base L f)))
          (E.hom.base y) := by
    rw [hcomp]
    exact SchemeGeometry.order_at_comap_iso E.hom _ y
  have h2 := hG.baseChangeIdealAt
    (ResolutionProblem.mk T.base B (b ≫ T.structureMap2) IntBoundedEntries T.mult EB) hEB L f A (E.hom.base y)
  have h3 : orderAt A
      ((Limits.pullback.fst (b ≫ T.structureMap2) (fieldSpecMap T.base L f)).base (E.hom.base y))
      = orderAt A (a y) := by
    rw [← he]
    simp
  exact h1.trans (h2.trans h3)

theorem isoTransport_cert_of_blowupHypotheses (hG : ResolutionBlowupHypotheses.{u})
    (hinv : IsoTransportAxioms.{u}) : MonomialBoundaryGuarantees hinv := by
  have h := boundary_algorithm_monomial_spec hG.monomialData hinv
      (pullbackHypothesis_of_blowupHypotheses hG) (fun _ => True)
  exact
    { cert := fun T hTm i hi => h.cert T hTm trivial i hi
      center_nonempty := fun T hTm i hi => h.center_nonempty T hTm trivial i hi
      output_satisfies_requirement := fun T hTm => h.output_satisfies_requirement T hTm trivial
      invariance := fun T hTm hc => h.invariance T hTm trivial hc }

theorem residualResolution_tower_compatible (hG : ResolutionBlowupHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (n : ℕ)
    (A B : ResolutionAlgorithm.{u}) (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) :
    TowerCompatibility (fun d => d ≤ n) (fun T => boundaryResidualResolution hinv T (restrictAlgorithmToDimension T A)) A := by
  have hInv : MonomialBoundaryGuarantees hinv := isoTransport_cert_of_blowupHypotheses hG hinv
  refine
    { cert := fun T hT hdim i hi => boundary_residual_center_condition hG hinv hInv hspec hT hdim i hi
      valuationCompatibility := fun T hT hdim hE hArg =>
        residual_sequence_iso_empty_boundary hG hinv hInv hspec hT hdim hE hArg
      center_nonempty := fun T hT hdim i hi =>
        boundary_residual_center_nonempty hG hinv hInv hspec hT hdim i hi
      output_satisfies_requirement := fun T hT hdim => boundary_residual_output_satisfies hG hinv hInv hspec hT hdim
      invariance := fun T hT hdim hc =>
        boundary_residual_length_zero hinv T A hc
      base_change := ?_
      fieldExtension := ?_
      smoothPullback := ?_
      dimStep := ?_ }
  · intro T hT hdim L _ _ f E' hE hT' hDimLe17
    exact boundary_residual_compat_over_field hG hinv n A B hspec T hT hdim L
      (baseChangeStructureMap2 T L f) (baseChangeProjection2 T L f) E' hE.symm hT' hDimLe17
      (flat_compat_of_field_extension hG hinv n A B hspec T hT hdim L f)
  · intro T hT hdim L _ _ f E' hE hT' hDimLe17
    have hp := boundary_residual_compat_over_field hG hinv n A B hspec T hT hdim L
      (baseChangeStructureMap2 T L f) (baseChangeProjection2 T L f) E' hE.symm hT' hDimLe17
      (flat_compat_of_field_extension hG hinv n A B hspec T hT hdim L f)
    have hsurj : AlgebraicGeometry.Surjective (baseChangeProjection2 T L f) :=
      instSurjectivePullbackFieldExt T.base L f T.scheme T.structureMap2
    exact hp.is_sequence_pullback_of_surjective fun i hi =>
      (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
        (boundary_residual_center_nonempty hG hinv hInv hspec hT hdim i hi)
  · intro T hT hdim Y q h hSmooth31 hq E' hE hT' hDimLe17
    have := hSmooth31
    exact boundary_residual_compat_over_field hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' hDimLe17 (flat_base_change_compat hG hinv n A B hspec T hT hdim h q hq)
  · intro T hT hdim Y q h hSmooth31 hsurj hq E' hE hT' hDimLe17
    have := hSmooth31
    have := hsurj
    have hp := boundary_residual_compat_over_field hG hinv n A B hspec T hT hdim T.base q h E'
      hE.symm hT' hDimLe17 (flat_base_change_compat hG hinv n A B hspec T hT hdim h q hq)
    exact hp.is_sequence_pullback_of_surjective fun i hi =>
      (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
        (boundary_residual_center_nonempty hG hinv hInv hspec hT hdim i hi)

theorem refine_algorithm_tower_compatible (hG : ResolutionBlowupHypotheses.{u})
    (hres : BlowupRestrictionProperty.{u}) (n : ℕ) (A B : ResolutionAlgorithm.{u})
    (hspec : BoundedOrderTowerCompatibility (fun d => d ≤ n) A B) :
    TowerCompatibility (fun d => d ≤ n) ((resolutionComponents hres).refineAlgorithm A) A :=
  residualResolution_tower_compatible hG resolutionData_iso_invariant n A B hspec

end RefineTowerCompatibility

end SchemeGeometry

end
