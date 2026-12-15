/- Reading edition
Collects support and emptiness facts for ideal sheaves and shows that for multiplicity one
problems without boundary the coordinate cover algorithm is a pushforward of the
restricted resolution along a closed immersion.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.F.FlatDescentOfBlowupSequenceIsos
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequencePushforwardIsomorphisms
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionDescent
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem support_eq_range {X : Scheme.{u}} (I : X.IdealSheafData) :
    (↑I.support : Set ↥X) = Set.range (⇑I.subschemeι.base) := by
  simp

private theorem top_subscheme_isEmpty (X : Scheme.{u}) :
    IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  have h2 : (↑(⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
    (Scheme.IdealSheafData.eq_top_iff_support_empty (⊤ : X.IdealSheafData)).mp rfl
  rw [support_eq_range] at h2
  exact Set.range_eq_empty_iff.mp h2

theorem eq_top_of_pushforwardIdeal_eq_top {S X : Scheme.{u}} (σ : S ⟶ X) (J : S.IdealSheafData)
    (h : pushforwardIdeal σ J = ⊤) : J = ⊤ := by
  have hKerTop : (J.subschemeι ≫ σ).ker = ⊤ := by
    rw [← pushforwardIdeal_eq_ker]
    exact h
  have hle : (⊤ : X.IdealSheafData).subschemeι.ker ≤ (J.subschemeι ≫ σ).ker :=
    le_of_eq (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, hKerTop])
  have hEmpty : IsEmpty ↥J.subscheme := by
    refine ⟨fun z => ?_⟩
    exact (top_subscheme_isEmpty X).elim
      ((IsClosedImmersion.lift (⊤ : X.IdealSheafData).subschemeι (J.subschemeι ≫ σ) hle).base z)
  rw [Scheme.IdealSheafData.eq_top_iff_support_empty, support_eq_range,
    Set.range_eq_empty_iff]
  exact hEmpty

private theorem removeUnitBoundary_boundary_nil (T : ResolutionProblem.{u}) (h : T.boundary = []) :
    (CoordinateCoverResolution.removeUnitBoundary T).boundary = [] := by
  unfold CoordinateCoverResolution.removeUnitBoundary
  simp [h]

private theorem differentialPowerCondition_of_mult_one (T : ResolutionProblem.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2) (h : T.mult = 1) :
    T.DifferentialPowerCondition hft := by
  unfold ResolutionProblem.DifferentialPowerCondition
  simp only [h]
  apply iteratedIdealPowerBound_one

private theorem blowup_sequence_heq_of_problem_eq {S₁ S₂ : ResolutionProblem.{u}} (h : S₁ = S₂)
    (L : ResolutionAlgorithm.{u}) : HEq (L S₁).toBlowupSequence2 (L S₂).toBlowupSequence2 := by
  cases h
  rfl

namespace CoordinateCoverStage

theorem coordinateCoverAlgorithm_pushforward_of_closedImmersion
    (hinv : IsoTransportAxioms.{u}) (P Q : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u})
    (L L' : ResolutionAlgorithm.{u})
    (hCoverCenter : CoverCenterHypotheses hinv P A)
    (hShift16 : CoverDescentHypotheses hinv P A L)
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) L)
    (hCompat64 : TowerCompatibility Q L L')
    (hDescend : ∀ a b : ℕ, a < b → P b → Q a)
    (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hP : P T.dim) (hSplit23 : T.OrderBoundedByMult)
    (hBoundaryNil : T.boundary = []) (hMult : T.mult = 1)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [IsClosedImmersion e] (hq : e ≫ T.structureMap2 = q)
    (hSmooth31 : IsSmoothEffectiveCartierDivisor T.structureMap2 (Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (hSubstCond : (T.subst Y q J []).Valid3)
    (hDimLt2 : (T.subst Y q J []).dim < T.dim)
    (hIdealEq6 : T.ideal = pushforwardIdeal e J) :
    IsSequencePushforward e (L (T.subst Y q J [])).toBlowupSequence2
      (coordinateCoverAlgorithm hinv A T).toBlowupSequence2 := by
  have hOrdLe : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞) :=
    (ResolutionProblem.order_bounded_by_mult_iff T).mp hSplit23
  have hQ7 : Q (T.subst Y q J []).dim := hDescend _ _ hDimLt2 hP
  by_cases hemp : orderLocus T.ideal T.mult = ∅
  · have hlen0 : (coordinateCoverAlgorithm hinv A T).length = 0 :=
      cover_length_zero_of_empty_order_locus hinv P A T hWitness hP hOrdLe hemp
    have h1 : orderLocus T.ideal 1 = ∅ := by
      rw [← hMult]
      exact hemp
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x ∈ orderLocus T.ideal 1 := (mem_order_locus_one_iff T.ideal x).mpr hx
      rw [h1] at hx1
      exact hx1
    have htop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_empty T.ideal).mpr hsupp
    have hJTop : J = ⊤ := by
      refine eq_top_of_pushforwardIdeal_eq_top e J ?_
      rw [← hIdealEq6]
      exact htop
    have hS : (L (T.subst Y q J [])).length = 0 := by
      refine hCompat64.invariance (T.subst Y q J []) hSubstCond hQ7 ?_
      rw [ResolutionProblem.subst_ideal, ResolutionProblem.subst_mult, hJTop, hMult]
      exact order_locus_top_of_pos 1 le_rfl
    exact IsSequencePushforward.of_length_zero2 e _ _ hS hlen0
  · have hNonempty : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hH : StageHypotheses2 P T := ⟨hP, hOrdLe, hNonempty, hWitness⟩
    have hRemoved : StageHypotheses2 P (CoordinateCoverResolution.removeUnitBoundary T) := hH.removeUnitBoundary hShift16
    have hBoundaryNil2 : (CoordinateCoverResolution.removeUnitBoundary T).boundary = [] := removeUnitBoundary_boundary_nil T hBoundaryNil
    have hMultOne2 : (CoordinateCoverResolution.removeUnitBoundary T).mult = 1 := hMult
    have hComp : e ≫ (CoordinateCoverResolution.removeUnitBoundary T).structureMap2 = q := hq
    have hKerCond : IsSmoothEffectiveCartierDivisor (CoordinateCoverResolution.removeUnitBoundary T).structureMap2 (Scheme.Hom.ker e) := hSmooth31
    have hStandard : ((CoordinateCoverResolution.removeUnitBoundary T).subst Y q J []).Valid3 := hSubstCond
    have hIdealEq7 : (CoordinateCoverResolution.removeUnitBoundary T).ideal = pushforwardIdeal e J := hIdealEq6
    have hci : @IsClosedImmersion Y (CoordinateCoverResolution.removeUnitBoundary T).scheme e :=
      inferInstanceAs (IsClosedImmersion e)
    have hValid : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) hRemoved.valid)
        (coverMarkedSequence hinv A (CoordinateCoverResolution.removeUnitBoundary T) hRemoved.valid).toBlowupSequence
        (A 0 ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e])).toBlowupSequence2 :=
      hCoverCenter.hLocalChartCover (CoordinateCoverResolution.removeUnitBoundary T) hRemoved hBoundaryNil2 hMultOne2 Y q e hComp hKerCond J hStandard hIdealEq7
    obtain ⟨d, hm, hpb, hCompat⟩ := exists_descended_cover_sequence hinv P A L hCoverCenter hShift16 T hH
    have hInjective := hShift16.projectionFlat (CoordinateCoverResolution.removeUnitBoundary T) hRemoved
    have hsurj := hShift16.coefficient_cover_projection_surjective (CoordinateCoverResolution.removeUnitBoundary T) hRemoved
    have hequiv : d.toBlowupSequence.IsSequenceIso
        (A 0 ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e])).toBlowupSequence2 :=
      @IsSequencePullback.descend5 _ _ _ hInjective hsurj _ _ _ _ hpb hValid (BlowupSequence2.sequenceIso_refl _)
    have hUnderlyingEq : (coordinateCoverAlgorithm hinv A T).toBlowupSequence2 = d.toBlowupSequence := by
      rw [hCompat, ← CoordinateCoverResolutionEquations.resolution_of_sequence_of_admissible T d hm]
      exact CoordinateCoverResolutionEquations.admissible_resolution_sequence_eq T d hm
    have hInitialTransform :
        (A 0 ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e])).toBlowupSequence2.IsSequenceIso
          (coordinateCoverAlgorithm hinv A T).toBlowupSequence2 := by
      rw [hUnderlyingEq]
      exact hequiv.symm
    have hInvComp : (kerSubschemeIso e).inv ≫ (Scheme.Hom.ker e).subschemeι = e :=
      ker_subscheme_iso_inv_comp e
    have hInvSmooth2 : AlgebraicGeometry.Smooth ((kerSubschemeIso e).inv) := inferInstance
    have hInvSurjective : AlgebraicGeometry.Surjective ((kerSubschemeIso e).inv) := inferInstance
    have hSubstCompat := hShift16.substCompat T hWitness Y q e hq J hSubstCond (kerSubschemeIso e).inv hInvComp
    have hExtendedStandard : ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e]).Valid3 :=
      hShift16.emptyBoundary T hWitness hBoundaryNil Y q e hq hSmooth31
    have hExtendedDim : P ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e]).dim := by
      rw [ResolutionProblem.with_boundary_dim]
      exact hP
    have hGood : ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e]).OrderBoundedByMult := by
      rw [ResolutionProblem.order_bounded_by_mult_iff]
      exact hOrdLe
    have hLocallyFiniteType3 : AlgebraicGeometry.LocallyOfFiniteType
        ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e]).structureMap2 :=
      hExtendedStandard.locallyOfFiniteType
    have hMultOne : ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e]).mult = 1 := by
      rw [ResolutionProblem.with_boundary_mult]
      exact hMultOne2
    have hExtendedCond : ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e]).DifferentialPowerCondition hLocallyFiniteType3 :=
      differentialPowerCondition_of_mult_one _ hLocallyFiniteType3 hMultOne
    have hBoundaryLengthPos : 0 < ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e]).boundary.length := by
      rw [ResolutionProblem.with_boundary_boundary]
      exact Nat.zero_lt_one
    have hSubstEq : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []).Valid3 := hSubstCompat.1
    have hSubstEq2 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []).dim < T.dim := by
      rw [hSubstCompat.2]
      exact hDimLt2
    have hIdealSubscheme : T.ideal
        = pushforwardIdeal (Scheme.Hom.ker e).subschemeι
            (pushforwardIdeal (kerSubschemeIso e).inv J) := by
      have h1 := pushforward_comp_iso_comap (kerSubschemeIso e).inv
        (Scheme.Hom.ker e).subschemeι (pushforwardIdeal (kerSubschemeIso e).inv J)
      rw [comap_pushforward_ideal_of_iso, hInvComp] at h1
      rw [hIdealEq6]
      exact h1
    have hSubschemeCompat2 : IsSequencePushforward (Scheme.Hom.ker e).subschemeι
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
            (pushforwardIdeal (kerSubschemeIso e).inv J) [])).toBlowupSequence2
        (A 0 ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e])).toBlowupSequence2 :=
      (hIdx8 0).pushforward ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e]) hExtendedStandard
        hExtendedDim hGood hExtendedCond hBoundaryLengthPos hMultOne (pushforwardIdeal (kerSubschemeIso e).inv J) hSubstEq hSubstEq2 hIdealSubscheme
    have hSubstDim : Q (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []).dim := hDescend _ _ hSubstEq2 hP
    have hInvCompSubst : (kerSubschemeIso e).inv ≫ (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []).structureMap2 = q := by
      have h0 : (kerSubschemeIso e).inv
          ≫ ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2) = q := by
        rw [← Category.assoc, hInvComp]
        exact hq
      exact h0
    have hSubstData : ((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []
        = T.subst Y q J [] := by
      show T.subst Y q
          ((pushforwardIdeal (kerSubschemeIso e).inv J).comap (kerSubschemeIso e).inv) []
        = T.subst Y q J []
      rw [comap_pushforward_ideal_of_iso]
    have hbe : ResolutionProblem.BoundaryEquiv
        ((T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
          (pushforwardIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
            (kerSubschemeIso e).inv).boundary [] :=
      ResolutionProblem.BoundaryEquiv.refl2 []
    have hvalid' : (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []).Valid3 := by
      rw [hSubstData]
      exact hSubstCond
    have hQ' : Q (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary []).dim := by
      rw [hSubstData]
      exact hQ7
    have hstrict := @TowerCompatibility.dimStep Q L L' hCompat64
      (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []) hSubstEq hSubstDim Y q ((kerSubschemeIso e).inv)
      hInvSmooth2 hInvSurjective hInvCompSubst [] hbe hvalid' hQ'
    have hLEq : (L (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
        (pushforwardIdeal (kerSubschemeIso e).inv J) []).pullbackAlong Y q
          (kerSubschemeIso e).inv).withBoundary [])).toBlowupSequence2
        = (L (T.subst Y q J [])).toBlowupSequence2 :=
      eq_of_heq (blowup_sequence_heq_of_problem_eq hSubstData L)
    have hInvCompat : IsSequencePullback ((kerSubschemeIso e).inv)
        (L (T.subst Y q J [])).toBlowupSequence2
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.structureMap2)
            (pushforwardIdeal (kerSubschemeIso e).inv J) [])).toBlowupSequence2 := by
      rw [← hLEq]
      exact hstrict
    have heCompat : IsSequencePushforward e (L (T.subst Y q J [])).toBlowupSequence2
        (A 0 ((CoordinateCoverResolution.removeUnitBoundary T).withBoundary [Scheme.Hom.ker e])).toBlowupSequence2 :=
      IsSequencePushforward.comp_iso (kerSubschemeIso e).inv (Scheme.Hom.ker e).subschemeι e
        hInvComp.symm hInvCompat hSubschemeCompat2
    exact IsSequencePushforward.of_sequence_iso e heCompat hInitialTransform

end CoordinateCoverStage

end SchemeGeometry
