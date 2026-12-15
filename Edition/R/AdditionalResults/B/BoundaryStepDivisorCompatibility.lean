/- Reading edition
Combines the two boundary lifting cases to construct smooth Cartier divisors containing
the centers and avoiding the final order locus under the stated compatibility assumptions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.C.CenterConditionCasesAndMonotonicity
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.B.BoundaryStepAlgorithmProperties
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

abbrev liftedResolutionOfTop (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    T.Resolution3 :=
  ((liftBoundaryResolution hres hno T j hj (identityPullbackIdeal T) (identityPullbackBoundary T) s hpr).toMarked
      T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2

abbrev liftedResolutionOfNonTop (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (boundaryComponentIdeal T j hj))
    (s : (boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
      T.structureMap2 T.ideal T.mult T.boundary) :
    T.Resolution3 :=
  ((BlowupSequenceData.prependIdentityBlowup (boundaryComponentIdeal T j hj) hb
        (liftBoundaryResolution hres hno T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj) s hpr)).toMarked
      T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2

end BoundaryStepCompatibility

structure BoundaryDivisorCompatibility (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) : Prop where
  componentSmooth :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
        ((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support : Set ↥T.scheme))
  top_boundary_stage_zero_ker :
    ∀ (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
      (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
          (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
            T.structureMap2 T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
            (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr 0) =
        (T.boundary.get ⟨j, hj⟩).comap
          (BoundaryStepCompatibility.liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).isoZero.hom
  non_top_boundary_stage_zero_ker :
    ∀ (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
      (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
      (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
          (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
            (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
            T.structureMap2 T.ideal T.mult T.boundary),
      AlgebraicGeometry.Scheme.Hom.ker
          (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
            (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr 0) =
        ((T.boundary.get ⟨j, hj⟩).comap
            (BoundaryStepCompatibility.liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).isoZero.hom).comap
          ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stepMap2 0)
  componentLift :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (j : ℕ) (hj : j < T.boundary.length) (S : T.Resolution3),
      IsSmoothEffectiveCartierDivisor (S.stageStructureMap 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
  boundary_support_subset_of_top :
    ∀ (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
      (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
          (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
            T.structureMap2 T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.boundarySupport t ⊆
          ⇑(BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
              (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t) ⁻¹'
            ((BoundaryStepCompatibility.liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).boundarySupportExcept j t)
  boundary_support_subset_of_non_top :
    ∀ (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
      (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
      (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
          (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
            (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
            T.structureMap2 T.ideal T.mult T.boundary),
      ∀ t < s.length,
        s.boundarySupport t ⊆
          ⇑(BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t) ⁻¹'
            ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).boundarySupportExcept j (t + 1))
  one_le_mult : ∀ T : ResolutionProblem.{u}, T.Valid3 → 1 ≤ T.mult
  resolveExists :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
      ∀ (j : ℕ) (hj : j < T.boundary.length), BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ →
        (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
          (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
          (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
              (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
                T.structureMap2 T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          IsSmoothEffectiveCartierDivisor ((BoundaryStepCompatibility.liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).stageStructureMap t)
            (AlgebraicGeometry.Scheme.Hom.ker
              (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
                (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t))
  resolveSmooth :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
      ∀ (j : ℕ) (hj : j < T.boundary.length), BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
        ∀ (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
        (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
        ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
          (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
          (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
              (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
                T.structureMap2 T.ideal T.mult T.boundary),
        ∀ t ≤ s.length,
          IsSmoothEffectiveCartierDivisor ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stageStructureMap (t + 1))
            (AlgebraicGeometry.Scheme.Hom.ker
              (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t))
  stage_structure_map_lift_of_top :
    ∀ (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
      (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
          (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
            T.structureMap2 T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.stageStructureMap t =
          BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
              (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t ≫
            (BoundaryStepCompatibility.liftedResolutionOfTop hres hno T j hj s hpr hMarkedAdmissible).stageStructureMap t
  stage_structure_map_lift_of_non_top :
    ∀ (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
      (hj : j < T.boundary.length) (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
      (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
      (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
      (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
          (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
            (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
            T.structureMap2 T.ideal T.mult T.boundary),
      ∀ t : ℕ,
        s.stageStructureMap t =
          BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t ≫
            (BoundaryStepCompatibility.liftedResolutionOfNonTop hres hno T j hj hb s hpr hMarkedAdmissible).stageStructureMap (t + 1)
  closedImmCompat :
    ∀ (X Y : Scheme.{u}) (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
      (I : X.IdealSheafData),
      ((pushforwardIdeal f I).support : Set ↥Y) ⊆
        ((AlgebraicGeometry.Scheme.Hom.ker f).support : Set ↥Y)
  componentDim :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support : Set ↥T.scheme) ⊆
        ((T.boundary.get ⟨j, hj⟩).support : Set ↥T.scheme)

private def HasBoundaryDivisorSequence (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (S : T.Resolution3) : Prop :=
  ∃ (D : (t : ℕ) → (S.obj2 t).IdealSheafData) (b : Bool),
    (∀ t ≤ S.length, IsSmoothEffectiveCartierDivisor (S.stageStructureMap t) (D t)) ∧
    D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom ∧
    (∀ t < S.length,
        ((S.center t).support : Set ↥(S.obj2 t)) ⊆ ((D t).support : Set ↥(S.obj2 t))) ∧
    (b = true →
      0 < S.length ∧
      IsOpen (⇑(D 0).subschemeι ⁻¹' (((S.center 0).support : Set ↥(S.obj2 0)))) ∧
      D 1 = (D 0).comap (S.stepMap2 0)) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
        D (t + 1) = strictTransformIdeal (S.stepMap2 t) (S.center t) (D t)) ∧
    (orderLocus S.finalIdeal T.mult ∩ ((D S.length).support : Set ↥(S.obj2 S.length)) = ∅) ∧
    (∀ t < S.length, (b = true → t ≠ 0) →
      ∃ J : (D t).subscheme.IdealSheafData,
        SupportContainsNoComponent J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.boundarySupportExcept j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        CenterCondition (D t).subscheme ((D t).subschemeι ≫ S.stageStructureMap t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.boundarySupportExcept j t)
          ((S.center t).comap (D t).subschemeι))

private theorem boundary_sequence_of_strict_transforms {T : ResolutionProblem.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.Resolution3) (len : ℕ) (D : (t : ℕ) → (S.obj2 t).IdealSheafData) (hlen : S.length = len)
    (h1 : ∀ t ≤ len, IsSmoothEffectiveCartierDivisor (S.stageStructureMap t) (D t))
    (h2 : D 0 = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3 : ∀ t < len, ((S.center t).support : Set ↥(S.obj2 t)) ⊆ ((D t).support : Set ↥(S.obj2 t)))
    (h5 : ∀ t < len, D (t + 1) = strictTransformIdeal (S.stepMap2 t) (S.center t) (D t))
    (hStageProp3 : orderLocus (S.ideal len) T.mult ∩ ((D len).support : Set ↥(S.obj2 len)) = ∅)
    (h7 : ∀ t < len, ∃ J : (D t).subscheme.IdealSheafData,
        SupportContainsNoComponent J ∧
        (∀ x : ↥(D t).subscheme,
            (D t).subschemeι x ∉ S.boundarySupportExcept j t →
              ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal t).comap (D t).subschemeι).comap V.ι) ∧
        CenterCondition (D t).subscheme ((D t).subschemeι ≫ S.stageStructureMap t) J T.mult
          (⇑(D t).subschemeι ⁻¹' S.boundarySupportExcept j t)
          ((S.center t).comap (D t).subschemeι)) :
    HasBoundaryDivisorSequence T j hj S := by
  subst hlen
  refine ⟨D, false, h1, h2, h3, fun hFalseEqTrue => Bool.noConfusion hFalseEqTrue, fun t ht _ => h5 t ht, ?_,
    fun t ht _ => h7 t ht⟩
  rw [MarkedBlowupSequence.final_ideal_def]
  exact hStageProp3

private theorem boundary_sequence_of_initial_pullback {T : ResolutionProblem.{u}} (j : ℕ) (hj : j < T.boundary.length)
    (S : T.Resolution3) (len : ℕ) (hlen : S.length = len + 1)
    (D_one_pos : (S.obj2 0).IdealSheafData) (centerFamily : (t : ℕ) → (S.obj2 (t + 1)).IdealSheafData)
    (hCartierZero : IsSmoothEffectiveCartierDivisor (S.stageStructureMap 0) D_one_pos)
    (h1b : ∀ t ≤ len, IsSmoothEffectiveCartierDivisor (S.stageStructureMap (t + 1)) (centerFamily t))
    (h2 : D_one_pos = (T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom)
    (h3a : ((S.center 0).support : Set ↥(S.obj2 0)) ⊆ (D_one_pos.support : Set ↥(S.obj2 0)))
    (hCenterSub : ∀ t < len, ((S.center (t + 1)).support : Set ↥(S.obj2 (t + 1))) ⊆
        ((centerFamily t).support : Set ↥(S.obj2 (t + 1))))
    (h4 : IsOpen (⇑D_one_pos.subschemeι ⁻¹' ((S.center 0).support : Set ↥(S.obj2 0))))
    (hDomainZero : centerFamily 0 = D_one_pos.comap (S.stepMap2 0))
    (h5 : ∀ t < len, centerFamily (t + 1) =
        strictTransformIdeal (S.stepMap2 (t + 1)) (S.center (t + 1)) (centerFamily t))
    (hStageProp3 : orderLocus (S.ideal (len + 1)) T.mult ∩
             ((centerFamily len).support : Set ↥(S.obj2 (len + 1))) = ∅)
    (h7 : ∀ t < len, ∃ J : (centerFamily t).subscheme.IdealSheafData,
        SupportContainsNoComponent J ∧
        (∀ x : ↥(centerFamily t).subscheme,
            (centerFamily t).subschemeι x ∉ S.boundarySupportExcept j (t + 1) →
              ∃ V : (centerFamily t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι = ((S.ideal (t + 1)).comap (centerFamily t).subschemeι).comap V.ι) ∧
        CenterCondition (centerFamily t).subscheme ((centerFamily t).subschemeι ≫ S.stageStructureMap (t + 1)) J T.mult
          (⇑(centerFamily t).subschemeι ⁻¹' S.boundarySupportExcept j (t + 1))
          ((S.center (t + 1)).comap (centerFamily t).subschemeι)) :
    HasBoundaryDivisorSequence T j hj S := by
  refine ⟨fun t => Nat.rec (motive := fun t => (S.obj2 t).IdealSheafData) D_one_pos
      (fun t' _ => centerFamily t') t, true, ?_, h2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | t) ht
    · exact hCartierZero
    · rw [hlen] at ht
      exact h1b t (by omega)
  · rintro (_ | t) ht
    · exact h3a
    · rw [hlen] at ht
      exact hCenterSub t (by omega)
  · intro _
    refine ⟨?_, h4, hDomainZero⟩
    rw [hlen]
    exact Nat.succ_pos len
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h5 t (by omega)
  · rw [MarkedBlowupSequence.final_ideal_def, hlen]
    exact hStageProp3
  · rintro (_ | t) ht hbz
    · exact absurd rfl (hbz rfl)
    · rw [hlen] at ht
      exact h7 t (by omega)

private theorem comap_pushforward_ideal_of_closed_immersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsClosedImmersion f] (I : X.IdealSheafData) :
    (pushforwardIdeal f I).comap f = I :=
  comap_map_of_closed_immersion f I

private theorem order_locus_empty_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (I : Y.IdealSheafData) (m : ℕ) (h : orderLocus I m = (∅ : Set ↥Y)) :
    orderLocus (I.comap e.hom) m = (∅ : Set ↥X) := by
  rw [orderLocus_comap_iso, h, Set.preimage_empty]

private theorem center_condition_on_kernel_subscheme {k : Type u} [Field k]
    {X Y : Scheme.{u}}
    (f : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion f]
    (structX : X ⟶ Spec (CommRingCat.of k)) (hDimY : Y ⟶ Spec (CommRingCat.of k))
    (I Z : X.IdealSheafData) (m : ℕ) (Mem : Set ↥X) (targetSet3 : Set ↥Y)
    (hAuxFormula ZY : Y.IdealSheafData)
    (hp : structX = f ≫ hDimY)
    (hMemSub : Mem ⊆ ⇑f ⁻¹' targetSet3)
    (hIY : hAuxFormula.comap f = I)
    (hZY : ZY = pushforwardIdeal f Z)
    (hnz : SupportContainsNoComponent I)
    (hStageHyp2 : CenterCondition X structX I m Mem Z) :
    ∃ J : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.IdealSheafData,
      SupportContainsNoComponent J ∧
      (∀ x : ↥(AlgebraicGeometry.Scheme.Hom.ker f).subscheme,
          (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x ∉ targetSet3 →
            ∃ V : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens, x ∈ V ∧
              J.comap V.ι =
                (hAuxFormula.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι).comap V.ι) ∧
      CenterCondition (AlgebraicGeometry.Scheme.Hom.ker f).subscheme
        ((AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ hDimY) J m
        (⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' targetSet3)
        (ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι) := by
  have hpe : (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ≫ hDimY =
      (kerSubschemeIso f).hom ≫ structX := by
    rw [hp, ← Category.assoc, ker_subscheme_iso_hom_comp]
  have hComapEq : I.comap (kerSubschemeIso f).hom =
      hAuxFormula.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι := by
    rw [← hIY, ← ker_subscheme_iso_hom_comp f, Scheme.IdealSheafData.comap_comp]
  refine ⟨I.comap (kerSubschemeIso f).hom,
    support_avoids_components_comap_iso (kerSubschemeIso f) I hnz, ?_, ?_⟩
  · intro x _
    refine ⟨⊤, trivial, ?_⟩
    exact congrArg
      (fun J => J.comap (⊤ : (AlgebraicGeometry.Scheme.Hom.ker f).subscheme.Opens).ι) hComapEq
  · have hLift13 := CenterCondition.comap_iso_of_structure_map_eq2 (kerSubschemeIso f) hpe hStageHyp2
    have hsub : ⇑(kerSubschemeIso f).hom ⁻¹' Mem ⊆
        ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι ⁻¹' targetSet3 := by
      intro x hx
      rw [Set.mem_preimage] at hx
      have h2 := hMemSub hx
      rw [Set.mem_preimage] at h2
      have hPointEq : ⇑(AlgebraicGeometry.Scheme.Hom.ker f).subschemeι x
          = ⇑f (⇑(kerSubschemeIso f).hom x) := by
        rw [← ker_subscheme_iso_hom_comp f]
        simp
      rw [Set.mem_preimage, hPointEq]
      exact h2
    have hComapEq2 : ZY.comap (AlgebraicGeometry.Scheme.Hom.ker f).subschemeι
        = Z.comap (kerSubschemeIso f).hom := by
      rw [hZY, ← ker_subscheme_iso_hom_comp f, Scheme.IdealSheafData.comap_comp,
        comap_pushforward_ideal_of_closed_immersion f Z]
    rw [hComapEq2]
    exact center_condition_mono hsub hLift13

private theorem boundary_sequence_of_length_zero {T : ResolutionProblem.{u}} (j : ℕ)
    (hj : j < T.boundary.length) (S : T.Resolution3) (hlen : S.length = 0)
    (hSmooth31 : IsSmoothEffectiveCartierDivisor (S.stageStructureMap 0) ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom))
    (hcs : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    HasBoundaryDivisorSequence T j hj S := by
  refine boundary_sequence_of_strict_transforms j hj S 0
    (fun t => Nat.rec (motive := fun t => (S.obj2 t).IdealSheafData)
      ((T.boundary.get ⟨j, hj⟩).comap S.isoZero.hom) (fun _ _ => ⊤) t) hlen ?_ rfl ?_ ?_ ?_ ?_
  · intro t ht
    obtain rfl : t = 0 := Nat.le_zero.mp ht
    exact hSmooth31
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)
  · have hz : orderLocus (S.ideal 0) T.mult = (∅ : Set ↥(S.obj2 0)) := by
      rw [MarkedBlowupSequence.boundary5]
      exact order_locus_empty_of_iso S.isoZero T.ideal T.mult hcs
    rw [hz, Set.empty_inter]
  · intro t ht
    exact absurd ht (Nat.not_lt_zero t)

private theorem lifted_center_boundary_stage_ker_compat (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData)
    (s : (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (t : ℕ) (ht : t < s.length) :
    AlgebraicGeometry.Scheme.Hom.ker
        (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj I₀ E₀ s hpr
          (t + 1)) =
      strictTransformIdeal
        ((BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj I₀ E₀ s hpr).map t)
        ((BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj I₀ E₀ s hpr).center t)
        (AlgebraicGeometry.Scheme.Hom.ker
          (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj I₀ E₀ s hpr
            t)) := by
  have hlt : t < (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length := by
    rw [show (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.length = s.length from
      MarkedBlowupSequenceData.ofMarkedSequence_length s]
    exact ht
  exact pushforward_stage_embedding_ker_succ (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres blowup_preserves_noetherian hpr t hlt

private def topStageDivisor (hres : BlowupRestrictionProperty.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    ((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible).obj2
      t).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t)

private theorem top_lift_length (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary) :
    (BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible).length =
      s.length :=
  BoundaryStepCompatibility.lift_boundary_resolution_length hres blowup_preserves_noetherian T j hj
    (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr

private theorem top_stage_divisor_smooth_cartier (hres : BlowupRestrictionProperty.{u})
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hO : T.OrderBoundedByMult) (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤)
    (hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsSmoothEffectiveCartierDivisor
        ((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible).stageStructureMap t)
        (topStageDivisor hres T j hj s hpr hMarkedAdmissible t) :=
  hInduction11.resolveExists T hV hO hD j hj htop hStdBoundary s hpr hMarkedAdmissible

private theorem top_stage_divisor_zero (hres : BlowupRestrictionProperty.{u})
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary) :
    topStageDivisor hres T j hj s hpr hMarkedAdmissible 0 =
      (T.boundary.get ⟨j, hj⟩).comap
        (BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
          hMarkedAdmissible).isoZero.hom :=
  hInduction11.top_boundary_stage_zero_ker T j hj s hpr hMarkedAdmissible

private theorem top_lift_center_eq_pushforward (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    (BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible).center t =
      pushforwardIdeal (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t)
        (s.center t) :=
  BoundaryStepCompatibility.lift_boundary_center_eq_pushforward hres blowup_preserves_noetherian
    T j hj (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t

private theorem top_center_support_subset_divisor (hres : BlowupRestrictionProperty.{u})
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    (((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
          hMarkedAdmissible).center t).support :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
          hMarkedAdmissible).obj2 t)) ⊆
      ((topStageDivisor hres T j hj s hpr hMarkedAdmissible t).support :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
          hMarkedAdmissible).obj2 t)) := by
  have := BoundaryStepCompatibility.boundary_stage_map_closed_immersion hres
    blowup_preserves_noetherian T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
    (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t
  rw [top_lift_center_eq_pushforward hres T j hj s hpr hMarkedAdmissible t]
  exact hInduction11.closedImmCompat _ _
    (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t) (s.center t)

private theorem top_stage_divisor_succ (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      topStageDivisor hres T j hj s hpr hMarkedAdmissible (t + 1) =
        strictTransformIdeal
          (((BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s
                hpr).toMarked T.structureMap2 T.ideal T.mult T.boundary
              hMarkedAdmissible).toPrincipalization2.stepMap2 t)
          (((BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s
                hpr).toMarked T.structureMap2 T.ideal T.mult T.boundary
              hMarkedAdmissible).toPrincipalization2.center t)
          (topStageDivisor hres T j hj s hpr hMarkedAdmissible t) := by
  intro t ht
  rw [MarkedBlowupSequenceData.toPrincipalization_stepMap, MarkedBlowupSequenceData.toPrincipalization_center]
  exact lifted_center_boundary_stage_ker_compat hres T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
    (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t ht

private theorem top_final_order_locus_inter_empty
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hO : T.OrderBoundedByMult) (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤)
    (hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary)
    (hfin : orderLocus (s.ideal s.length) T.mult = ∅) :
    orderLocus
        ((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible).ideal
          s.length) T.mult ∩
      ((topStageDivisor hres T j hj s hpr hMarkedAdmissible s.length).support :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
          hMarkedAdmissible).obj2 s.length)) = ∅ :=
  hAlgorithm.lift_order_locus_disjoint_of_top T hV hO hD j hj htop hStdBoundary s hpr hfin

private theorem top_restricted_center_condition (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hO : T.OrderBoundedByMult) (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤)
    (hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary)
    (hStageHyp2 : ∀ t < s.length,
      CenterCondition (s.obj2 t) (s.stageStructureMap t) (s.ideal t) T.mult (s.boundarySupport t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subscheme.IdealSheafData,
        SupportContainsNoComponent J ∧
        (∀ x : ↥(topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subscheme,
            (topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subschemeι x ∉
                (BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
                  hMarkedAdmissible).boundarySupportExcept j t →
              ∃ V : (topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
                      hMarkedAdmissible).ideal t).comap
                    (topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subschemeι).comap V.ι) ∧
        CenterCondition (topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subscheme
          ((topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subschemeι ≫
            (BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
              hMarkedAdmissible).stageStructureMap t) J T.mult
          (⇑(topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subschemeι ⁻¹'
            (BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
              hMarkedAdmissible).boundarySupportExcept j t)
          (((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
            hMarkedAdmissible).center t).comap (topStageDivisor hres T j hj s hpr hMarkedAdmissible t).subschemeι) := by
  intro t ht
  have := BoundaryStepCompatibility.boundary_stage_map_closed_immersion hres
    blowup_preserves_noetherian T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
    (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t
  exact center_condition_on_kernel_subscheme
    (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr t)
    (s.stageStructureMap t)
    ((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible).stageStructureMap t)
    (s.ideal t) (s.center t) T.mult (s.boundarySupport t)
    ((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr
      hMarkedAdmissible).boundarySupportExcept j t)
    ((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible).ideal t)
    ((BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible).center t)
    (hInduction11.stage_structure_map_lift_of_top T j hj s hpr hMarkedAdmissible t)
    (hInduction11.boundary_support_subset_of_top T j hj s hpr hMarkedAdmissible t ht)
    (hAlgorithm.sequenceCondition T hV hO hD j hj htop hStdBoundary s hpr t (le_of_lt ht))
    (top_lift_center_eq_pushforward hres T j hj s hpr hMarkedAdmissible t)
    (MarkedBlowupSequence.ideal_not_contains_component divisor_support_avoids_components hStdBoundary s t (le_of_lt ht))
    (hStageHyp2 t ht)

private theorem boundary_sequence_of_top (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hO : T.OrderBoundedByMult) (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (htop : BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤)
    (hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary)
    (hStageHyp2 : ∀ t < s.length,
      CenterCondition (s.obj2 t) (s.stageStructureMap t) (s.ideal t) T.mult (s.boundarySupport t) (s.center t))
    (hfin : orderLocus (s.ideal s.length) T.mult = ∅) :
    HasBoundaryDivisorSequence T j hj
      (BoundaryStepCompatibility.liftedResolutionOfTop hres blowup_preserves_noetherian T j hj s hpr hMarkedAdmissible) :=
  boundary_sequence_of_strict_transforms j hj _ s.length (topStageDivisor hres T j hj s hpr hMarkedAdmissible)
    (top_lift_length hres T j hj s hpr hMarkedAdmissible)
    (top_stage_divisor_smooth_cartier hres hInduction11 T hV hO hD j hj htop hStdBoundary s hpr hMarkedAdmissible)
    (top_stage_divisor_zero hres hInduction11 T j hj s hpr hMarkedAdmissible)
    (fun t _ => top_center_support_subset_divisor hres hInduction11 T j hj s hpr hMarkedAdmissible t)
    (top_stage_divisor_succ hres T j hj s hpr hMarkedAdmissible)
    (top_final_order_locus_inter_empty hres hAlgorithm T hV hO hD j hj htop hStdBoundary s hpr hMarkedAdmissible hfin)
    (top_restricted_center_condition hres hAlgorithm hInduction11 T hV hO hD j hj htop hStdBoundary s hpr hMarkedAdmissible hStageHyp2)

private def nonTopTailDivisor (hres : BlowupRestrictionProperty.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr hMarkedAdmissible).obj2
      (t + 1)).IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t)

private theorem non_top_lift_length (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr hMarkedAdmissible).length =
      s.length + 1 :=
  congrArg (fun m => m + 1)
    (BoundaryStepCompatibility.lift_boundary_resolution_length hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)

private theorem non_top_lift_iso_zero (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr hMarkedAdmissible).isoZero =
      Iso.refl T.scheme :=
  BlowupSequenceData.prependIdentityBlowup_isoZero (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
    (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)

private theorem non_top_lift_center_zero (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr hMarkedAdmissible).center 0 =
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj :=
  BlowupSequenceData.prependIdentityBlowup_center_zero (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
    (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)

private theorem non_top_boundary_comap_iso_zero (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    (T.boundary.get ⟨j, hj⟩).comap
        (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
  (congrArg (fun e => (T.boundary.get ⟨j, hj⟩).comap (Iso.hom e))
      (non_top_lift_iso_zero hres T j hj hb s hpr hMarkedAdmissible)).trans
    (Scheme.IdealSheafData.comap_id _)

private theorem non_top_initial_center_subset_divisor (hres : BlowupRestrictionProperty.{u})
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    (((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).center 0).support :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).obj2 0)) ⊆
      ((((T.boundary.get ⟨j, hj⟩).comap
          (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
            hMarkedAdmissible).isoZero.hom).support) :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).obj2 0)) := by
  rw [non_top_lift_center_zero hres T j hj hb s hpr hMarkedAdmissible,
    non_top_boundary_comap_iso_zero hres T j hj hb s hpr hMarkedAdmissible]
  exact hInduction11.componentDim T hV j hj

private theorem non_top_initial_center_open_on_divisor
    (hres : BlowupRestrictionProperty.{u})
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    IsOpen (⇑((T.boundary.get ⟨j, hj⟩).comap
        (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).isoZero.hom).subschemeι ⁻¹'
      ((((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).center 0).support) :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).obj2 0))) := by
  rw [non_top_lift_center_zero hres T j hj hb s hpr hMarkedAdmissible,
    non_top_boundary_comap_iso_zero hres T j hj hb s hpr hMarkedAdmissible]
  exact hInduction11.componentSmooth T hV j hj

private theorem non_top_center_succ_eq_pushforward (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
        hMarkedAdmissible).center (t + 1) =
      pushforwardIdeal (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
        (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t)
        (s.center t) :=
  BoundaryStepCompatibility.lift_boundary_center_eq_pushforward hres blowup_preserves_noetherian
    T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t

private theorem non_top_tail_center_subset_divisor (hres : BlowupRestrictionProperty.{u})
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) (t : ℕ) :
    (((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).center (t + 1)).support :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).obj2 (t + 1))) ⊆
      ((nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).support :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).obj2 (t + 1))) := by
  have := BoundaryStepCompatibility.boundary_stage_map_closed_immersion hres
    blowup_preserves_noetherian T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
    (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t
  rw [non_top_center_succ_eq_pushforward hres T j hj hb s hpr hMarkedAdmissible t]
  exact hInduction11.closedImmCompat _ _
    (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t)
    (s.center t)

private theorem non_top_stage_ker_strict_transform (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    ∀ t < s.length,
      AlgebraicGeometry.Scheme.Hom.ker
          (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
            (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr
            (t + 1)) =
        strictTransformIdeal
          ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
              (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).map (t + 1))
          ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
              (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).center (t + 1))
          (AlgebraicGeometry.Scheme.Hom.ker
            (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr
              t)) := by
  intro t ht
  rw [BlowupSequenceData.prependIdentityBlowup_map_succ, BlowupSequenceData.prependIdentityBlowup_center_succ]
  exact lifted_center_boundary_stage_ker_compat hres T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
    (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t ht

private theorem non_top_tail_divisor_succ (hres : BlowupRestrictionProperty.{u})
    (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    ∀ t < s.length,
      nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible (t + 1) =
        strictTransformIdeal
          (((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                  (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                  (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).toMarked
              T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2.stepMap2 (t + 1))
          (((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
                  (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                  (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).toMarked
              T.structureMap2 T.ideal T.mult T.boundary hMarkedAdmissible).toPrincipalization2.center (t + 1))
          (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t) := by
  intro t ht
  rw [MarkedBlowupSequenceData.toPrincipalization_stepMap, MarkedBlowupSequenceData.toPrincipalization_center]
  exact non_top_stage_ker_strict_transform hres T j hj hb s hpr t ht

private theorem non_top_tail_divisor_smooth_cartier (hres : BlowupRestrictionProperty.{u})
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hO : T.OrderBoundedByMult) (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hNonzero : BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    ∀ t ≤ s.length,
      IsSmoothEffectiveCartierDivisor
        ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).stageStructureMap (t + 1))
        (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t) :=
  hInduction11.resolveSmooth T hV hO hD j hj hNonzero hb hStdBoundary s hpr hMarkedAdmissible

private theorem non_top_tail_divisor_zero (hres : BlowupRestrictionProperty.{u})
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary) :
    nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible 0 =
      ((T.boundary.get ⟨j, hj⟩).comap
          (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
            hMarkedAdmissible).isoZero.hom).comap
        ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).stepMap2 0) :=
  hInduction11.non_top_boundary_stage_zero_ker T j hj hb s hpr hMarkedAdmissible

private theorem non_top_final_order_locus_inter_empty
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hO : T.OrderBoundedByMult) (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hNonzero : BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary)
    (hfin : orderLocus (s.ideal s.length) T.mult = ∅) :
    orderLocus
        ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).ideal (s.length + 1)) T.mult ∩
      ((nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible s.length).support :
        Set ↥((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
          hMarkedAdmissible).obj2 (s.length + 1))) = ∅ :=
  hAlgorithm.lift_order_locus_disjoint_of_nonTop T hV hO hD j hj hNonzero hb hStdBoundary s hpr hfin

private theorem non_top_restricted_center_condition (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hO : T.OrderBoundedByMult) (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hNonzero : BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary)
    (hStageHyp2 : ∀ t < s.length,
      CenterCondition (s.obj2 t) (s.stageStructureMap t) (s.ideal t) T.mult (s.boundarySupport t) (s.center t)) :
    ∀ t < s.length,
      ∃ J : (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subscheme.IdealSheafData,
        SupportContainsNoComponent J ∧
        (∀ x : ↥(nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subscheme,
            (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subschemeι x ∉
                (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
                  hMarkedAdmissible).boundarySupportExcept j (t + 1) →
              ∃ V : (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subscheme.Opens, x ∈ V ∧
                J.comap V.ι =
                  (((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
                      hMarkedAdmissible).ideal (t + 1)).comap
                    (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subschemeι).comap V.ι) ∧
        CenterCondition (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subscheme
          ((nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subschemeι ≫
            (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
              hMarkedAdmissible).stageStructureMap (t + 1)) J T.mult
          (⇑(nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subschemeι ⁻¹'
            (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
              hMarkedAdmissible).boundarySupportExcept j (t + 1))
          (((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
            hMarkedAdmissible).center (t + 1)).comap
              (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible t).subschemeι) := by
  intro t ht
  have := BoundaryStepCompatibility.boundary_stage_map_closed_immersion hres
    blowup_preserves_noetherian T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
    (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t
  exact center_condition_on_kernel_subscheme
    (BoundaryStepCompatibility.boundaryStageMap hres blowup_preserves_noetherian T j hj
      (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr t)
    (s.stageStructureMap t)
    ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
      hMarkedAdmissible).stageStructureMap (t + 1))
    (s.ideal t) (s.center t) T.mult (s.boundarySupport t)
    ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
      hMarkedAdmissible).boundarySupportExcept j (t + 1))
    ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
      hMarkedAdmissible).ideal (t + 1))
    ((BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr
      hMarkedAdmissible).center (t + 1))
    (hInduction11.stage_structure_map_lift_of_non_top T j hj hb s hpr hMarkedAdmissible t)
    (hInduction11.boundary_support_subset_of_non_top T j hj hb s hpr hMarkedAdmissible t ht)
    (hAlgorithm.boundedSequenceCondition T hV hO hD j hj hNonzero hb hStdBoundary s hpr t (le_of_lt ht))
    (non_top_center_succ_eq_pushforward hres T j hj hb s hpr hMarkedAdmissible t)
    (MarkedBlowupSequence.ideal_not_contains_component divisor_support_avoids_components hStdBoundary s t (le_of_lt ht))
    (hStageHyp2 t ht)

private theorem boundary_sequence_of_non_top (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (T : ResolutionProblem.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.Valid3)
    (hO : T.OrderBoundedByMult) (hD : T.DifferentialPowerCondition hV.locallyOfFiniteType)
    (j : ℕ) (hj : j < T.boundary.length)
    (hNonzero : BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤)
    (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj))
    (hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3)
    (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (hMarkedAdmissible : (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
        (BoundaryStepCompatibility.liftBoundaryResolution hres blowup_preserves_noetherian T j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s
          hpr)).MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary)
    (hStageHyp2 : ∀ t < s.length,
      CenterCondition (s.obj2 t) (s.stageStructureMap t) (s.ideal t) T.mult (s.boundarySupport t) (s.center t))
    (hfin : orderLocus (s.ideal s.length) T.mult = ∅) :
    HasBoundaryDivisorSequence T j hj
      (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr hMarkedAdmissible) :=
  boundary_sequence_of_initial_pullback j hj _ s.length (non_top_lift_length hres T j hj hb s hpr hMarkedAdmissible)
    ((T.boundary.get ⟨j, hj⟩).comap
      (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr hMarkedAdmissible).isoZero.hom)
    (nonTopTailDivisor hres T j hj hb s hpr hMarkedAdmissible)
    (hInduction11.componentLift T hV j hj
      (BoundaryStepCompatibility.liftedResolutionOfNonTop hres blowup_preserves_noetherian T j hj hb s hpr hMarkedAdmissible))
    (non_top_tail_divisor_smooth_cartier hres hInduction11 T hV hO hD j hj hNonzero hb hStdBoundary s hpr hMarkedAdmissible)
    rfl
    (non_top_initial_center_subset_divisor hres hInduction11 T hV j hj hb s hpr hMarkedAdmissible)
    (fun t _ => non_top_tail_center_subset_divisor hres hInduction11 T j hj hb s hpr hMarkedAdmissible t)
    (non_top_initial_center_open_on_divisor hres hInduction11 T hV j hj hb s hpr hMarkedAdmissible)
    (non_top_tail_divisor_zero hres hInduction11 T j hj hb s hpr hMarkedAdmissible)
    (non_top_tail_divisor_succ hres T j hj hb s hpr hMarkedAdmissible)
    (non_top_final_order_locus_inter_empty hres hAlgorithm T hV hO hD j hj hNonzero hb hStdBoundary s hpr hMarkedAdmissible hfin)
    (non_top_restricted_center_condition hres hAlgorithm hInduction11 T hV hO hD j hj hNonzero hb hStdBoundary s hpr hMarkedAdmissible hStageHyp2)

theorem step_algorithm_boundary_sequence
    (hres : BlowupRestrictionProperty.{u})
    (hAlgorithm : BoundaryLiftCompatibility hres blowup_preserves_noetherian)
    (hInduction11 : BoundaryDivisorCompatibility hres blowup_preserves_noetherian)
    (n : ℕ) (L O : ResolutionAlgorithm.{u})
    (hL : TowerCompatibility (fun d => d < n) L O) (j : ℕ) :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.dim ≤ n → T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ hj : j < T.boundary.length,
        ∃ (D : (t : ℕ) → (((resolutionComponents hres).stepAlgorithm L j T).obj2 t).IdealSheafData)
          (b : Bool),
          (∀ t ≤ ((resolutionComponents hres).stepAlgorithm L j T).length,
              IsSmoothEffectiveCartierDivisor (((resolutionComponents hres).stepAlgorithm L j T).stageStructureMap t) (D t)) ∧
          D 0 = (T.boundary.get ⟨j, hj⟩).comap
              ((resolutionComponents hres).stepAlgorithm L j T).isoZero.hom ∧
          (∀ t < ((resolutionComponents hres).stepAlgorithm L j T).length,
              ((((resolutionComponents hres).stepAlgorithm L j T).center t).support :
                  Set ↥(((resolutionComponents hres).stepAlgorithm L j T).obj2 t)) ⊆
                ((D t).support : Set ↥(((resolutionComponents hres).stepAlgorithm L j T).obj2 t))) ∧
          (b = true →
            0 < ((resolutionComponents hres).stepAlgorithm L j T).length ∧
            IsOpen (⇑(D 0).subschemeι ⁻¹'
              (((((resolutionComponents hres).stepAlgorithm L j T).center 0).support :
                Set ↥(((resolutionComponents hres).stepAlgorithm L j T).obj2 0)))) ∧
            D 1 = (D 0).comap (((resolutionComponents hres).stepAlgorithm L j T).stepMap2 0)) ∧
          (∀ t < ((resolutionComponents hres).stepAlgorithm L j T).length, (b = true → t ≠ 0) →
              D (t + 1) =
                strictTransformIdeal (((resolutionComponents hres).stepAlgorithm L j T).stepMap2 t)
                  (((resolutionComponents hres).stepAlgorithm L j T).center t) (D t)) ∧
          (orderLocus ((resolutionComponents hres).stepAlgorithm L j T).finalIdeal T.mult ∩
              ((D ((resolutionComponents hres).stepAlgorithm L j T).length).support :
                Set ↥(((resolutionComponents hres).stepAlgorithm L j T).obj2
                  ((resolutionComponents hres).stepAlgorithm L j T).length)) = ∅) ∧
          (∀ t < ((resolutionComponents hres).stepAlgorithm L j T).length, (b = true → t ≠ 0) →
            ∃ J : (D t).subscheme.IdealSheafData,
              SupportContainsNoComponent J ∧
              (∀ x : ↥(D t).subscheme,
                  (D t).subschemeι x ∉
                      ((resolutionComponents hres).stepAlgorithm L j T).boundarySupportExcept j t →
                    ∃ V : (D t).subscheme.Opens, x ∈ V ∧
                      J.comap V.ι =
                        ((((resolutionComponents hres).stepAlgorithm L j T).ideal t).comap
                          (D t).subschemeι).comap V.ι) ∧
              CenterCondition (D t).subscheme
                ((D t).subschemeι ≫ ((resolutionComponents hres).stepAlgorithm L j T).stageStructureMap t) J T.mult
                (⇑(D t).subschemeι ⁻¹'
                  ((resolutionComponents hres).stepAlgorithm L j T).boundarySupportExcept j t)
                ((((resolutionComponents hres).stepAlgorithm L j T).center t).comap (D t).subschemeι)) := by
  intro T hV hdim hO hD hj
  have hNoetherian : AlgebraicGeometry.IsNoetherian T.scheme :=
    BoundaryStepCompatibility.is_noetherian_of_standard T hV
  show HasBoundaryDivisorSequence T j hj ((resolutionComponents hres).stepAlgorithm L j T)
  rw [stepAlgorithm_eq_boundaryStep hres L j T]
  by_cases hcs : orderLocus T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [BoundaryStepCompatibility.boundary_step_of_empty_orderLocus hres blowup_preserves_noetherian T
      (fun S _ => L S) j hj hcs]
    exact boundary_sequence_of_length_zero j hj
      (trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary)
      (trivialMarkedSequence_length T.structureMap2 T.ideal T.mult T.boundary)
      (hInduction11.componentLift T hV j hj
        (trivialMarkedSequence T.structureMap2 T.ideal T.mult T.boundary)) hcs
  · have hOrderNonempty : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases BoundaryStepCompatibility.boundary_step_decomposition hres hAlgorithm L j T hV hj hO hD hcs with
      ⟨htop, hpr, hDerived3, heq⟩ | ⟨hNonzero, hb, hpr, hDerived3, heq⟩
    · have hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 :=
        hAlgorithm.fibreStep T hV hO hD j hj htop
      have hDimLt : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).dim < n :=
        lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hOrderNonempty j hj
          (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T)) hdim
      have hfin : orderLocus ((L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).ideal
          (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)).length) T.mult = ∅ := by
        have hr := hL.output_satisfies_requirement (BoundaryStepCompatibility.boundaryProblemOfTop T j hj) hStdBoundary hDimLt
        rw [MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top, MarkedBlowupSequence.final_ideal_def] at hr
        exact hr
      rw [heq hDerived3]
      exact boundary_sequence_of_top hres hAlgorithm hInduction11 T hV hO hD j hj htop hStdBoundary
        (L (BoundaryStepCompatibility.boundaryProblemOfTop T j hj)) hpr hDerived3
        (fun t ht => hL.cert (BoundaryStepCompatibility.boundaryProblemOfTop T j hj) hStdBoundary hDimLt t ht) hfin
    · have hStdBoundary : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 :=
        hAlgorithm.stageCondition T hV hO hD j hj hNonzero
      have hDimLt : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).dim < n :=
        lt_of_lt_of_le (hAlgorithm.restricted_boundary_dim_lt T hV hOrderNonempty j hj
          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj)) hdim
      have hfin : orderLocus ((L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).ideal
          (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)).length) T.mult = ∅ := by
        have hr := hL.output_satisfies_requirement (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj) hStdBoundary hDimLt
        rw [MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top, MarkedBlowupSequence.final_ideal_def] at hr
        exact hr
      rw [heq hDerived3]
      exact boundary_sequence_of_non_top hres hAlgorithm hInduction11 T hV hO hD j hj hNonzero hb hStdBoundary
        (L (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj)) hpr hDerived3
        (fun t ht => hL.cert (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj) hStdBoundary hDimLt t ht) hfin

end SchemeGeometry

end
