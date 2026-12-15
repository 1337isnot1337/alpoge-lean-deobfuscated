/- Reading edition
Lifts resolutions of restricted boundary problems to ambient blowup sequences under
restriction and Noetherianity assumptions, identifying their centers, stagewise closed
immersions and lengths.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace BoundaryStepCompatibility

noncomputable abbrev boundaryProblemOfTop (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ResolutionProblem.{u} :=
  restrictedBoundaryProblem T j hj (identityPullbackIdeal T) (identityPullbackBoundary T)

noncomputable abbrev boundaryProblemOfNonTop (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ResolutionProblem.{u} :=
  restrictedBoundaryProblem T j hj (identityBlowupTransformIdeal T j hj) (identityBlowupBoundary T j hj)

theorem is_noetherian_of_standard (T : ResolutionProblem.{u}) (hV : T.Valid3) :
    AlgebraicGeometry.IsNoetherian T.scheme :=
  hV.is_noetherian

noncomputable def liftBoundaryResolution (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    BlowupSequenceData T.scheme :=
  pushforwardBlowupSequence (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr

noncomputable def boundaryStageMap (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (n : ℕ) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.obj n ⟶
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj n :=
  pushforwardStageEmbedding (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr n

theorem lift_boundary_center_eq_pushforward (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (n : ℕ) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center n =
      pushforwardIdeal (boundaryStageMap hres hno T j hj I₀ E₀ s hpr n) (s.center n) := by
  exact pushforward_blowup_sequence_center (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr n

theorem boundary_stage_map_closed_immersion
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (boundaryStageMap hres hno T j hj I₀ E₀ s hpr n) := by
  exact pushforward_stage_embedding_closed (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr n

theorem lift_boundary_resolution_length (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) :
    (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).length = s.length := by
  exact pushforward_blowup_sequence_length (T.boundary.get ⟨j, hj⟩).subschemeι
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData hres hno hpr

end BoundaryStepCompatibility

structure BoundaryLiftCompatibility (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) : Prop where
  boundaryEntry : ∀ (T : ResolutionProblem.{u}), T.Valid3 → T.OrderBoundedByMult →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        BoundaryStepCompatibility.boundaryComponentIdeal T j hj ^ T.mult * J = T.ideal
  boundaryTransform : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ → (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents),
        (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
            (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary
  liftStep : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
      ∀ (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
      (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents),
        (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
            (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
          T.structureMap2 T.ideal T.mult T.boundary
  identity_is_boundary_blowup : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)
  restricted_boundary_dim_lt : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    (orderLocus T.ideal T.mult).Nonempty →
    ∀ (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
      (E₀ : List T.scheme.IdealSheafData),
      (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim
  fibreStep : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ → (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3
  stageCondition : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ → (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3
  pointwiseCondition : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ → (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
            (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).obj i),
          orderAt ((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
            (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).controlledIdeal T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  boundedPointwiseCondition : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
      ∀ (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
      (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
            (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).obj i),
          orderAt ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
            (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).controlledIdeal T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  lift_order_locus_disjoint_of_top : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ → (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents),
        orderLocus (s.ideal s.length) T.mult = (∅ : Set ↥(s.obj2 s.length)) →
        (orderLocus ((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
              (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).controlledIdeal T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj
                (BoundaryStepCompatibility.identityPullbackIdeal T) (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr
                s.length)).support :
              Set ↥((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
                (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).obj s.length))) = ∅
  lift_order_locus_disjoint_of_nonTop : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
      ∀ (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
      (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents),
        orderLocus (s.ideal s.length) T.mult = (∅ : Set ↥(s.obj2 s.length)) →
        (orderLocus ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                  (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).controlledIdeal T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj
                (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj) (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr
                s.length)).support :
              Set ↥((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr).obj s.length))) = ∅
  sequenceCompat : ∀ (T : ResolutionProblem.{u}), T.Valid3 → 1 ≤ T.mult → ∀ s : T.Resolution3,
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents
  pullbackCompatibility : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : BlowupSequenceData S) (d' : BlowupSequenceData S') (hc : d.CentersAvoidComponents)
        (hc' : d'.CentersAvoidComponents),
        isPullbackAfterOmittingEmptyCenters ψ d'.toBlowupSequence d.toBlowupSequence →
        isPullbackAfterOmittingEmptyCenters φ (pushforwardBlowupSequence σ' d' hres hno hc').toBlowupSequence
          (pushforwardBlowupSequence σ d hres hno hc).toBlowupSequence
  pullbackComparison : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : BlowupSequenceData S) (d' : BlowupSequenceData S') (hc : d.CentersAvoidComponents)
        (hc' : d'.CentersAvoidComponents),
        IsSequencePullback ψ d'.toBlowupSequence d.toBlowupSequence →
        IsSequencePullback φ (pushforwardBlowupSequence σ' d' hres hno hc').toBlowupSequence
          (pushforwardBlowupSequence σ d hres hno hc).toBlowupSequence
  sequenceCondition : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ → (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (i : ℕ),
        i ≤ s.length →
        ((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
              (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).controlledIdeal T.ideal T.mult i).comap
            (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
              (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr i) = s.ideal i
  boundedSequenceCondition : ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
    T.DifferentialPowerCondition hV.locallyOfFiniteType → ∀ (j : ℕ) (hj : j < T.boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
      ∀ (hb : isBlowup (𝟙 T.scheme) (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
      (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
        (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (i : ℕ),
        i ≤ s.length →
        ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
              (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).controlledIdeal T.ideal T.mult
              (i + 1)).comap
            (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr i) = s.ideal i
  baseChangeCompatibility : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.baseChange2 L f).Valid3 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.baseChange2 L f).boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal (T.baseChange2 L f) j hj' =
        (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap
          (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
  morphismCompatibility : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
      (T.pullbackAlong Y q h).Valid3 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.pullbackAlong Y q h).boundary.length),
      BoundaryStepCompatibility.boundaryComponentIdeal (T.pullbackAlong Y q h) j hj' =
        (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap h
  boundary_ideal_top_of_pushforward_one : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.structureMap2) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).Valid3 →
      T.ideal = pushforwardIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J →
      BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤
  is_open_boundary_components_standard : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
        connectedComponent x ⊆
          ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult}
  transferStep2 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).subschemeι ≫ T.structureMap2)
  boundary_component_normal_crossings : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      CenterHasNormalCrossings T.structureMap2 (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) T.boundary
  boundaryStep2 : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((BoundaryStepCompatibility.boundaryComponentIdeal T j hj).support : Set ↥T.scheme)) ⊆
        orderLocus T.ideal T.mult

end SchemeGeometry
