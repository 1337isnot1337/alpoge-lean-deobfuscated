/- Reading edition
Packages admissibility conditions for lifting resolutions in both boundary component cases
and derives the general boundary lift hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryComponentCentersInOrderLoci
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.B.BoundaryRestrictionDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.S.StandardBoundaryProblemOfUnitIdeal
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure BoundaryLiftAdmissibility (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) : Prop where
  boundaryTransform :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ →
            (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
                (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents),
                (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
                      (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).MarkedAdmissible
                  T.structureMap2 T.ideal T.mult T.boundary
  liftStep :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
            ∀ (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme)
                (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
              (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
                  (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents),
                  (BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                        (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                          (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).MarkedAdmissible
                    T.structureMap2 T.ideal T.mult T.boundary
  stageCondition :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ → (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3
  pointwiseCondition :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ →
            (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
                (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents),
                ∀ i ≤ s.length,
                  ∀ (x : ↥((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                            (BoundaryStepCompatibility.identityPullbackIdeal T)
                            (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).obj i)),
                    orderAt ((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                          (BoundaryStepCompatibility.identityPullbackIdeal T)
                          (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).controlledIdeal
                        T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  boundedPointwiseCondition :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
            ∀ (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme)
                (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
              (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
                  (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents),
                  ∀ i ≤ s.length + 1,
                    ∀ (x : ↥((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                              (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                                (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                                (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).obj i)),
                      orderAt ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                            (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).controlledIdeal
                          T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  lift_order_locus_disjoint_of_top :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ →
            (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
                (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents),
                orderLocus (s.ideal s.length) T.mult = ∅ →
                  orderLocus ((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                          (BoundaryStepCompatibility.identityPullbackIdeal T)
                          (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).controlledIdeal
                        T.ideal T.mult s.length) T.mult ∩
                      ↑(AlgebraicGeometry.Scheme.Hom.ker
                          (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj
                            (BoundaryStepCompatibility.identityPullbackIdeal T)
                            (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr s.length)).support = ∅
  lift_order_locus_disjoint_of_nonTop :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
            ∀ (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme)
                (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
              (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
                  (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents),
                  orderLocus (s.ideal s.length) T.mult = ∅ →
                    orderLocus ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                            (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).controlledIdeal
                          T.ideal T.mult (s.length + 1)) T.mult ∩
                        (((AlgebraicGeometry.Scheme.Hom.ker
                            (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj
                              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr s.length)).support :
                          Set ↥((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                              (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                              (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr).obj s.length))) = ∅
  pullbackCompatibility :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : BlowupSequenceData S) (d' : BlowupSequenceData S') (hc : d.CentersAvoidComponents) (hc' : d'.CentersAvoidComponents),
          isPullbackAfterOmittingEmptyCenters ψ d'.toBlowupSequence d.toBlowupSequence →
            isPullbackAfterOmittingEmptyCenters φ (pushforwardBlowupSequence σ' d' hres hno hc').toBlowupSequence
              (pushforwardBlowupSequence σ d hres hno hc).toBlowupSequence
  pullbackComparison :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : BlowupSequenceData S) (d' : BlowupSequenceData S') (hc : d.CentersAvoidComponents) (hc' : d'.CentersAvoidComponents),
          IsSequencePullback ψ d'.toBlowupSequence d.toBlowupSequence →
            IsSequencePullback φ (pushforwardBlowupSequence σ' d' hres hno hc').toBlowupSequence
              (pushforwardBlowupSequence σ d hres hno hc).toBlowupSequence
  sequenceCondition :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤ →
            (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Valid3 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (BoundaryStepCompatibility.boundaryProblemOfTop T j hj).Resolution3)
                (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents),
                ∀ i ≤ s.length,
                  ((BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
                            (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr).controlledIdeal
                        T.ideal T.mult i).comap
                      (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj (BoundaryStepCompatibility.identityPullbackIdeal T)
                        (BoundaryStepCompatibility.identityPullbackBoundary T) s hpr i) = s.ideal i
  boundedSequenceCondition :
    ∀ (T : ResolutionProblem.{u}) (hV : T.Valid3), T.OrderBoundedByMult →
      T.DifferentialPowerCondition hV.locallyOfFiniteType →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          BoundaryStepCompatibility.boundaryComponentIdeal T j hj ≠ ⊤ →
            ∀ (hb : isBlowup (CategoryTheory.CategoryStruct.id T.scheme)
                (BoundaryStepCompatibility.boundaryComponentIdeal T j hj)),
              (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Valid3 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (BoundaryStepCompatibility.boundaryProblemOfNonTop T j hj).Resolution3)
                  (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).CentersAvoidComponents),
                  ∀ i ≤ s.length,
                    ((BlowupSequenceData.prependIdentityBlowup (BoundaryStepCompatibility.boundaryComponentIdeal T j hj) hb
                              (BoundaryStepCompatibility.liftBoundaryResolution hres hno T j hj
                                (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                                (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr)).controlledIdeal
                          T.ideal T.mult (i + 1)).comap
                        (BoundaryStepCompatibility.boundaryStageMap hres hno T j hj
                          (BoundaryStepCompatibility.identityBlowupTransformIdeal T j hj)
                          (BoundaryStepCompatibility.identityBlowupBoundary T j hj) s hpr i) = s.ideal i
  baseChangeCompatibility :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
        (T.baseChange2 L f).Valid3 →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hj' : j < (T.baseChange2 L f).boundary.length),
            BoundaryStepCompatibility.boundaryComponentIdeal (T.baseChange2 L f) j hj' =
              (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap
                (CategoryTheory.Limits.pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
  morphismCompatibility :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Y : AlgebraicGeometry.Scheme.{u})
        (q : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        CategoryTheory.CategoryStruct.comp h T.structureMap2 = q →
          (T.pullbackAlong Y q h).Valid3 →
            ∀ (j : ℕ) (hj : j < T.boundary.length)
              (hj' : j < (T.pullbackAlong Y q h).boundary.length),
              BoundaryStepCompatibility.boundaryComponentIdeal (T.pullbackAlong Y q h) j hj' =
                (BoundaryStepCompatibility.boundaryComponentIdeal T j hj).comap h
  boundary_ideal_top_of_pushforward_one :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (j : ℕ) (hj : j < T.boundary.length)
        (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData),
        T.mult = 1 →
          (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
                (CategoryTheory.CategoryStruct.comp (T.boundary.get ⟨j, hj⟩).subschemeι
                  T.structureMap2) J
                (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
                  (T.boundary.eraseIdx j))).Valid3 →
            T.ideal = pushforwardIdeal (T.boundary.get ⟨j, hj⟩).subschemeι J →
              BoundaryStepCompatibility.boundaryComponentIdeal T j hj = ⊤

theorem BoundaryLiftAdmissibility.to_boundary_lift_hypotheses {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} (h : BoundaryLiftAdmissibility hres hno) :
    BoundaryLiftHypotheses hres hno :=
  { boundaryEntry := fun T hV _ j hj =>
      boundary_component_pow_dvd_ideal T hV j hj
    boundaryTransform := h.boundaryTransform
    liftStep := h.liftStep
    identity_is_boundary_blowup := fun T hV j hj => identity_is_boundary_blowup T hV j hj
    fibreStep := fun T hV hProp hHeightSum j hj fibreInterp =>
      BoundaryStepCompatibility.standard_boundaryProblemOfTop T hV hProp hHeightSum j hj fibreInterp
    stageCondition := h.stageCondition
    pointwiseCondition := h.pointwiseCondition
    boundedPointwiseCondition := h.boundedPointwiseCondition
    lift_order_locus_disjoint_of_top := h.lift_order_locus_disjoint_of_top
    lift_order_locus_disjoint_of_nonTop := h.lift_order_locus_disjoint_of_nonTop
    pullbackCompatibility := h.pullbackCompatibility
    pullbackComparison := h.pullbackComparison
    sequenceCondition := h.sequenceCondition
    boundedSequenceCondition := h.boundedSequenceCondition
    baseChangeCompatibility := h.baseChangeCompatibility
    morphismCompatibility := h.morphismCompatibility
    boundary_ideal_top_of_pushforward_one := h.boundary_ideal_top_of_pushforward_one
    transferStep2 := fun T hV j hj => smooth_boundary_component T hV j hj
    boundary_component_normal_crossings := fun T hV j hj => boundary_component_normal_crossings T hV j hj
    boundaryStep2 := fun T hV j hj => boundary_support_subset_order_locus T hV j hj }

end SchemeGeometry

end
