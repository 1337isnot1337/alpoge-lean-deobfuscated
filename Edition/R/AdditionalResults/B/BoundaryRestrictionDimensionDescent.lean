/- Reading edition
Proves that boundary restriction lowers dimension when the order locus is nonempty,
establishes openness of selected components and packages hypotheses for lifting boundary
resolutions.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CartierSupportAvoidsComponents
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.K.KrullDimensionDropForClosedSubsets
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryResolutionBranchFormulas
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem krull_dim_ne_bot_of_nonempty (X : Scheme.{u}) [Nonempty ↥X] :
    topologicalKrullDim ↥X ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (IrreducibleCloseds ↥X) = ⊥ := hb
  have hE : IsEmpty (IrreducibleCloseds ↥X) := Order.krullDim_eq_bot_iff.mp hb'
  obtain ⟨x⟩ := ‹Nonempty ↥X›
  exact hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem one_le_scheme_dim_of_nonempty (X : Scheme.{u}) [Nonempty ↥X] : 1 ≤ schemeDimNat X := by
  rw [schemeDimNat_eq]
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (krull_dim_ne_bot_of_nonempty X)
  rw [← hn, krullDimToNat_coe]
  exact Nat.le_add_left 1 _

theorem scheme_dim_eq_zero_of_empty (X : Scheme.{u}) [IsEmpty ↥X] : schemeDimNat X = 0 := by
  have hE : IsEmpty (IrreducibleCloseds ↥X) := by
    constructor
    intro C
    obtain ⟨x, -⟩ := C.2.1
    exact isEmptyElim x
  have h : topologicalKrullDim ↥X = ⊥ := Order.krullDim_eq_bot_iff.mpr hE
  rw [schemeDimNat_eq, h, krullDimToNat_bot]

private theorem subscheme_homeomorph_range {X : Scheme.{u}} (D : X.IdealSheafData) :
    Nonempty (↥D.subscheme ≃ₜ ↥(Set.range ⇑D.subschemeι)) :=
  ⟨(Scheme.Hom.isClosedEmbedding D.subschemeι).toIsEmbedding.toHomeomorph⟩

private theorem is_closed_subscheme_range {X : Scheme.{u}} (D : X.IdealSheafData) :
    IsClosed (Set.range ⇑D.subschemeι) :=
  (Scheme.Hom.isClosedEmbedding D.subschemeι).isClosed_range

theorem cartier_subscheme_dim_lt (X : Scheme.{u}) [Nonempty ↥X]
    (hfin : topologicalKrullDim ↥X < ⊤) (D : X.IdealSheafData) (hD : isEffectiveCartierIdeal D) :
    schemeDimNat D.subscheme < schemeDimNat X := by
  rcases isEmpty_or_nonempty ↥D.subscheme with hem | hNonzero
  · have := hem
    rw [scheme_dim_eq_zero_of_empty D.subscheme]
    exact lt_of_lt_of_le Nat.zero_lt_one (one_le_scheme_dim_of_nonempty X)
  · have := hNonzero
    obtain ⟨e⟩ := subscheme_homeomorph_range D
    have hrange : Set.range ⇑D.subschemeι = (D.support : Set ↥X) :=
      Scheme.IdealSheafData.range_subschemeι D
    refine scheme_dim_lt_of_closed_no_component X D.subscheme (Set.range ⇑D.subschemeι)
      (is_closed_subscheme_range D) ?_ ?_ hfin e
    · exact Set.range_nonempty _
    · intro C hC hsub
      rw [hrange] at hsub
      exact hD.component_not_subset_support hC hsub

theorem is_open_components_subset {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (P : Set X) : IsOpen {x : X | connectedComponent x ⊆ P} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, is_open_connected_component X x,
    mem_connectedComponent⟩
  intro y hy
  show connectedComponent y ⊆ P
  rw [← connectedComponent_eq hy]
  exact hx

theorem is_open_subscheme_components_subset (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] (D : X.IdealSheafData) (P : Set ↥X) :
    IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' P} := by
  have := SchemeGeometry.noetherian_space_subscheme D
  exact is_open_components_subset _

theorem resolution_centers_avoid_components2 (T : ResolutionProblem.{u}) (hV : T.Valid3) (_hm : 1 ≤ T.mult)
    (s : T.Resolution3) : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents :=
  MarkedBlowupSequence.resolution_centers_avoid_components divisor_support_avoids_components hV s

theorem is_open_boundary_components_standard (T : ResolutionProblem.{u}) (hV : T.Valid3) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult} := by
  have := hV.is_noetherian
  have hN : NoetherianSpace ↥T.scheme := inferInstance
  obtain ⟨e⟩ := subscheme_homeomorph_range (T.boundary.get ⟨j, hj⟩)
  have : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherianSpace_of_surjective _ e.symm.continuous e.symm.surjective
  exact is_open_components_subset _

theorem is_open_boundary_components_noeth (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' orderLocus T.ideal T.mult} :=
  is_open_subscheme_components_subset T.scheme
    (T.boundary.get ⟨j, hj⟩) (orderLocus T.ideal T.mult)

private theorem boundary_get_mem (T : ResolutionProblem.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
  simp

theorem restricted_boundary_dim_lt (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (hNonzero : (orderLocus T.ideal T.mult).Nonempty) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) :
    (BoundaryStepCompatibility.restrictedBoundaryProblem T j hj I₀ E₀).dim < T.dim := by
  obtain ⟨x, -⟩ := hNonzero
  have : Nonempty ↥T.scheme := ⟨x⟩
  have hBoundaryProp : IsSmoothEffectiveCartierDivisor T.structureMap2 (T.boundary.get ⟨j, hj⟩) :=
    hV.hChart8.1 _ (boundary_get_mem T j hj)
  have hBoundaryProp2 : isEffectiveCartierIdeal (T.boundary.get ⟨j, hj⟩) := hBoundaryProp.1
  have hlt := cartier_subscheme_dim_lt T.scheme
    hV.topologicalKrullDim_lt_top (T.boundary.get ⟨j, hj⟩) hBoundaryProp2
  exact hlt

structure BoundaryLiftHypotheses (hres : BlowupRestrictionProperty.{u})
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

theorem BoundaryLiftHypotheses.totoStepData {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} (h : BoundaryLiftHypotheses hres hno) :
    BoundaryLiftCompatibility hres hno where
  boundaryEntry := h.boundaryEntry
  boundaryTransform := h.boundaryTransform
  liftStep := h.liftStep
  identity_is_boundary_blowup := h.identity_is_boundary_blowup
  restricted_boundary_dim_lt := fun T hV hNonzero j hj I₀ E₀ => restricted_boundary_dim_lt T hV hNonzero j hj I₀ E₀
  fibreStep := h.fibreStep
  stageCondition := h.stageCondition
  pointwiseCondition := h.pointwiseCondition
  boundedPointwiseCondition := h.boundedPointwiseCondition
  lift_order_locus_disjoint_of_top := h.lift_order_locus_disjoint_of_top
  lift_order_locus_disjoint_of_nonTop := h.lift_order_locus_disjoint_of_nonTop
  sequenceCompat := fun T hV hm s => resolution_centers_avoid_components2 T hV hm s
  pullbackCompatibility := h.pullbackCompatibility
  pullbackComparison := h.pullbackComparison
  sequenceCondition := h.sequenceCondition
  boundedSequenceCondition := h.boundedSequenceCondition
  baseChangeCompatibility := h.baseChangeCompatibility
  morphismCompatibility := h.morphismCompatibility
  boundary_ideal_top_of_pushforward_one := h.boundary_ideal_top_of_pushforward_one
  is_open_boundary_components_standard := fun T hV j hj => is_open_boundary_components_standard T hV j hj
  transferStep2 := h.transferStep2
  boundary_component_normal_crossings := h.boundary_component_normal_crossings
  boundaryStep2 := h.boundaryStep2

end SchemeGeometry

end
