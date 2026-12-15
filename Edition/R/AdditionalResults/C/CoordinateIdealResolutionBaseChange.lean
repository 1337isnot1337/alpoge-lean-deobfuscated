/- Reading edition
Combines flat base change for ideal transforms with boundary prefix compatibility to
construct pullback data for coordinate ideal resolutions under field extension.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.F.FlatBaseChangeOfStrictTransforms
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveResolutionBaseChange
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverResolutionProperties
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.P.PartialBoundaryResolutionPullback
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.A.AdaptedHypersurfacesAlongBlowups
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

def BoundedOrderBaseChangeStability (P : ℕ → Prop) : Prop :=
  ∀ (R : ResolutionProblem.{u}) (L : Type u) [Field L] [CharZero L] (f : R.base →+* L),
    R.Valid3 → P R.dim →
    (∀ x : ↥R.scheme, orderAt R.ideal x ≤ (R.mult : ℕ∞)) →
    (∀ hft : AlgebraicGeometry.LocallyOfFiniteType R.structureMap2, R.DifferentialPowerCondition hft) →
      (R.baseChange2 L f).Valid3 ∧
      P (R.baseChange2 L f).dim ∧
      (∀ x : ↥(R.baseChange2 L f).scheme,
        orderAt (R.baseChange2 L f).ideal x ≤ (R.mult : ℕ∞)) ∧
      (∀ hft : AlgebraicGeometry.LocallyOfFiniteType (R.baseChange2 L f).structureMap2,
        (R.baseChange2 L f).DifferentialPowerCondition hft)

theorem ResolutionProblem.base_change_boundary_length (S : ResolutionProblem.{u}) (L : Type u) [Field L]
    (f : S.base →+* L) :
    (S.baseChange2 L f).boundary.length = S.boundary.length := by
  have h : (S.baseChange2 L f).boundary.length
      = (List.map (fun D => D.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f)))
          S.boundary).length :=
    congrArg List.length (S.base_change_boundary L f)
  rw [h]
  simp

namespace CoordinateResolutionBaseChange

private theorem lt_terminal_boundary_length_drop_zero (S : ResolutionProblem.{u})
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h : (s.boundary s.length).length = S.boundary.length + s.length :=
    s.boundary_length s.length le_rfl
  have h2 : (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length
      = S.boundary.length + s.length := by
    simp [h]
  rw [h2]
  omega

private theorem sequence_pullback_of_lengths_zero2 {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : BlowupSequence2 X') (s : BlowupSequence2 X) (ht : t.length = 0) (hs : s.length = 0) :
    Nonempty (SequencePullbackData g t s) :=
  ⟨{ comp := fun i hi =>
        eqToHom (congrArg t.obj2 (show i = 0 by omega)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.obj2 (show (0 : ℕ) = i by omega))
     comp_zero := by simp
     pullback := fun i hi => absurd hi (by omega)
     length_eq := by rw [ht, hs]
     center_eq := fun i hi => absurd hi (by omega) }⟩

private theorem marked_length_eq_of_pullback
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : MarkedBlowupSequenceData p I m E) (t : MarkedBlowupSequenceData p' I' m' E')
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2) :
    t.length = s.length := by
  have h := D.length_eq
  rwa [MarkedBlowupSequenceData.toPrincipalization_length, MarkedBlowupSequenceData.toPrincipalization_length] at h

private def markedStagePullbackMap
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : MarkedBlowupSequenceData p I m E) (t : MarkedBlowupSequenceData p' I' m' E')
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (i : ℕ) (hi : i ≤ t.length) : t.obj i ⟶ s.obj i :=
  D.comp i (t.le_principalization_length hi)

private theorem marked_stage_pullback_map_zero
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (s : MarkedBlowupSequenceData p I m E) (t : MarkedBlowupSequenceData p' I' m' E')
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (h0 : 0 ≤ t.length) :
    markedStagePullbackMap s t D 0 h0 ≫ s.isoZero.hom = t.isoZero.hom ≫ g :=
  D.comp_zero

private theorem transform_at_comap_eq_to_hom {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (H : X.IdealSheafData) (a b : ℕ) (hab : a = b)
    (hh : s.obj a = s.obj b) :
    (CoordinateCoverResolution.transformAt s H b).comap (eqToHom hh) = CoordinateCoverResolution.transformAt s H a := by
  subst hab
  simp

private theorem transform_at_flat_pullback
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (hFlat3 : AlgebraicGeometry.Flat g)
    (s : MarkedBlowupSequenceData p I m E) (t : MarkedBlowupSequenceData p' I' m' E')
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hStagesNoeth : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hStep67 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      CoordinateCoverResolution.transformAt t (H.comap g) i
        = (CoordinateCoverResolution.transformAt s H i).comap (markedStagePullbackMap s t D i hi) := by
  have := hFlat3
  have hlen := marked_length_eq_of_pullback s t D
  intro i
  induction i with
  | zero =>
    intro hi
    rw [CoordinateCoverResolution.transformAt_zero, CoordinateCoverResolution.transformAt_zero,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      marked_stage_pullback_map_zero s t D hi]
  | succ i ih =>
    intro hi
    have hlt : i < t.length := hi
    have hle : i ≤ t.length := le_of_lt hlt
    have := hStagesNoeth (i + 1) (by omega)
    have := hStep67 (i + 1) (by omega)
    have hFlatStep : AlgebraicGeometry.Flat (markedStagePullbackMap s t D i hle) :=
      D.flat_comp i (t.le_principalization_length hle)
    have := hFlatStep
    have hsq : IsPullback (markedStagePullbackMap s t D (i + 1) hi) (t.map i) (s.map i)
        (markedStagePullbackMap s t D i hle) := by
      have h := D.pullback i (t.lt_principalization_length hlt)
      have key : ∀ (a : t.obj (i + 1) ⟶ t.obj i) (b : s.obj (i + 1) ⟶ s.obj i),
          a = t.map i → b = s.map i →
          IsPullback (markedStagePullbackMap s t D (i + 1) hi) a b (markedStagePullbackMap s t D i hle) →
          IsPullback (markedStagePullbackMap s t D (i + 1) hi) (t.map i) (s.map i) (markedStagePullbackMap s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (MarkedBlowupSequenceData.toPrincipalization_stepMap t i)
        (MarkedBlowupSequenceData.toPrincipalization_stepMap s i) h
    have hc : t.center i = (s.center i).comap (markedStagePullbackMap s t D i hle) := by
      have h := D.center_eq i (t.lt_principalization_length hlt)
      have key : ∀ (a : (t.obj i).IdealSheafData) (b : (s.obj i).IdealSheafData),
          a = t.center i → b = s.center i →
          a = b.comap (markedStagePullbackMap s t D i hle) →
          t.center i = (s.center i).comap (markedStagePullbackMap s t D i hle) := by
        rintro a b rfl rfl hh
        exact hh
      exact key _ _ (MarkedBlowupSequenceData.toPrincipalization_center t i)
        (MarkedBlowupSequenceData.toPrincipalization_center s i) h
    have key := strictTransform_comap_flat (s.map i)
      (markedStagePullbackMap s t D i hle) (t.map i) (markedStagePullbackMap s t D (i + 1) hi) hsq (s.center i)
      (CoordinateCoverResolution.transformAt s H i) (s.stepSpec i (by omega))
    rw [CoordinateCoverResolution.transformAt_succ, CoordinateCoverResolution.transformAt_succ, key, ih hle, hc]

private theorem final_transform_flat_pullback
    {k k' : Type u} [Field k] [Field k'] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    (hFlat3 : AlgebraicGeometry.Flat g)
    (s : MarkedBlowupSequenceData p I m E) (t : MarkedBlowupSequenceData p' I' m' E')
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hStagesNoeth : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hStep67 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (H : X.IdealSheafData)
    (top : t.obj t.length ⟶ s.obj s.length)
    (htop : top = markedStagePullbackMap s t D t.length le_rfl
      ≫ eqToHom (congrArg s.obj (marked_length_eq_of_pullback s t D))) :
    CoordinateCoverResolution.finalTransform t (H.comap g)
      = (CoordinateCoverResolution.finalTransform s H).comap top := by
  have h1 := transform_at_flat_pullback hFlat3 s t D hStagesNoeth hStep67 H t.length le_rfl
  rw [CoordinateCoverResolution.finalTransform_eq_transformAt, CoordinateCoverResolution.finalTransform_eq_transformAt, htop,
    Scheme.IdealSheafData.comap_comp,
    transform_at_comap_eq_to_hom s H t.length s.length (marked_length_eq_of_pullback s t D)
      (congrArg s.obj (marked_length_eq_of_pullback s t D))]
  exact h1

private theorem append_boundary_resolution_pullback
    (hderiv : derivIdealCommutesWithBaseChange.{u}) (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T T' : ResolutionProblem.{u}) (hBase73 : P T.dim) (hPDimT : P T'.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimMono2 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))]
    (hV' : (S.baseChange2 L f).Valid3)
    (hOrderBound11 : ∀ x : ↥(S.baseChange2 L f).scheme,
      orderAt (S.baseChange2 L f).ideal x ≤ ((S.baseChange2 L f).mult : ℕ∞))
    (hDimLe6 : (S.baseChange2 L f).dim ≤ T'.dim)
    (hbc : BoundedOrderBaseChangeStability.{u} P)
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (t : MarkedBlowupSequenceData (S.baseChange2 L f).structureMap2 (S.baseChange2 L f).ideal
      (S.baseChange2 L f).mult (S.baseChange2 L f).boundary)
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.baseChange2 L f).structureMap2))
    (D : SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (extra : List (s.obj s.length).IdealSheafData)
    (extra' : List (t.obj t.length).IdealSheafData)
    (hExtraEq : extra' = extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap)
    (keep j : ℕ)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).Valid3)
    (hTransformedSpec : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (CoordinateCoverRecursion.pullbackBoundaryList S L f s t D extra) keep).Valid3)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (CoordinateCoverRecursion.pullbackBoundaryList S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hsep : ∀ ideal5 ∈ (s.boundary s.length).take keep,
      orderLocus (s.ideal s.length) S.mult ∩ (ideal5.support : Set ↥(s.obj s.length)) = ∅)
    (hDisjointLocus : ∀ ideal5 ∈ (t.boundary t.length).take keep,
      orderLocus (t.ideal t.length) (S.baseChange2 L f).mult ∩
        (ideal5.support : Set ↥(t.obj t.length)) = ∅) :
    Nonempty (SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      (CoordinateCoverResolution.appendRecursiveResolution hinv T' (fun S' _ i => A i S') (S.baseChange2 L f) t extra'
        keep j).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') S s extra keep
        j).toPrincipalization2.toBlowupSequence2) := by
  subst hExtraEq
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hdim := hCoverCenter.auxiliary_problem_dim_le hV s hFiniteType extra keep hDimMono2
  have hAuxRecursion := hCoverCenter.auxiliary_problem_dim_le hV' t hLocallyFiniteType (CoordinateCoverRecursion.pullbackBoundaryList S L f s t D extra) keep hDimLe6
  have hP := hmono _ _ hdim hBase73
  have hP2 := hmono _ _ hAuxRecursion hPDimT
  have hPoint11 : ∀ x : ↥(CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).scheme,
      orderAt (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).ideal x
        ≤ ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).mult : ℕ∞) :=
    (ResolutionProblem.order_bounded_by_mult_iff _).mp
      (CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hV hm hO s hFiniteType extra keep hVc)
  have hLocFinTypeAll : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2,
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).DifferentialPowerCondition hft :=
    fun _ => CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hV hm hO s hFiniteType extra keep hVc
  obtain ⟨auxSeq, hPb, hAuxCond, hAuxSpec⟩ :=
    hbc (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep) L f hVc hP hPoint11 hLocFinTypeAll
  exact CoordinateCoverRecursion.append_resolution_base_change_pullback S L f s t D hderiv hCoverCenter hinv P A B j
    (hspec j) T T' extra keep hFiniteType hLocallyFiniteType hV hm hO
    (CoordinateResolutionPullback.marked_stages_locally_noetherian hCoverCenter S hV s) hV' hOrderBound11
    (CoordinateResolutionPullback.marked_stages_locally_noetherian hCoverCenter (S.baseChange2 L f) hV' t) hdim hP hVc hj hsep
    hAuxRecursion hP2 hTransformedSpec hj' hDisjointLocus auxSeq hPb hAuxCond hAuxSpec

private theorem iterate_boundary_resolution_pullback
    (hderiv : derivIdealCommutesWithBaseChange.{u}) (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T T' : ResolutionProblem.{u}) (hBase73 : P T.dim) (hPDimT : P T'.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimMono2 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))]
    (hV' : (S.baseChange2 L f).Valid3)
    (hOrderBound11 : ∀ x : ↥(S.baseChange2 L f).scheme,
      orderAt (S.baseChange2 L f).ideal x ≤ ((S.baseChange2 L f).mult : ℕ∞))
    (hDimLe6 : (S.baseChange2 L f).dim ≤ T'.dim)
    (hbc : BoundedOrderBaseChangeStability.{u} P) :
    ∀ j : ℕ, j ≤ S.boundary.length →
      Nonempty (SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
        (CoordinateCoverResolution.iterateBoundaryResolution hinv T' (fun S' _ i => A i S')
          (S.baseChange2 L f) j).toPrincipalization2.toBlowupSequence2
        (CoordinateCoverResolution.iterateBoundaryResolution hinv T (fun S' _ i => A i S') S
          j).toPrincipalization2.toBlowupSequence2) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero, CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero]
    exact sequence_pullback_of_lengths_zero2 _ _ _
      (trivialMarkedData_sequence_length _ _ _ _) (trivialMarkedData_sequence_length _ _ _ _)
  | succ j ih =>
    intro hj
    obtain ⟨D⟩ := ih (by omega)
    rw [CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ, CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ]
    have hFiniteType := BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter S hV
      (CoordinateCoverResolution.iterateBoundaryResolution hinv T (fun S' _ i => A i S') S j) _ le_rfl
    have hLocallyFiniteType := BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter (S.baseChange2 L f) hV'
      (CoordinateCoverResolution.iterateBoundaryResolution hinv T' (fun S' _ i => A i S') (S.baseChange2 L f) j) _ le_rfl
    exact append_boundary_resolution_pullback hderiv hCoverCenter hinv P hmono A B hspec T T' hBase73 hPDimT S
      hV hO hDimMono2 L f hV' hOrderBound11 hDimLe6 hbc _ _ hFiniteType hLocallyFiniteType D [] [] rfl 0 j
      (CoordinateResolutionPullback.auxiliary_problem_standard_nil_zero hCoverCenter S hV _ hFiniteType)
      (CoordinateResolutionPullback.auxiliary_problem_standard_nil_zero hCoverCenter (S.baseChange2 L f) hV' _ hLocallyFiniteType)
      (lt_terminal_boundary_length_drop_zero S _ j (by omega))
      (lt_terminal_boundary_length_drop_zero (S.baseChange2 L f) _ j
        (by rw [ResolutionProblem.base_change_boundary_length]; omega))
      (CoordinateResolutionPullback.order_locus_disjoint_take_zero S _) (CoordinateResolutionPullback.order_locus_disjoint_take_zero (S.baseChange2 L f) _)

private theorem append_coordinate_transform_pullback
    (hderiv : derivIdealCommutesWithBaseChange.{u}) (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T T' : ResolutionProblem.{u}) (hBase73 : P T.dim) (hPDimT : P T'.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimMono2 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))]
    (hV' : (S.baseChange2 L f).Valid3)
    (hOrderBound11 : ∀ x : ↥(S.baseChange2 L f).scheme,
      orderAt (S.baseChange2 L f).ideal x ≤ ((S.baseChange2 L f).mult : ℕ∞))
    (hDimLe6 : (S.baseChange2 L f).dim ≤ T'.dim)
    (hbc : BoundedOrderBaseChangeStability.{u} P)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (hHCompat : IsSimpleNormalCrossings S.structureMap2 [H])
    (hBaseChange20 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.baseChange2 L f).structureMap2],
      IsAdaptedHypersurface (S.baseChange2 L f).base (S.baseChange2 L f).structureMap2
        (S.baseChange2 L f).ideal (S.baseChange2 L f).mult
        (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))))
    (hPullbackHyp : IsSimpleNormalCrossings (S.baseChange2 L f).structureMap2
      [H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))])
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (t : MarkedBlowupSequenceData (S.baseChange2 L f).structureMap2 (S.baseChange2 L f).ideal
      (S.baseChange2 L f).mult (S.baseChange2 L f).boundary)
    (D : SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hsep : ∀ ideal5 ∈ (s.boundary s.length).take S.boundary.length,
      orderLocus (s.ideal s.length) S.mult ∩ (ideal5.support : Set ↥(s.obj s.length)) = ∅)
    (hDisjointLocus : ∀ ideal5 ∈ (t.boundary t.length).take S.boundary.length,
      orderLocus (t.ideal t.length) (S.baseChange2 L f).mult ∩
        (ideal5.support : Set ↥(t.obj t.length)) = ∅) :
    IsSequencePullback (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      (CoordinateCoverResolution.appendRecursiveResolution hinv T' (fun S' _ i => A i S') (S.baseChange2 L f) t
        [CoordinateCoverResolution.finalTransform t
          (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f)))]
        S.boundary.length 0).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') S s
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length 0).toPrincipalization2.toBlowupSequence2 := by
  have := hV.locallyOfFiniteType
  have := hV'.locallyOfFiniteType
  have hlen : (S.baseChange2 L f).boundary.length = S.boundary.length :=
    ResolutionProblem.base_change_boundary_length S L f
  have hFiniteType := BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter S hV s _ le_rfl
  have hLocallyFiniteType := BoundarySeparation.locally_of_finite_type_proj_comp hCoverCenter (S.baseChange2 L f) hV' t _
    le_rfl
  have hStagesNoeth := CoordinateResolutionPullback.marked_stages_locally_noetherian hCoverCenter S hV s
  have hStep67 := CoordinateResolutionPullback.marked_stages_locally_noetherian hCoverCenter (S.baseChange2 L f) hV' t
  have htop : CoordinateCoverRecursion.finalStageMap S L f s t D
      = markedStagePullbackMap s t D t.length le_rfl
        ≫ eqToHom (congrArg s.obj (marked_length_eq_of_pullback s t D)) :=
    D.finalMap_def
  have hE : (CoordinateCoverResolution.finalTransform s H).comap (CoordinateCoverRecursion.finalStageMap S L f s t D)
      = CoordinateCoverResolution.finalTransform t
        (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))) :=
    (final_transform_flat_pullback
      ‹AlgebraicGeometry.Flat (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))›
      s t D hStagesNoeth hStep67 H (CoordinateCoverRecursion.finalStageMap S L f s t D) htop).symm
  have hAuxStepEq : CoordinateCoverRecursion.pullbackBoundaryList S L f s t D [CoordinateCoverResolution.finalTransform s H]
      = [CoordinateCoverResolution.finalTransform t
          (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f)))] := by
    show [(CoordinateCoverResolution.finalTransform s H).comap (CoordinateCoverRecursion.finalStageMap S L f s t D)] = _
    rw [hE]
  have hSncS : IsSimpleNormalCrossings (s.proj s.length ≫ S.structureMap2)
      ([CoordinateCoverResolution.finalTransform s H] ++ (s.boundary s.length).drop S.boundary.length) := by
    rw [CoordinateCoverResolution.finalTransform_eq_transformAt]
    exact snc_transform_with_new_boundary hCoverCenter S hV hO H hH s
      (BoundarySeparation.snc_singleton_transform_at_zero S s H hHCompat) s.length le_rfl
  have hSncBase : IsSimpleNormalCrossings (t.proj t.length ≫ (S.baseChange2 L f).structureMap2)
      (CoordinateCoverRecursion.pullbackBoundaryList S L f s t D [CoordinateCoverResolution.finalTransform s H] ++
        (t.boundary t.length).drop S.boundary.length) := by
    rw [hAuxStepEq, CoordinateCoverResolution.finalTransform_eq_transformAt, ← hlen]
    exact snc_transform_with_new_boundary hCoverCenter (S.baseChange2 L f) hV' hOrderBound11
      (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))) hBaseChange20 t
      (BoundarySeparation.snc_singleton_transform_at_zero (S.baseChange2 L f) t
        (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))) hPullbackHyp) t.length le_rfl
  have hDecS := BoundarySeparation.auxiliary_problem_standard hCoverCenter S hV s hFiniteType
    [CoordinateCoverResolution.finalTransform s H] S.boundary.length hSncS
  have hDecBase := BoundarySeparation.auxiliary_problem_standard hCoverCenter (S.baseChange2 L f) hV' t hLocallyFiniteType
    (CoordinateCoverRecursion.pullbackBoundaryList S L f s t D [CoordinateCoverResolution.finalTransform s H]) S.boundary.length hSncBase
  obtain ⟨D2⟩ := append_boundary_resolution_pullback hderiv hCoverCenter hinv P hmono A B hspec T T' hBase73
    hPDimT S hV hO hDimMono2 L f hV' hOrderBound11 hDimLe6 hbc s t hFiniteType hLocallyFiniteType D [CoordinateCoverResolution.finalTransform s H]
    [CoordinateCoverResolution.finalTransform t
      (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f)))]
    hAuxStepEq.symm S.boundary.length 0 hDecS hDecBase (by simp) (by simp [CoordinateCoverRecursion.pullbackBoundaryList]) hsep hDisjointLocus
  exact D2.is_sequence_pullback

theorem resolve_with_coordinate_ideal_pullback
    (hderiv : derivIdealCommutesWithBaseChange.{u}) (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → ResolutionAlgorithm.{u}) (B : ResolutionAlgorithm.{u})
    (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T T' : ResolutionProblem.{u}) (hBase73 : P T.dim) (hPDimT : P T'.dim)
    (S : ResolutionProblem.{u}) (hV : S.Valid3)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hDimMono2 : S.dim ≤ T.dim)
    (L : Type u) [Field L] [CharZero L] (f : S.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))]
    (hV' : (S.baseChange2 L f).Valid3)
    (hOrderBound11 : ∀ x : ↥(S.baseChange2 L f).scheme,
      orderAt (S.baseChange2 L f).ideal x ≤ ((S.baseChange2 L f).mult : ℕ∞))
    (hDimLe17 : (S.baseChange2 L f).dim ≤ T'.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.structureMap2],
      IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (hHCompat : IsSimpleNormalCrossings S.structureMap2 [H])
    (hBaseChange20 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (S.baseChange2 L f).structureMap2],
      IsAdaptedHypersurface (S.baseChange2 L f).base (S.baseChange2 L f).structureMap2
        (S.baseChange2 L f).ideal (S.baseChange2 L f).mult
        (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))))
    (hPullbackHyp : IsSimpleNormalCrossings (S.baseChange2 L f).structureMap2
      [H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))])
    (hbc : BoundedOrderBaseChangeStability.{u} P) :
    IsSequencePullback (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T' (fun S' _ i => A i S') (S.baseChange2 L f)
        (H.comap (pullback.fst S.structureMap2
          (fieldSpecMap S.base L f)))).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (fun S' _ i => A i S') S H).toPrincipalization2.toBlowupSequence2 := by
  have hlen : (S.baseChange2 L f).boundary.length = S.boundary.length :=
    ResolutionProblem.base_change_boundary_length S L f
  obtain ⟨D⟩ := iterate_boundary_resolution_pullback hderiv hCoverCenter hinv P hmono A B hspec T T'
    hBase73 hPDimT S hV hO hDimMono2 L f hV' hOrderBound11 hDimLe17 hbc S.boundary.length le_rfl
  have hMainT3 := CoordinateResolutionPullback.separationInvariant_iterate hCoverCenter hinv P hmono A B hspec T hBase73
    S hV hO hDimMono2 H hHCompat S.boundary.length le_rfl
  have hMainT2 := CoordinateResolutionPullback.separationInvariant_iterate hCoverCenter hinv P hmono A B hspec T'
    hPDimT (S.baseChange2 L f) hV' hOrderBound11 hDimLe17
    (H.comap (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))) hPullbackHyp
    (S.baseChange2 L f).boundary.length le_rfl
  rw [hlen] at hMainT2
  rw [CoordinateCoverResolutionEquations.resolve_with_coordinate_ideal_eq, CoordinateCoverResolutionEquations.resolve_with_coordinate_ideal_eq, hlen]
  exact append_coordinate_transform_pullback hderiv hCoverCenter hinv P hmono A B hspec T T' hBase73 hPDimT S hV
    hO hDimMono2 L f hV' hOrderBound11 hDimLe17 hbc H hH hHCompat hBaseChange20 hPullbackHyp
    (CoordinateCoverResolution.iterateBoundaryResolution hinv T (fun S' _ i => A i S') S S.boundary.length)
    (CoordinateCoverResolution.iterateBoundaryResolution hinv T' (fun S' _ i => A i S') (S.baseChange2 L f)
      S.boundary.length)
    D (CoordinateResolutionPullback.order_locus_disjoint_boundary_prefix S _ S.boundary.length hMainT3.1)
    (CoordinateResolutionPullback.order_locus_disjoint_boundary_prefix (S.baseChange2 L f) _ S.boundary.length hMainT2.1)

end CoordinateResolutionBaseChange

end SchemeGeometry

end
