/- Reading edition
Combines boundary prefix compatibility and index shifts to compare auxiliary and
recursively extended resolution sequences after smooth pullback removes boundary
components.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.U.UniquenessOfReindexedSequencePullbacks
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryResidualResolutionFlatBaseChange
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.R.ReindexedPullbackDataRoundTrip
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveCoordinateCoverPullback
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.R.ReindexedStrictTransformPullbacks
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.B.BoundaryReindexingUnderBaseChange
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.R.ResolutionDimensionAndBoundaryEquivalence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u v

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace CoordinateResolutionSmoothPullback

private theorem take_append_get_cons_drop {α : Type v} (L : List α) (i : ℕ)
    (h : i < L.length) : L.take i ++ L[i] :: L.drop (i + 1) = L := by
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

private theorem boundary_equiv_congr_right {X : Scheme.{u}} (L₁ L₂ L₂' : List X.IdealSheafData)
    (h : L₂ = L₂') (hbe : ResolutionProblem.BoundaryEquiv L₁ L₂') :
    ResolutionProblem.BoundaryEquiv L₁ L₂ := by
  subst h
  exact hbe

private theorem boundary_equiv_congr2 {X : Scheme.{u}} (L₁ L₁' L₂ L₂' : List X.IdealSheafData)
    (h₁ : L₁ = L₁') (h₂ : L₂ = L₂') (hbe : ResolutionProblem.BoundaryEquiv L₁' L₂') :
    ResolutionProblem.BoundaryEquiv L₁ L₂ := by
  subst h₁
  subst h₂
  exact hbe

private theorem sequence_compat_of_source_eq {X₀ Y₀ : Scheme.{u}} (φ : Y₀ ⟶ X₀) (hX0prop : BlowupSequence2 X₀)
    {t₁ t₂ : BlowupSequence2 Y₀} (h : t₁ = t₂) (hp : isPullbackAfterOmittingEmptyCenters φ t₁ hX0prop) :
    isPullbackAfterOmittingEmptyCenters φ t₂ hX0prop := by
  subst h
  exact hp

private theorem pullback_omitting_empty_centers_congr (F : ResolutionAlgorithm.{u}) {X₀ : Scheme.{u}}
    (hX0prop : BlowupSequence2 X₀) {T₁ T₂ : ResolutionProblem.{u}} (h : T₁ = T₂)
    (φ₁ : T₁.scheme ⟶ X₀) (φ₂ : T₂.scheme ⟶ X₀) (hφ : HEq φ₁ φ₂)
    (hp : isPullbackAfterOmittingEmptyCenters φ₁ (F T₁).toBlowupSequence2 hX0prop) :
    isPullbackAfterOmittingEmptyCenters φ₂ (F T₂).toBlowupSequence2 hX0prop := by
  subst h
  have hee : φ₁ = φ₂ := eq_of_heq hφ
  subst hee
  exact hp

private theorem standard_of_problem_eq {T₁ T₂ : ResolutionProblem.{u}} (h : T₁ = T₂) (hWitness : T₂.Valid3) :
    T₁.Valid3 := by
  subst h
  exact hWitness

private theorem dim_predicate_of_problem_eq {T₁ T₂ : ResolutionProblem.{u}} (h : T₁ = T₂) (P : ℕ → Prop)
    (hp : P T₂.dim) : P T₁.dim := by
  subst h
  exact hp

private theorem order_bound_of_problem_eq {T₁ T₂ : ResolutionProblem.{u}} (h : T₁ = T₂)
    (ho : T₂.OrderBoundedByMult) : T₁.OrderBoundedByMult := by
  subst h
  exact ho

private theorem locally_finite_type_of_problem_eq {T₁ T₂ : ResolutionProblem.{u}} (h : T₁ = T₂)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.structureMap2) :
    AlgebraicGeometry.LocallyOfFiniteType T₁.structureMap2 := by
  subst h
  exact h₂

private theorem differential_power_of_problem_eq {T₁ T₂ : ResolutionProblem.{u}} (h : T₁ = T₂)
    (h₁ : AlgebraicGeometry.LocallyOfFiniteType T₁.structureMap2)
    (h₂ : AlgebraicGeometry.LocallyOfFiniteType T₂.structureMap2)
    (hd : T₂.DifferentialPowerCondition h₂) : T₁.DifferentialPowerCondition h₁ := by
  subst h
  exact hd

private theorem sequence_compat_of_index_shift
    (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u}) (j c : ℕ)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (W : ResolutionProblem.{u}) (hPDim : P W.dim) (hOrderBound13 : W.OrderBoundedByMult)
    (hLftPullback : AlgebraicGeometry.LocallyOfFiniteType W.structureMap2) (hDomainAux : W.DifferentialPowerCondition hLftPullback)
    (E₁ E₂ E₁' E₂' : List W.scheme.IdealSheafData) (ideal5 : W.scheme.IdealSheafData)
    (hShiftLeft : ResolutionProblem.BoundaryEquiv E₁ E₁')
    (hShiftRight : ResolutionProblem.BoundaryEquiv E₂ E₂')
    (hlen : E₁.length = j) (hlen' : E₁'.length = c)
    (hV1 : (W.withBoundary (E₁ ++ ideal5 :: E₂)).Valid3)
    (hV2 : (W.withBoundary (E₁' ++ ideal5 :: E₂')).Valid3)
    {X₀ : Scheme.{u}} (φ : (W.withBoundary (E₁ ++ ideal5 :: E₂)).scheme ⟶ X₀)
    (hX0prop : BlowupSequence2 X₀)
    (hOmitPullback : isPullbackAfterOmittingEmptyCenters φ (A j (W.withBoundary (E₁ ++ ideal5 :: E₂))).toBlowupSequence2 hX0prop) :
    isPullbackAfterOmittingEmptyCenters φ (A c (W.withBoundary (E₁' ++ ideal5 :: E₂'))).toBlowupSequence2 hX0prop := by
  have hIndexEq22 := hshift.shift W hPDim hOrderBound13 hLftPullback hDomainAux E₁ E₂ E₁' E₂' ideal5 hShiftLeft hShiftRight hV1 hV2
  rw [hlen, hlen'] at hIndexEq22
  exact isPullbackAfterOmittingEmptyCenters.of_sequence_iso hOmitPullback hIndexEq22

private theorem pullback_compat_of_prefix_and_shift
    (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u}) (limitAlg2 : ResolutionAlgorithm.{u}) (j c : ℕ)
    (hspec : BoundaryPrefixCompatibility P j (A j) limitAlg2) (hshift : BoundaryIndexShiftCompatibility P A)
    (V : ResolutionProblem.{u}) (hValuation9 : V.Valid3) (hP : P V.dim) (hO : V.OrderBoundedByMult)
    (hLft : AlgebraicGeometry.LocallyOfFiniteType V.structureMap2) (hDiffPow3 : V.DifferentialPowerCondition hLft)
    (Y : Scheme.{u}) (structY : Y ⟶ Spec (CommRingCat.of V.base)) (hStepEq13 : Y ⟶ V.scheme)
    (hSmooth31 : AlgebraicGeometry.Smooth hStepEq13) (hStructComp : hStepEq13 ≫ V.structureMap2 = structY)
    (LT : List Y.IdealSheafData)
    (hStandardData : ((V.pullbackAlong Y structY hStepEq13).withBoundary LT).Valid3)
    (hP' : P ((V.pullbackAlong Y structY hStepEq13).withBoundary LT).dim)
    (hOrderBound11 : ((V.pullbackAlong Y structY hStepEq13).withBoundary LT).OrderBoundedByMult)
    (hLftPull : AlgebraicGeometry.LocallyOfFiniteType
      ((V.pullbackAlong Y structY hStepEq13).withBoundary LT).structureMap2)
    (hDerivInv2 : ((V.pullbackAlong Y structY hStepEq13).withBoundary LT).DifferentialPowerCondition hLftPull)
    (sourceBoundary2 : List V.scheme.IdealSheafData) (hBoundaryEq6 : V.boundary = sourceBoundary2)
    (hjLen2 : j < sourceBoundary2.length) (hcLt : c < LT.length)
    (hComapEntry : (sourceBoundary2[j]'hjLen2).comap hStepEq13 = LT[c]'hcLt)
    (hBoundaryEquiv3 : ResolutionProblem.BoundaryEquiv (sourceBoundary2.map (fun D => D.comap hStepEq13)) LT)
    (hpre : ResolutionProblem.BoundaryEquiv ((sourceBoundary2.take j).map (fun D => D.comap hStepEq13)) (LT.take c))
    (hMulBound14 : ResolutionProblem.BoundaryEquiv ((sourceBoundary2.drop (j + 1)).map (fun D => D.comap hStepEq13))
      (LT.drop (c + 1))) :
    isPullbackAfterOmittingEmptyCenters hStepEq13 (A c ((V.pullbackAlong Y structY hStepEq13).withBoundary LT)).toBlowupSequence2
      (A j V).toBlowupSequence2 := by
  have := hSmooth31
  have hBoundaryMap : (V.pullbackAlong Y structY hStepEq13).boundary = sourceBoundary2.map (fun D => D.comap hStepEq13) :=
    (ResolutionProblem.pullback_along_boundary V Y structY hStepEq13).trans
      (congrArg (List.map (fun D => D.comap hStepEq13)) hBoundaryEq6)
  have hjLt3 : j < V.boundary.length := by
    rw [hBoundaryEq6]
    exact hjLen2
  have hLenMap : (sourceBoundary2.map (fun D => D.comap hStepEq13)).length = sourceBoundary2.length := by simp
  have hPullLen : (V.pullbackAlong Y structY hStepEq13).boundary.length = sourceBoundary2.length := by
    rw [hBoundaryMap]
    exact hLenMap
  have hjPull : j < (V.pullbackAlong Y structY hStepEq13).boundary.length := by
    rw [hPullLen]
    exact hjLen2
  have hPDim2 : P (V.pullbackAlong Y structY hStepEq13).dim := hP'
  have hOrderBound : (V.pullbackAlong Y structY hStepEq13).OrderBoundedByMult := hOrderBound11
  have hLftPullback : AlgebraicGeometry.LocallyOfFiniteType (V.pullbackAlong Y structY hStepEq13).structureMap2 := hLftPull
  have hAuxProp : (V.pullbackAlong Y structY hStepEq13).DifferentialPowerCondition hLftPullback := hDerivInv2
  have hRel10 : ResolutionProblem.BoundaryEquiv LT (V.pullbackAlong Y structY hStepEq13).boundary :=
    boundary_equiv_congr_right LT (V.pullbackAlong Y structY hStepEq13).boundary
      (sourceBoundary2.map (fun D => D.comap hStepEq13)) hBoundaryMap hBoundaryEquiv3.symm
  have hStdPull : (V.pullbackAlong Y structY hStepEq13).Valid3 :=
    ResolutionProblem.standard_under_boundary_equiv ((V.pullbackAlong Y structY hStepEq13).withBoundary LT)
      (V.pullbackAlong Y structY hStepEq13).boundary hStandardData hRel10
  have hSplice : (sourceBoundary2.take j).map (fun D => D.comap hStepEq13) ++ (LT[c]'hcLt)
        :: (sourceBoundary2.drop (j + 1)).map (fun D => D.comap hStepEq13) = sourceBoundary2.map (fun D => D.comap hStepEq13) := by
    rw [← hComapEntry]
    have h := congrArg (fun L : List V.scheme.IdealSheafData => L.map (fun D => D.comap hStepEq13))
      (take_append_get_cons_drop sourceBoundary2 j hjLen2)
    simpa only [List.map_append, List.map_cons] using h
  have hTakeDrop : LT.take c ++ (LT[c]'hcLt) :: LT.drop (c + 1) = LT :=
    take_append_get_cons_drop LT c hcLt
  have hReplaceA : (V.pullbackAlong Y structY hStepEq13).withBoundary
        ((sourceBoundary2.take j).map (fun D => D.comap hStepEq13) ++ (LT[c]'hcLt)
          :: (sourceBoundary2.drop (j + 1)).map (fun D => D.comap hStepEq13)) = V.pullbackAlong Y structY hStepEq13 :=
    (congrArg (ResolutionProblem.withBoundary (V.pullbackAlong Y structY hStepEq13))
      (hSplice.trans hBoundaryMap.symm)).trans (ResolutionProblem.with_boundary_self _)
  have hReplaceB : (V.pullbackAlong Y structY hStepEq13).withBoundary
        (LT.take c ++ (LT[c]'hcLt) :: LT.drop (c + 1))
      = (V.pullbackAlong Y structY hStepEq13).withBoundary LT :=
    congrArg (ResolutionProblem.withBoundary (V.pullbackAlong Y structY hStepEq13)) hTakeDrop
  have hSpecApply := hspec.smooth_pullback V hValuation9 hP hO hDiffPow3 hjLt3 Y structY hStepEq13 hStructComp hStdPull hPDim2 hOrderBound hAuxProp hjPull
  have hTransform : isPullbackAfterOmittingEmptyCenters hStepEq13
      (A j ((V.pullbackAlong Y structY hStepEq13).withBoundary
        ((sourceBoundary2.take j).map (fun D => D.comap hStepEq13) ++ (LT[c]'hcLt)
          :: (sourceBoundary2.drop (j + 1)).map (fun D => D.comap hStepEq13)))).toBlowupSequence2
      (A j V).toBlowupSequence2 :=
    sequence_compat_of_source_eq hStepEq13 (A j V).toBlowupSequence2
      (eq_of_heq ((A j).tower_heq_of_eq hReplaceA.symm)) hSpecApply
  have hV1 : ((V.pullbackAlong Y structY hStepEq13).withBoundary
      ((sourceBoundary2.take j).map (fun D => D.comap hStepEq13) ++ (LT[c]'hcLt)
        :: (sourceBoundary2.drop (j + 1)).map (fun D => D.comap hStepEq13))).Valid3 := by
    rw [hReplaceA]
    exact hStdPull
  have hV2 : ((V.pullbackAlong Y structY hStepEq13).withBoundary
      (LT.take c ++ (LT[c]'hcLt) :: LT.drop (c + 1))).Valid3 := by
    rw [hReplaceB]
    exact hStandardData
  have hTakeMapLen : ((sourceBoundary2.take j).map (fun D => D.comap hStepEq13)).length = j := by
    simp only [List.length_map, List.length_take]
    omega
  have hTakeLen : (LT.take c).length = c := by
    simp only [List.length_take]
    omega
  have hres := sequence_compat_of_index_shift P A j c hshift (V.pullbackAlong Y structY hStepEq13) hPDim2 hOrderBound hLftPullback hAuxProp
    ((sourceBoundary2.take j).map (fun D => D.comap hStepEq13)) ((sourceBoundary2.drop (j + 1)).map (fun D => D.comap hStepEq13))
    (LT.take c) (LT.drop (c + 1)) (LT[c]'hcLt) hpre hMulBound14 hTakeMapLen hTakeLen hV1 hV2 hStepEq13
    (A j V).toBlowupSequence2 hTransform
  exact sequence_compat_of_source_eq hStepEq13 (A j V).toBlowupSequence2
    (eq_of_heq ((A c).tower_heq_of_eq hReplaceB)) hres

variable (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u}) (limitAlg2 : ResolutionAlgorithm.{u}) (j : ℕ)
  (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
  (s' : MarkedBlowupSequenceData (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2 (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal
      (BoundaryPullbackComparison.reducedPullbackProblem S q).mult (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary)
  (Datum2 : ReindexedPullbackData q s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
  (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
  (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2))

theorem auxiliary_pullback_at_surviving_index
    (hCoverCenter : CoverCenterHypotheses.{u})
    (hspec : BoundaryPrefixCompatibility P j (A j) limitAlg2)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (hV : S.Valid3) (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hOrderBound11 : ∀ x : ↥(BoundaryPullbackComparison.reducedPullbackProblem S q).scheme,
      orderAt (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hjValid : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hjRetained : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).dim)
    (hVU : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).Valid3)
    (hRestrict5 : P (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0).dim)
    (hVU' : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0).Valid3) :
    isPullbackAfterOmittingEmptyCenters Datum2.finalMap
      (A (BoundaryPullbackComparison.survivingPrefixLength S q j)
        (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0)).toBlowupSequence2
      (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0)).toBlowupSequence2 := by
  classical
  have hFlatQ : AlgebraicGeometry.Flat q := inferInstance
  have hSmoothMap2 : AlgebraicGeometry.Smooth Datum2.finalMap := Datum2.smooth_final_map
  have hSmooth31 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2) := by
    have hVUSmooth := hVU.smooth
    rwa [CoordinateCoverRecursion.auxiliary_problem_structure_map2] at hVUSmooth
  have hComparison := BoundaryPullbackComparison.auxiliary_problem_pullback_eq S q s s' Datum2 hCoverCenter hV hV' hFiniteType hLocallyFiniteType hSmooth31 [] 0 0
  have hRecFirst := CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hV hm hO s hFiniteType [] 0 hVU
  have hRecSecond := CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hV hm hO s hFiniteType [] 0 hVU
  have hRecFirstPb := CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' hm hOrderBound11 s'
    hLocallyFiniteType [] 0 hVU'
  have hRecSecondPb := CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' hm hOrderBound11 s'
    hLocallyFiniteType [] 0 hVU'
  have hBoundaryEq : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).boundary = s.boundary s.length := by
    simp
  have hjLt : j < (s.boundary s.length).length :=
    lt_of_lt_of_le hj (BoundaryPullbackComparison.boundary_length_le_final_length S s)
  have hcLt : BoundaryPullbackComparison.survivingPrefixLength S q j < (s'.boundary s'.length).length :=
    lt_of_lt_of_le (BoundaryPullbackComparison.surviving_prefix_lt_of_ne_top S q j hj hjValid)
      (BoundaryPullbackComparison.boundary_length_le_final_length (BoundaryPullbackComparison.reducedPullbackProblem S q) s')
  have hComapEntry : ((s.boundary s.length)[j]'hjLt).comap Datum2.finalMap
      = (s'.boundary s'.length)[BoundaryPullbackComparison.survivingPrefixLength S q j]'hcLt :=
    BoundaryPullbackComparison.final_boundary_comap_of_ne_top S q s s' Datum2 hCoverCenter hV hV' j hj hjValid
  have hBoundaryEquiv3 : ResolutionProblem.BoundaryEquiv
      ((s.boundary s.length).map (fun D => D.comap Datum2.finalMap)) (s'.boundary s'.length) :=
    ((BoundaryPullbackComparison.final_ideal_and_boundary_pullback S q s s' Datum2 hCoverCenter hV hV').2).symm
  have hpre : ResolutionProblem.BoundaryEquiv
      (((s.boundary s.length).take j).map (fun D => D.comap Datum2.finalMap))
      ((s'.boundary s'.length).take (BoundaryPullbackComparison.survivingPrefixLength S q j)) :=
    BoundaryPullbackComparison.final_boundary_prefix_equiv S q s s' Datum2 hCoverCenter hV hV' j (le_of_lt hj)
  have hPrefixEq : ResolutionProblem.BoundaryEquiv
      (((s.boundary s.length).take (j + 1)).map (fun D => D.comap Datum2.finalMap))
      ((s'.boundary s'.length).take (BoundaryPullbackComparison.survivingPrefixLength S q j + 1)) := by
    have hh := BoundaryPullbackComparison.final_boundary_prefix_equiv S q s s' Datum2 hCoverCenter hV hV' (j + 1) hj
    rwa [BoundaryPullbackComparison.surviving_prefix_succ_of_ne_top S q j hj hjValid] at hh
  have hTakeComap : ((s.boundary s.length).take (j + 1)).map (fun D => D.comap Datum2.finalMap)
        ++ ((s.boundary s.length).drop (j + 1)).map (fun D => D.comap Datum2.finalMap)
      = (s.boundary s.length).map (fun D => D.comap Datum2.finalMap) := by
    rw [← List.map_append, List.take_append_drop]
  have hTakeComapS : (s'.boundary s'.length).take (BoundaryPullbackComparison.survivingPrefixLength S q j + 1)
        ++ (s'.boundary s'.length).drop (BoundaryPullbackComparison.survivingPrefixLength S q j + 1)
      = s'.boundary s'.length := List.take_append_drop _ _
  have happ := boundary_equiv_congr2 _ _ _ _ hTakeComap hTakeComapS hBoundaryEquiv3
  have hMulBound14 := BoundaryPullbackComparison.boundary_equiv_append_cancel_left happ hPrefixEq
  have hCompatA2 := standard_of_problem_eq hComparison hVU'
  have hPresB := dim_predicate_of_problem_eq hComparison P hRestrict5
  have hFiniteType2 := order_bound_of_problem_eq hComparison hRecFirstPb
  have hLftComp := locally_finite_type_of_problem_eq hComparison hVU'.locallyOfFiniteType
  have hFinal13 := differential_power_of_problem_eq hComparison hLftComp hVU'.locallyOfFiniteType hRecSecondPb
  have hinner := pullback_compat_of_prefix_and_shift P A limitAlg2 j (BoundaryPullbackComparison.survivingPrefixLength S q j) hspec hshift
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0) hVU hjRetained hRecFirst hVU.locallyOfFiniteType hRecSecond
    (s'.obj s'.length) (Datum2.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).structureMap2)
    Datum2.finalMap hSmoothMap2 rfl (s'.boundary s'.length)
    hCompatA2 hPresB hFiniteType2 hLftComp hFinal13
    (s.boundary s.length) hBoundaryEq hjLt hcLt hComapEntry hBoundaryEquiv3 hpre hMulBound14
  exact pullback_omitting_empty_centers_congr (A (BoundaryPullbackComparison.survivingPrefixLength S q j))
    (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0)).toBlowupSequence2 hComparison Datum2.finalMap Datum2.finalMap
    HEq.rfl hinner

include Datum2 in
theorem append_pullback_at_surviving_index
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hCoverCenter : CoverCenterHypotheses.{u})
    (hspec : BoundaryPrefixCompatibility P j (A j) limitAlg2)
    (hSpecializes3 : BoundaryPrefixCompatibility P (BoundaryPullbackComparison.survivingPrefixLength S q j)
      (A (BoundaryPullbackComparison.survivingPrefixLength S q j)) limitAlg2)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (hV : S.Valid3) (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hOrderBound11 : ∀ x : ↥(BoundaryPullbackComparison.reducedPullbackProblem S q).scheme,
      orderAt (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hjValid : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hjRetained : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).dim)
    (hVU : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).Valid3)
    (hRestrict5 : P (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0).dim)
    (hVU' : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0).Valid3)
    (hDimLe3 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).dim ≤ T.dim)
    (hRestrictedModel : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0).dim ≤ T.dim) :
    isPullbackAfterOmittingEmptyCenters q
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) (BoundaryPullbackComparison.reducedPullbackProblem S q) s'
        [] 0 (BoundaryPullbackComparison.survivingPrefixLength S q j)).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) S s [] 0
        j).toPrincipalization2.toBlowupSequence2 := by
  classical
  have hjLt2 : j < ((([] : List (s.obj s.length).IdealSheafData))
      ++ List.drop 0 (s.boundary s.length)).length := by
    simpa using lt_of_lt_of_le hj (BoundaryPullbackComparison.boundary_length_le_final_length S s)
  have hIdxLt4 : BoundaryPullbackComparison.survivingPrefixLength S q j <
      ((([] : List (s'.obj s'.length).IdealSheafData))
        ++ List.drop 0 (s'.boundary s'.length)).length := by
    simpa using lt_of_lt_of_le (BoundaryPullbackComparison.surviving_prefix_lt_of_ne_top S q j hj hjValid)
      (BoundaryPullbackComparison.boundary_length_le_final_length (BoundaryPullbackComparison.reducedPullbackProblem S q) s')
  obtain ⟨appendedSeq, hIndexEq22, -⟩ := CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A limitAlg2 j hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s [] 0 hFiniteType hDimLe3 hjRetained hVU hjLt2 (by simp)
  obtain ⟨appendedSeq2, hAppendEq, -⟩ := CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A limitAlg2
    (BoundaryPullbackComparison.survivingPrefixLength S q j) hSpecializes3 (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl)
    (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' hm hOrderBound11 s' [] 0 hLocallyFiniteType hRestrictedModel hRestrict5 hVU' hIdxLt4 (by simp)
  rw [hIndexEq22, hAppendEq]
  refine append_principalization_pullback q s _ s' _ hinv Datum2 ?_
  exact ReindexedPullbackData.toData2
    (isPullbackAfterOmittingEmptyCenters.nonempty_reindexed_pullback_data
      (auxiliary_pullback_at_surviving_index (P := P) (A := A) (limitAlg2 := limitAlg2) (j := j) (S := S) (q := q)
        (s := s) (s' := s') (Datum2 := Datum2) (hFiniteType := hFiniteType) (hLocallyFiniteType := hLocallyFiniteType) (hCoverCenter := hCoverCenter)
        (hspec := hspec) (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO)
        (hOrderBound11 := hOrderBound11) (hj := hj) (hjValid := hjValid) (hjRetained := hjRetained) (hVU := hVU) (hRestrict5 := hRestrict5)
        (hVU' := hVU'))).some

include Datum2 in
def survivingIndexPullbackData
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hCoverCenter : CoverCenterHypotheses.{u})
    (hspec : BoundaryPrefixCompatibility P j (A j) limitAlg2)
    (hSpecializes3 : BoundaryPrefixCompatibility P (BoundaryPullbackComparison.survivingPrefixLength S q j)
      (A (BoundaryPullbackComparison.survivingPrefixLength S q j)) limitAlg2)
    (hshift : BoundaryIndexShiftCompatibility P A)
    (hV : S.Valid3) (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hOrderBound11 : ∀ x : ↥(BoundaryPullbackComparison.reducedPullbackProblem S q).scheme,
      orderAt (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hj : j < S.boundary.length)
    (hjValid : (S.boundary[j]'hj).comap q ≠ ⊤)
    (hjRetained : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).dim)
    (hVU : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).Valid3)
    (hRestrict5 : P (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0).dim)
    (hVU' : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0).Valid3)
    (hDimLe3 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType [] 0).dim ≤ T.dim)
    (hRestrictedModel : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLocallyFiniteType [] 0).dim ≤ T.dim) :
    ReindexedPullbackData q
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) (BoundaryPullbackComparison.reducedPullbackProblem S q) s'
        [] 0 (BoundaryPullbackComparison.survivingPrefixLength S q j)).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) S s [] 0 j).toPrincipalization2.toBlowupSequence2 :=
  (isPullbackAfterOmittingEmptyCenters.nonempty_reindexed_pullback_data
    (append_pullback_at_surviving_index (P := P) (A := A) (limitAlg2 := limitAlg2) (j := j) (S := S) (q := q)
      (s := s) (s' := s') (Datum2 := Datum2) (hFiniteType := hFiniteType) (hLocallyFiniteType := hLocallyFiniteType)
      (hinv := hinv) (T := T) (hCoverCenter := hCoverCenter) (hspec := hspec) (hSpecializes3 := hSpecializes3)
      (hshift := hshift) (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hOrderBound11 := hOrderBound11)
      (hj := hj) (hjValid := hjValid) (hjRetained := hjRetained) (hVU := hVU) (hRestrict5 := hRestrict5) (hVU' := hVU')
      (hDimLe3 := hDimLe3) (hRestrictedModel := hRestrictedModel))).some

end CoordinateResolutionSmoothPullback

end SchemeGeometry

end
