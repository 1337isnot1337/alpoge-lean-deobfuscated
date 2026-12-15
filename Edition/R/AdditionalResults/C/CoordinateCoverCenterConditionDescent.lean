/- Reading edition
Tracks boundary supports and surjectivity through flat pullbacks to descend the auxiliary
center condition and establish it at every coordinate cover algorithm stage.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionCasesAndMonotonicity
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionDescent
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

private theorem auxiliary_center_congr_mult {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ μ' : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : μ = μ')
    (c : AuxiliaryCenterCondition W p N μ Mem Z) : AuxiliaryCenterCondition W p N μ' Mem Z := by
  subst h
  exact c

private theorem auxiliary_center_congr_structureMap {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : p = p')
    (c : AuxiliaryCenterCondition W p N μ Mem Z) : AuxiliaryCenterCondition W p' N μ Mem Z := by
  subst h
  exact c

private theorem boundarySupport_eq_iUnion {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSequence p I m E) (t : ℕ) :
    MarkedBlowupSequence.boundarySupport s t
      = ⋃ D ∈ s.boundary t, (↑D.support : Set ↥(s.obj2 t)) := by
  ext x
  rw [MarkedBlowupSequence.mem_boundary_support_iff]
  constructor
  · rintro ⟨D, hD, hx⟩
    exact Set.mem_iUnion₂.2 ⟨D, hD, hx⟩
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hx⟩

private theorem boundary_eq_stage_comap {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (hf : AlgebraicGeometry.Flat g)
    (s : MarkedBlowupSequenceData q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : SequencePullbackData g s.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (hNoetherian5 : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (hStep67 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (i : ℕ) (hi : i ≤ s.length) :
    s.boundary i = List.map (fun A => A.comap (s.stageComparison2 D i hi)) (d.boundaryList2 E i) := by
  have := hf
  exact MarkedBlowupSequenceData.boundary_eq_map_comap_of_flat s D hNoetherian5 hStep67 i hi

private theorem stageComparison_surjective {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (hf : AlgebraicGeometry.Flat g) (hs : AlgebraicGeometry.Surjective g)
    (s : MarkedBlowupSequenceData q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : SequencePullbackData g s.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Surjective (s.stageComparison2 D i hi) := by
  have := hf
  have := hs
  exact MarkedBlowupSequenceData.surjective_stage_comparison s D i hi

theorem iUnion_support_map_comap {X Y : Scheme.{u}} (f : X ⟶ Y)
    (l : List Y.IdealSheafData) :
    (⋃ J ∈ l.map (fun D => D.comap f), (↑J.support : Set ↥X)) =
      (⇑f) ⁻¹' (⋃ J ∈ l, (↑J.support : Set ↥Y)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, hJMem, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hJMem
    exact Set.mem_preimage.2 (Set.mem_iUnion₂.2
      ⟨D, hD, (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff ..).mp hx⟩)
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx)
    exact Set.mem_iUnion₂.2
      ⟨D.comap f, List.mem_map.2 ⟨D, hD, rfl⟩,
        (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap_iff ..).mpr hx⟩

namespace CoordinateCoverStage

private theorem boundaryList_mono {X : Scheme.{u}} (d : BlowupSequenceData X)
    (E E' : List X.IdealSheafData) (hSubList : ∀ D ∈ E, D ∈ E') :
    ∀ (t : ℕ) (D : (d.obj t).IdealSheafData), D ∈ d.boundaryList2 E t → D ∈ d.boundaryList2 E' t := by
  intro t
  induction t with
  | zero =>
      intro D hD
      rw [BlowupSequenceData.boundaryList_zero] at hD ⊢
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hD
      exact List.mem_map.2 ⟨A, hSubList A hA, rfl⟩
  | succ t ih =>
      intro D hD
      rw [BlowupSequenceData.boundaryList_succ] at hD ⊢
      rcases List.mem_append.1 hD with hmem | hmem
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hmem
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨A, ih A hA, rfl⟩))
      · exact List.mem_append.2 (Or.inr hmem)

theorem reduced_boundaryList_mem_original (T : ResolutionProblem.{u}) (d : BlowupSequenceData T.scheme) (t : ℕ)
    (D : (d.obj t).IdealSheafData)
    (hD : D ∈ d.boundaryList2 (CoordinateCoverResolution.removeUnitBoundary T).boundary t) :
    D ∈ d.boundaryList2 T.boundary t := by
  refine boundaryList_mono d _ _ ?_ t D hD
  intro A hA
  rw [CoordinateCoverResolution.removeUnitBoundary_boundary] at hA
  exact (List.mem_filter.1 hA).1

section

variable (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u})
  (B : ResolutionAlgorithm.{u})

theorem auxiliary_center_descent_mult_one (hCoverCenter : CoverCenterHypotheses hinv P A) (hd : CoverDescentHypotheses hinv P A B)
    (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T) (hMultOne4 : T.mult = 1)
    (d : BlowupSequenceData T.scheme)
    (hMarked4 : d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary)
    (hpb : IsSequencePullback (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toBlowupSequence d.toBlowupSequence)
    (t : ℕ) (ht : t < d.length) :
    AuxiliaryCenterCondition ((d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2.obj2 t)
      (MarkedBlowupSequence.stageStructureMap
        (d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2 t)
      ((d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2.ideal t)
      T.mult
      (MarkedBlowupSequence.boundarySupport
        (d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2 t)
      ((d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2.center t) := by
  classical
  have hdFst := hd.projectionFlat T h
  have hIdealSpec3 := hd.coefficient_cover_projection_surjective T h
  have hIdealIdent : CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid = T.ideal :=
    hd.multOne T h.valid hMultOne4
  have hmul : CoordinateCoverResolutionEquations.problemCoefficientWeight T = T.mult := by
    show coefficientWeight2 T.mult = T.mult
    rw [hMultOne4]
    exact coefficient_weight_one
  have hSeqProp : SequencePullbackData (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.toBlowupSequence2
      d.toBlowupSequence := hpb.pullbackDataOfLevels
  have hlen : (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).length = d.length :=
    MarkedBlowupSequenceData.length_eq_of_pullback_data _ hSeqProp
  have htu : t ≤ (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).length := by omega
  have htLt : t < (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).length := by omega
  have hN := hd.pullbackCondition T h d hpb
  have hFactorAll : ∀ i < d.length, ∃ B',
      exceptionalIdeal (d.map i) (d.center i) ^ (CoordinateCoverResolutionEquations.problemCoefficientWeight T) * B' =
        (d.controlledIdeal (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid) (CoordinateCoverResolutionEquations.problemCoefficientWeight T) i).comap
          (d.map i) := by
    rw [hIdealIdent, hmul]
    exact hMarked4.1
  have hStepA := MarkedBlowupSequenceData.ideal_eq_comap_of_divisibility
    (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)) hSeqProp hFactorAll t htu
  have hStepB := MarkedBlowupSequenceData.center_eq_comap_stage_comparison
    (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)) hSeqProp t htLt
  have hBound := boundary_eq_stage_comap hdFst
    (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)) hSeqProp hN.1 hN.2 t htu
  have hSeqCompare := isPullback_projection (CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid)
    (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.toBlowupSequence2 d.toBlowupSequence
    (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.toBlowupSequence2.length
    (fun i hi => hSeqProp.comp i hi) hSeqProp.comp_zero (fun i hi => hSeqProp.pullback i hi) t
    (MarkedBlowupSequenceData.le_principalization_length _ htu)
  have hw : (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.structureMap2 t ≫
      CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid =
      hSeqProp.comp t (MarkedBlowupSequenceData.le_principalization_length _ htu) ≫ d.proj t := by
    rw [← BlowupSequenceData.toBlowupSequence_proj]
    exact hSeqCompare.w.symm
  have hw' : (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.structureMap2 t ≫
      CoordinateCoverResolutionEquations.coefficientCoverProjection T h.valid =
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).stageComparison2 hSeqProp t htu) ≫
        d.proj t := hw
  have hcs := CoordinateCoverResolutionEquations.coefficient_cover_problem_structure_map T h.valid
  have e1 : (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.structureMap2 t ≫
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2 =
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).stageComparison2 hSeqProp t htu) ≫
        (d.proj t ≫ T.structureMap2) :=
    (congrArg (fun φ =>
        (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.structureMap2 t ≫ φ)
        hcs).trans
      (((Category.assoc _ _ _).symm).trans
        ((congrArg (fun φ => φ ≫ T.structureMap2) hw').trans (Category.assoc _ _ _)))
  have hci : d.controlledIdeal (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid)
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult t = d.controlledIdeal T.ideal T.mult t := by
    rw [hIdealIdent, CoordinateCoverResolutionEquations.coefficient_cover_problem_mult, hmul]
  have e2 : (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.ideal t =
      (((d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2.ideal t).comap
        ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).stageComparison2 hSeqProp t htu)) := by
    simp only [MarkedBlowupSequenceData.toPrincipalization_ideal, BlowupSequenceData.toMarked_ideal]
    exact hStepA.trans (congrArg (fun J => J.comap
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).stageComparison2 hSeqProp t htu)) hci)
  have hCenterEq : (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.center t =
      (((d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2.center t).comap
        ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).stageComparison2 hSeqProp t htu)) := by
    simp only [MarkedBlowupSequenceData.toPrincipalization_center, BlowupSequenceData.toMarked_center]
    exact hStepB
  have hStepEq : MarkedBlowupSequence.boundarySupport
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2 t =
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).stageComparison2 hSeqProp t htu) ⁻¹'
        MarkedBlowupSequence.boundarySupport
          (d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2 t := by
    simp only [boundarySupport_eq_iUnion, MarkedBlowupSequenceData.toPrincipalization_boundary,
      BlowupSequenceData.toMarked_boundary]
    rw [hBound]
    exact iUnion_support_map_comap _ _
  have hp : MarkedBlowupSequence.stageStructureMap
      (d.toMarked T.structureMap2 T.ideal T.mult T.boundary hMarked4).toPrincipalization2 t
      = d.proj t ≫ T.structureMap2 := by
    simp only [MarkedBlowupSequence.stageStructureMap_eq, MarkedBlowupSequenceData.toPrincipalization_proj,
      BlowupSequenceData.toMarked_proj]
    rfl
  refine auxiliary_center_congr_structureMap hp.symm ?_
  refine hd.schemeCompat T.base
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).obj t) _ _
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).stageComparison2 hSeqProp t htu) ?_ ?_
      _ _ _ _ ?_
  · exact hd.stageDataCompat T h d hSeqProp t htu
  · exact stageComparison_surjective hdFst hIdealSpec3
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)) hSeqProp t htu
  · have hc : AuxiliaryCenterCondition
        ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.obj2 t)
        ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.structureMap2 t ≫
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
        ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.ideal t) 1
        (MarkedBlowupSequence.boundarySupport
          (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2 t)
        ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (indexedRecursiveResolutions A T)).toPrincipalization2.center t) :=
      hCoverCenter.cert T h hMultOne4 t htLt
    rw [e1, e2, hCenterEq, hStepEq] at hc
    exact auxiliary_center_congr_mult hMultOne4.symm hc

theorem coordinate_cover_auxiliary_center (hCoverCenter : CoverCenterHypotheses hinv P A) (hd : CoverDescentHypotheses hinv P A B)
    (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hdim : P T.dim)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (t : ℕ) (ht : t < (coordinateCoverAlgorithm hinv A T).length) :
    AuxiliaryCenterCondition ((coordinateCoverAlgorithm hinv A T).obj2 t)
      (MarkedBlowupSequence.stageStructureMap (coordinateCoverAlgorithm hinv A T) t)
      ((coordinateCoverAlgorithm hinv A T).ideal t)
      T.mult
      (MarkedBlowupSequence.boundarySupport (coordinateCoverAlgorithm hinv A T) t)
      ((coordinateCoverAlgorithm hinv A T).center t) := by
  classical
  rcases Nat.lt_or_ge T.mult 2 with hMultCase | hMultCase
  · have hMultOne4 : T.mult = 1 := le_antisymm (by omega) hWitness.one_le_mult
    by_cases hemp : orderLocus T.ideal T.mult = ∅
    · have h0 := cover_length_zero_of_empty_order_locus hinv P A T hWitness hdim hSplit23 hemp
      omega
    · have hyp : StageHypotheses2 P T := ⟨hdim, hSplit23, Set.nonempty_iff_ne_empty.2 hemp, hWitness⟩
      obtain ⟨d, hm', hdProp, heq⟩ := exists_descended_cover_sequence hinv P A B hCoverCenter hd T hyp
      have hMultOne2 : (CoordinateCoverResolution.removeUnitBoundary T).mult = 1 := by
        rw [CoordinateCoverResolution.removeUnitBoundary_mult]; exact hMultOne4
      have hTransformedHyp : StageHypotheses2 P (CoordinateCoverResolution.removeUnitBoundary T) := hyp.removeUnitBoundary hd
      have hdAux := hd.underlying_marked_admissible (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp d hdProp
      have hIdealIdent : CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp.valid =
          (CoordinateCoverResolution.removeUnitBoundary T).ideal :=
        hd.multOne (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp.valid hMultOne2
      have hmul : CoordinateCoverResolutionEquations.problemCoefficientWeight (CoordinateCoverResolution.removeUnitBoundary T)
          = (CoordinateCoverResolution.removeUnitBoundary T).mult := by
        show coefficientWeight2 (CoordinateCoverResolution.removeUnitBoundary T).mult = (CoordinateCoverResolution.removeUnitBoundary T).mult
        rw [hMultOne2]
        exact coefficient_weight_one
      rw [hIdealIdent, hmul] at hdAux
      have htLtD : t < d.length := by
        rw [heq] at ht
        rw [MarkedBlowupSequenceData.toPrincipalization_length, BlowupSequenceData.toMarked_length] at ht
        exact ht
      have hResAux := auxiliary_center_descent_mult_one hinv P A B hCoverCenter hd (CoordinateCoverResolution.removeUnitBoundary T) hTransformedHyp hMultOne2 d
        hdAux hdProp t htLtD
      have hsub : MarkedBlowupSequence.boundarySupport
          (d.toMarked (CoordinateCoverResolution.removeUnitBoundary T).structureMap2 (CoordinateCoverResolution.removeUnitBoundary T).ideal
            (CoordinateCoverResolution.removeUnitBoundary T).mult (CoordinateCoverResolution.removeUnitBoundary T).boundary hdAux).toPrincipalization2 t ⊆
          MarkedBlowupSequence.boundarySupport
            (d.toMarked T.structureMap2 T.ideal T.mult T.boundary hm').toPrincipalization2 t := by
        simp only [boundarySupport_eq_iUnion, MarkedBlowupSequenceData.toPrincipalization_boundary,
          BlowupSequenceData.toMarked_boundary]
        intro x hx
        obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨D, reduced_boundaryList_mem_original T d t D hD, hxD⟩
      have hfin := aux_center_condition_mono hsub hResAux
      rw [heq]
      exact auxiliary_center_congr_mult (CoordinateCoverResolution.removeUnitBoundary_mult T) hfin
  · exact AuxiliaryCenterCondition.of_two_le_mult _ _ _ _ _ _ hMultCase

end

end CoordinateCoverStage

end SchemeGeometry
