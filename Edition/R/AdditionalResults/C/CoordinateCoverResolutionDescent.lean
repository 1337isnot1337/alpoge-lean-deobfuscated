/- Reading edition
Uses coefficient ideal compatibility and descent along the coordinate cover to establish
nonempty centers, an empty terminal order locus and multiplicity bounds throughout the
sequence.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

theorem order_locus_empty_of_comap_surjective {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.Surjective f] (J : B.IdealSheafData) (μ : ℕ)
    (h : orderLocus (J.comap f) μ = ∅) : orderLocus J μ = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, rfl⟩ := f.surjective x
  have hmem : y ∈ orderLocus (J.comap f) μ := by
    rw [mem_order_locus_iff]
    exact le_trans ((mem_order_locus_iff J μ (f.base y)).mp hx)
      (order_at_le_order_at_comap f J y)
  rw [h] at hmem
  simp at hmem

theorem ne_top_of_comap_ne_top2 {A B : Scheme.{u}} (f : A ⟶ B) (J : B.IdealSheafData)
    (h : J.comap f ≠ ⊤) : J ≠ ⊤ := by
  intro hContra
  apply h
  subst hContra
  simp

namespace CoordinateCoverStage

theorem StageHypotheses2.removeUnitBoundary {P : ℕ → Prop} {T : ResolutionProblem.{u}} (h : StageHypotheses2 P T)
    {hinv : IsoTransportAxioms.{u}} {A : ℕ → ResolutionAlgorithm.{u}} {B : ResolutionAlgorithm.{u}}
    (hd : CoverDescentHypotheses hinv P A B) : StageHypotheses2 P (CoordinateCoverResolution.removeUnitBoundary T) := by
  refine ⟨?_, ?_, ?_, hd.preservesStandard T h.valid⟩
  · have hdim := h.dimProp
    rwa [← CoordinateCoverResolution.removeUnitBoundary_dim T] at hdim
  · intro x
    exact h.order_bound x
  · exact h.locusNonempty

section

variable (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u})
  (B : ResolutionAlgorithm.{u})

theorem coefficient_admissibility_order_loci (hd : CoverDescentHypotheses hinv P A B) (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T)
    (d : BlowupSequenceData T.scheme) :
    (d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary ↔
      d.MarkedAdmissible T.structureMap2 (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid)
        (CoordinateCoverResolutionEquations.problemCoefficientWeight T) T.boundary) ∧
    (d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary →
      ∀ i ≤ d.length,
        orderLocus (d.controlledIdeal (CoordinateCoverResolutionEquations.problemCoefficientIdeal T h.valid)
            (CoordinateCoverResolutionEquations.problemCoefficientWeight T) i) (CoordinateCoverResolutionEquations.problemCoefficientWeight T) =
          orderLocus (d.controlledIdeal T.ideal T.mult i) T.mult) := by
  have := h.valid.charZero
  have := h.valid.smooth
  have := h.valid.locallyOfFiniteType
  have h2 := hd.transformFormula
  unfold CoefficientIdealProperties at h2
  have key := h2 T.base T.scheme T.structureMap2 T.ideal T.mult h.valid.one_le_mult
    ⟨(order_bounded_by_iff T.ideal T.mult).mpr h.order_bound, h.locusNonempty⟩ T.boundary d
  exact ⟨key.1, key.2.1⟩

theorem exists_descended_cover_sequence (hCoverCenter : CoverCenterHypotheses hinv P A)
    (hd : CoverDescentHypotheses hinv P A B) (T : ResolutionProblem.{u}) (h : StageHypotheses2 P T) :
    ∃ (d : BlowupSequenceData T.scheme)
      (hm : d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary),
      IsSequencePullback
          (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid)
          (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid hinv
            (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toBlowupSequenceData.toBlowupSequence
          d.toBlowupSequence ∧
        coordinateCoverAlgorithm hinv A T =
          (d.toMarked T.structureMap2 T.ideal T.mult T.boundary hm).toPrincipalization2 := by
  obtain ⟨d0, hd0⟩ := hCoverCenter.three_step_transfer (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd)
  obtain ⟨d, hdesc⟩ :
      ∃ e : BlowupSequenceData (CoordinateCoverResolution.removeUnitBoundary T).scheme,
        CoordinateCoverResolution.descend5 (CoordinateCoverResolution.removeUnitBoundary T)
            (CoordinateCoverResolutionEquations.coefficientCoverProblem (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid)
            (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid)
            (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid hinv
              (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))) = some e :=
    CoordinateCoverResolutionEquations.descent_some_of_exists_pullback _ _ ⟨d0, hd0⟩
  have hpb : IsSequencePullback
      (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid)
      (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid hinv
        (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toBlowupSequenceData.toBlowupSequence d.toBlowupSequence :=
    CoordinateCoverResolutionEquations.sequence_pullback_of_descent_some _ _ hdesc
  have hm0 : d.MarkedAdmissible (CoordinateCoverResolution.removeUnitBoundary T).structureMap2
      (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid)
      (CoordinateCoverResolutionEquations.problemCoefficientWeight (CoordinateCoverResolution.removeUnitBoundary T))
      (CoordinateCoverResolution.removeUnitBoundary T).boundary :=
    hd.underlying_marked_admissible (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd) d hpb
  have hm1 : d.MarkedAdmissible T.structureMap2 T.ideal T.mult (CoordinateCoverResolution.removeUnitBoundary T).boundary :=
    ((coefficient_admissibility_order_loci hinv P A B hd (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd) d).1).mpr hm0
  have hm : d.MarkedAdmissible T.structureMap2 T.ideal T.mult T.boundary :=
    hd.idealCondition T h.valid d T.ideal T.mult hm1
  refine ⟨d, hm, hpb, ?_⟩
  exact CoordinateCoverResolutionEquations.resolution_eq_of_admissible_descent hinv T (indexedRecursiveResolutions A T) h.valid
    h.order_locus_ne_empty (h.removeUnitBoundary hd).valid d hdesc hm

theorem cover_length_zero_of_empty_order_locus (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hBase74 : P T.dim)
    (hOrderBound7 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hemp : orderLocus T.ideal T.mult = ∅) :
    (coordinateCoverAlgorithm hinv A T).length = 0 := by
  have h1 : CoordinateCoverResolution.resolve2 hinv T (indexedRecursiveResolutions A T) = CoordinateCoverResolution.emptyResolution T :=
    CoordinateCoverResolution.resolution_eq_empty_of_orderLocus_empty hinv T (indexedRecursiveResolutions A T) hWitness hemp
  rw [coordinate_cover_algorithm_apply, h1, CoordinateCoverResolutionEquations.empty_resolution_length]

theorem cover_center_support_nonempty (hCoverCenter : CoverCenterHypotheses hinv P A) (hd : CoverDescentHypotheses hinv P A B)
    (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hdim : P T.dim)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i < (coordinateCoverAlgorithm hinv A T).length) :
    (↑((coordinateCoverAlgorithm hinv A T).center i).support :
      Set ↥((coordinateCoverAlgorithm hinv A T).obj2 i)).Nonempty := by
  by_cases hemp : orderLocus T.ideal T.mult = ∅
  · exfalso
    have hb : coordinateCoverAlgorithm hinv A T = CoordinateCoverResolution.emptyResolution T :=
      CoordinateCoverResolution.resolution_eq_empty_of_orderLocus_empty hinv T (indexedRecursiveResolutions A T) hWitness hemp
    rw [hb, CoordinateCoverResolutionEquations.empty_resolution_length] at hi
    exact Nat.not_lt_zero i hi
  · have h : StageHypotheses2 P T := ⟨hdim, hSplit23, Set.nonempty_iff_ne_empty.mpr hemp, hWitness⟩
    obtain ⟨d, hm, hpb, heq⟩ := exists_descended_cover_sequence hinv P A B hCoverCenter hd T h
    have hBoundLen : ∀ j : ℕ,
        j < (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid hinv
              (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toBlowupSequenceData.toBlowupSequence.length →
        (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd).valid hinv
              (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toBlowupSequenceData.toBlowupSequence.center j ≠ ⊤ := by
      intro j hj
      rw [BlowupSequenceData.toBlowupSequence_length] at hj
      exact hCoverCenter.center_ne_top (CoordinateCoverResolution.removeUnitBoundary T) (h.removeUnitBoundary hd) j hj
    have hPbApply := hpb.centers_ne_top_of_pullback hBoundLen
    rw [heq] at hi ⊢
    rw [BlowupSequenceData.toMarked_toPrincipalization_eq] at hi ⊢
    exact (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mpr (hPbApply i hi)

private theorem terminal_order_locus_empty_of_pullback {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    (hFlat3 : AlgebraicGeometry.Flat g) (hsurj : AlgebraicGeometry.Surjective g)
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : BlowupSequenceData X}
    (t : MarkedBlowupSequenceData q (I.comap g) m (List.map (fun Z => Z.comap g) E))
    (D : SequencePullbackData g t.toPrincipalization2.toBlowupSequence2 d.toBlowupSequence)
    (hIdx8 : ∀ i < d.length, ∃ wittMat,
      exceptionalIdeal (d.map i) (d.center i) ^ m * wittMat = (d.controlledIdeal I m i).comap (d.map i))
    (hres : orderLocus (t.ideal t.length) m = ∅) :
    orderLocus (d.controlledIdeal I m d.length) m = ∅ := by
  have := hFlat3
  have := hsurj
  have : AlgebraicGeometry.Surjective (t.stageComparison2 D t.length le_rfl) :=
    MarkedBlowupSequenceData.surjective_stage_comparison t D t.length le_rfl
  have hIdealEq : t.ideal t.length
      = (d.controlledIdeal I m t.length).comap (t.stageComparison2 D t.length le_rfl) :=
    MarkedBlowupSequenceData.ideal_eq_comap_of_divisibility t D hIdx8 t.length le_rfl
  have hlen : t.length = d.length := MarkedBlowupSequenceData.length_eq_of_pullback_data t D
  have h0 : orderLocus ((d.controlledIdeal I m t.length).comap (t.stageComparison2 D t.length le_rfl)) m = ∅ := by
    rw [← hIdealEq]
    exact hres
  have h1 := order_locus_empty_of_comap_surjective (t.stageComparison2 D t.length le_rfl)
    (d.controlledIdeal I m t.length) m h0
  rwa [hlen] at h1

theorem coordinate_cover_resolves (hCoverCenter : CoverCenterHypotheses hinv P A) (hd : CoverDescentHypotheses hinv P A B)
    (T : ResolutionProblem.{u}) (hWitness : T.Valid3) (hdim : P T.dim)
    (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞)) :
    (coordinateCoverAlgorithm hinv A T).isResolved := by
  rw [MarkedBlowupSequence.is_resolved_iff_final_ideal_eq_top, MarkedBlowupSequence.final_ideal_def]
  by_cases hemp : orderLocus T.ideal T.mult = ∅
  · have h1 : CoordinateCoverResolution.resolve2 hinv T (indexedRecursiveResolutions A T) = CoordinateCoverResolution.emptyResolution T :=
      CoordinateCoverResolution.resolution_eq_empty_of_orderLocus_empty hinv T (indexedRecursiveResolutions A T) hWitness hemp
    rw [coordinate_cover_algorithm_apply, h1, CoordinateCoverResolutionEquations.empty_resolution_length, MarkedBlowupSequence.boundary5,
      hinv.order_locus_comap_smooth, hemp, Set.preimage_empty]
  · have h : StageHypotheses2 P T := ⟨hdim, hSplit23, Set.nonempty_iff_ne_empty.mpr hemp, hWitness⟩
    have h' : StageHypotheses2 P (CoordinateCoverResolution.removeUnitBoundary T) := h.removeUnitBoundary hd
    obtain ⟨d, hm, hpb, heq⟩ := exists_descended_cover_sequence hinv P A B hCoverCenter hd T h
    rw [heq]
    simp only [MarkedBlowupSequenceData.toPrincipalization_ideal, MarkedBlowupSequenceData.toPrincipalization_length,
      BlowupSequenceData.toMarked_ideal, BlowupSequenceData.toMarked_length]
    have hm0 : d.MarkedAdmissible (CoordinateCoverResolution.removeUnitBoundary T).structureMap2
        (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) h'.valid)
        (CoordinateCoverResolutionEquations.problemCoefficientWeight (CoordinateCoverResolution.removeUnitBoundary T))
        (CoordinateCoverResolution.removeUnitBoundary T).boundary :=
      hd.underlying_marked_admissible (CoordinateCoverResolution.removeUnitBoundary T) h' d hpb
    have htc := (coefficient_admissibility_order_loci hinv P A B hd (CoordinateCoverResolution.removeUnitBoundary T) h' d).2
      ((coefficient_admissibility_order_loci hinv P A B hd (CoordinateCoverResolution.removeUnitBoundary T) h' d).1.mpr hm0) d.length le_rfl
    have D : SequencePullbackData (CoordinateCoverResolutionEquations.coefficientCoverProjection (CoordinateCoverResolution.removeUnitBoundary T) h'.valid)
        (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) h'.valid hinv
          (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T))).toPrincipalization2.toBlowupSequence2 d.toBlowupSequence := by
      rw [MarkedBlowupSequenceData.toPrincipalization_tower]
      exact hpb.pullbackDataOfLevels
    have key : orderLocus (d.controlledIdeal
        (CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) h'.valid)
        (CoordinateCoverResolutionEquations.problemCoefficientWeight (CoordinateCoverResolution.removeUnitBoundary T)) d.length)
        (CoordinateCoverResolutionEquations.problemCoefficientWeight (CoordinateCoverResolution.removeUnitBoundary T)) = ∅ :=
      terminal_order_locus_empty_of_pullback (hd.projectionFlat (CoordinateCoverResolution.removeUnitBoundary T) h')
        (hd.coefficient_cover_projection_surjective (CoordinateCoverResolution.removeUnitBoundary T) h')
        (I := CoordinateCoverResolutionEquations.problemCoefficientIdeal (CoordinateCoverResolution.removeUnitBoundary T) h'.valid)
        (m := CoordinateCoverResolutionEquations.problemCoefficientWeight (CoordinateCoverResolution.removeUnitBoundary T))
        (E := (CoordinateCoverResolution.removeUnitBoundary T).boundary) (d := d)
        (CoordinateCoverResolutionEquations.resolveCoefficientCover (CoordinateCoverResolution.removeUnitBoundary T) h'.valid hinv
          (indexedRecursiveResolutions A (CoordinateCoverResolution.removeUnitBoundary T)))
        D hm0.factorization2 (hCoverCenter.output_satisfies_requirement (CoordinateCoverResolution.removeUnitBoundary T) h')
    exact htc.symm.trans key

theorem coordinate_cover_order_at_le_mult (hd : CoverDescentHypotheses hinv P A B) (T : ResolutionProblem.{u}) (hWitness : T.Valid3)
    (hBase74 : P T.dim) (hSplit23 : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (i : ℕ) (hi : i ≤ (coordinateCoverAlgorithm hinv A T).length)
    (x : ↥((coordinateCoverAlgorithm hinv A T).obj2 i)) :
    orderAt ((coordinateCoverAlgorithm hinv A T).ideal i) x ≤ (T.mult : ℕ∞) :=
  hd.order_le T hWitness hSplit23 (coordinateCoverAlgorithm hinv A T) i hi x

end

end CoordinateCoverStage

end SchemeGeometry
