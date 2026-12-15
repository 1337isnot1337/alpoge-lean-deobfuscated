/- Reading edition
Collects transport lemmas for resolution problems along equalities and proves that
appended recursive resolutions are compatible with sequence pullbacks under field base
change, assuming derivative ideals commute with flat base change.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupSequenceAppendPullbacks
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveCoordinateCoverPullback
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.M.MarkedSequencePullbackCompatibility
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace SchemeGeometry

private theorem list_prod_comap {X Y : Scheme.{u}} (q : X ⟶ Y) (ideals4 : List Y.IdealSheafData) :
    (ideals4.map (fun A => A.comap q)).prod = ideals4.prod.comap q := by
  induction ideals4 with
  | nil => simp
  | cons a L ih => simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_mul, ih]

private theorem list_map_comap_comp {X Y Z : Scheme.{u}} (g : X ⟶ Y) (h : Y ⟶ Z)
    (l : List Z.IdealSheafData) :
    (l.map (fun A => A.comap h)).map (fun A => A.comap g) = l.map (fun A => A.comap (g ≫ h)) := by
  rw [List.map_map]
  refine List.map_congr_left fun A _ => ?_
  simp

private theorem isPullback_eqToHom_index {X Y Z : Scheme.{u}} (b : BlowupSequence2 X) {i j : ℕ}
    (h : i = j) {σ : Z ⟶ b.obj2 i} {v : Z ⟶ Y} {g : Y ⟶ X}
    (hp : IsPullback σ v (b.structureMap2 i) g) :
    IsPullback (σ ≫ eqToHom (congrArg (fun n => b.obj2 n) h)) v (b.structureMap2 j) g := by
  subst h
  simpa using hp

private theorem append_drop_map_comap {X Y : Scheme.{u}} (g : Y ⟶ X)
    (prefixIdeals sourceBoundary : List X.IdealSheafData) (pulledTags pulledBoundary : List Y.IdealSheafData) (keep : ℕ)
    (hE : pulledTags = prefixIdeals.map (fun A => A.comap g)) (hB : pulledBoundary = sourceBoundary.map (fun A => A.comap g)) :
    pulledTags ++ pulledBoundary.drop keep = (prefixIdeals ++ sourceBoundary.drop keep).map (fun A => A.comap g) := by
  subst hE
  subst hB
  rw [List.map_append, List.map_drop]

private theorem resolution_problem_mk_congr {k : Type u} [Field k] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of k)) {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData} (hI : I = I') (hm : m = m') (hE : E = E') :
    ResolutionProblem.mk k X q I m E = ResolutionProblem.mk k X q I' m' E' := by
  subst hI
  subst hm
  subst hE
  rfl

private theorem isSequencePullback_congr_hom {X' X : Scheme.{u}} {g g' : X' ⟶ X} (h : g = g')
    {t : BlowupSequence2 X'} {s : BlowupSequence2 X} (hd : IsSequencePullback g t s) :
    IsSequencePullback g' t s := by
  subst h
  exact hd

private theorem isStandard_of_eq {T T' : ResolutionProblem.{u}} (h : T = T') (hWitness : T'.Valid3) :
    T.Valid3 := by
  subst h
  exact hWitness

private theorem dim_prop_of_eq (P : ℕ → Prop) {T T' : ResolutionProblem.{u}} (h : T = T')
    (hp : P T'.dim) : P T.dim := by
  subst h
  exact hp

private theorem orderBounded_of_eq {T T' : ResolutionProblem.{u}} (h : T = T')
    (ho : T'.OrderBoundedByMult) : T.OrderBoundedByMult := by
  subst h
  exact ho

private theorem boundary_length_lt_of_eq {T T' : ResolutionProblem.{u}} (h : T = T') {j : ℕ}
    (hj : j < T'.boundary.length) : j < T.boundary.length := by
  subst h
  exact hj

private theorem differentialPower_of_eq {T T' : ResolutionProblem.{u}} (h : T = T')
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2)
    (hRenameEq : AlgebraicGeometry.LocallyOfFiniteType T'.structureMap2)
    (hd : T'.DifferentialPowerCondition hRenameEq) : T.DifferentialPowerCondition hft := by
  subst h
  exact hd

private theorem isSequencePullback_algorithm_congr (A : ResolutionAlgorithm.{u})
    {T T' : ResolutionProblem.{u}} (h : T = T')
    {X : Scheme.{u}} {B : BlowupSequence2 X} {φ : T.scheme ⟶ X} {φ' : T'.scheme ⟶ X} (hφ : HEq φ φ')
    (hd : IsSequencePullback φ (A T).toBlowupSequence2 B) :
    IsSequencePullback φ' (A T').toBlowupSequence2 B := by
  subst h
  cases hφ
  exact hd

private def sequencePullbackData_cast {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : BlowupSequence2 X'} {s s' : BlowupSequence2 X} (ht : t = t') (hs : s = s')
    (D : SequencePullbackData g t s) : SequencePullbackData g t' s' := by
  subst ht
  subst hs
  exact D

private theorem isSequencePullback_principalization_congr {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} {g : X' ⟶ X}
    {a b : MarkedBlowupSequenceData p I m E} {a' b' : MarkedBlowupSequenceData p' I' m' E'}
    (ha : a = b) (ha' : a' = b')
    (H : IsSequencePullback g a'.toPrincipalization2.toBlowupSequence2 a.toPrincipalization2.toBlowupSequence2) :
    IsSequencePullback g b'.toPrincipalization2.toBlowupSequence2 b.toPrincipalization2.toBlowupSequence2 := by
  subst ha
  subst ha'
  exact H

def derivIdealCommutesWithBaseChange : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    (X Y : Scheme.{u}) (structMap2 : X ⟶ Spec (CommRingCat.of k)) (hDimY : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth structMap2] [AlgebraicGeometry.LocallyOfFiniteType structMap2]
    [AlgebraicGeometry.Smooth hDimY] [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (q : Y ⟶ X),
    IsPullback q hDimY structMap2 (fieldSpecMap k L f) →
      ∀ (r : ℕ) (I : X.IdealSheafData),
        iteratedDerivIdealSheaf L hDimY r (I.comap q) = (iteratedDerivIdealSheaf k structMap2 r I).comap q

theorem coefficient_ideal_base_change (hderiv : derivIdealCommutesWithBaseChange.{u})
    (k L : Type u) [Field k] [Field L] [CharZero k] [CharZero L] (f : k →+* L)
    {X Y : Scheme.{u}} (structMap2 : X ⟶ Spec (CommRingCat.of k)) (hDimY : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth structMap2] [AlgebraicGeometry.LocallyOfFiniteType structMap2]
    [AlgebraicGeometry.Smooth hDimY] [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (q : Y ⟶ X) (hq : IsPullback q hDimY structMap2 (fieldSpecMap k L f))
    (I : X.IdealSheafData) (m : ℕ) :
    coefficientIdeal L hDimY (I.comap q) m = (coefficientIdeal k structMap2 I m).comap q := by
  rw [coefficient_ideal_def, coefficient_ideal_def, weighted_derivative_ideal_def, weighted_derivative_ideal_def, Scheme.IdealSheafData.comap_iSup]
  refine iSup_congr fun c => ?_
  rw [← list_prod_comap q, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun r _ => ?_)
  simp [Function.comp_apply, hderiv k L f X Y structMap2 hDimY q hq r I,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]

namespace MarkedBlowupSequenceData

theorem append_isSequencePullback {k k' : Type u} [Field k] [Field k']
    {X X' : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k')}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m m' : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (s : MarkedBlowupSequenceData p I m E)
    (u : MarkedBlowupSequenceData (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (s' : MarkedBlowupSequenceData p' I' m' E')
    (u' : MarkedBlowupSequenceData (s'.proj s'.length ≫ p') (s'.ideal s'.length) m'
      (s'.boundary s'.length))
    (hinv : IsoTransportAxioms.{u})
    (D : SequencePullbackData g s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (D' : SequencePullbackData D.finalMap u'.toPrincipalization2.toBlowupSequence2 u.toPrincipalization2.toBlowupSequence2) :
    IsSequencePullback g ((s'.append4 u' hinv).toPrincipalization2.toBlowupSequence2)
      ((s.append4 u hinv).toPrincipalization2.toBlowupSequence2) :=
  SchemeGeometry.append_is_sequence_pullback (g := g) s.toBlowupSequenceData u.toBlowupSequenceData s'.toBlowupSequenceData
    u'.toBlowupSequenceData D D'

end MarkedBlowupSequenceData

namespace CoordinateCoverRecursion

variable (S : ResolutionProblem.{u}) (L : Type u) [Field L] (f : S.base →+* L)
  (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
  (t : MarkedBlowupSequenceData (S.baseChange2 L f).structureMap2 (S.baseChange2 L f).ideal
      (S.baseChange2 L f).mult (S.baseChange2 L f).boundary)

theorem length_eq_of_pullbackData
    (D : SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2) :
    t.length = s.length := by
  have h : t.toPrincipalization2.length = s.toPrincipalization2.length := D.length_eq
  rw [MarkedBlowupSequenceData.toPrincipalization_length, MarkedBlowupSequenceData.toPrincipalization_length] at h
  exact h

noncomputable def finalStageMap
    (D : SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2) :
    t.obj t.length ⟶ s.obj s.length :=
  D.finalMap

theorem finalStageMap_eq
    (D : SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2) :
    finalStageMap S L f s t D = D.finalMap := rfl

@[reducible] noncomputable def pullbackBoundaryList
    (D : SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (ideals4 : List (s.obj s.length).IdealSheafData) : List (t.obj t.length).IdealSheafData :=
  ideals4.map (fun A => A.comap (finalStageMap S L f s t D))

theorem append_resolution_base_change_pullback
    (D : SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    [CharZero L]
    [AlgebraicGeometry.Flat (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))]
    (hderiv : derivIdealCommutesWithBaseChange.{u}) (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u}) (limitAlg : ResolutionAlgorithm.{u}) (j : ℕ)
    (hspec : BoundaryPrefixCompatibility P j (A j) limitAlg)
    (T T' : ResolutionProblem.{u})
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (S.baseChange2 L f).structureMap2))
    (hV : S.Valid3) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hStagesNoeth : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (hV' : (S.baseChange2 L f).Valid3)
    (hOrderBound11 : ∀ x : ↥(S.baseChange2 L f).scheme,
      orderAt (S.baseChange2 L f).ideal x ≤ ((S.baseChange2 L f).mult : ℕ∞))
    (hStep67 : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (hdim : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).dim ≤ T.dim)
    (hP : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).dim)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).Valid3)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ ideal5 ∈ (s.boundary s.length).take keep,
      orderLocus (s.ideal s.length) S.mult ∩ (ideal5.support : Set ↥(s.obj s.length)) = ∅)
    (hDimLe17 : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep).dim ≤ T'.dim)
    (hP' : P (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep).dim)
    (hTransformedSpec : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep).Valid3)
    (hj' : j < (@List.append (t.obj t.length).IdealSheafData (pullbackBoundaryList S L f s t D extra)
      ((t.boundary t.length).drop keep)).length)
    (hDisjointLocus : ∀ ideal5 ∈ (t.boundary t.length).take keep,
      orderLocus (t.ideal t.length) (S.baseChange2 L f).mult ∩
        (ideal5.support : Set ↥(t.obj t.length)) = ∅)
    (hStdBase : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).Valid3)
    (hPb : P ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).dim)
    (hValLtOne6 : ∀ x : ↥((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).scheme,
      orderAt ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).ideal x ≤
        ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).mult : ℕ∞))
    (hDiffPow2 : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).structureMap2,
      ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).DifferentialPowerCondition hft) :
    Nonempty (SequencePullbackData (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      (CoordinateCoverResolution.appendRecursiveResolution hinv T' (fun S' _ i => A i S') (S.baseChange2 L f) t
        (extra.map fun E : (s.obj s.length).IdealSheafData => E.comap D.finalMap)
        keep j).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => A i S') S s extra keep
        j).toPrincipalization2.toBlowupSequence2) := by
  classical
  have hlen : t.length = s.length := length_eq_of_pullbackData S L f s t D
  have hm' : 1 ≤ (S.baseChange2 L f).mult := hm
  have hbe : pullbackBoundaryList S L f s t D extra = extra.map (fun A => A.comap D.finalMap) := rfl
  obtain ⟨appendedSeq2, heq1, -⟩ :=
    CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A limitAlg j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) S hV hm hO s extra keep hFiniteType hdim hP hVc hj hsep
  obtain ⟨appendedSeq, heq2, -⟩ :=
    CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T' P A limitAlg j hspec (fun S' _ i => A i S')
      (fun _ _ _ => rfl) (S.baseChange2 L f) hV' hm' hOrderBound11 t (pullbackBoundaryList S L f s t D extra) keep
      hLocallyFiniteType hDimLe17 hP' hTransformedSpec hj' hDisjointLocus
  have hcz : CharZero S.base := hV.charZero
  have hSmoothS : AlgebraicGeometry.Smooth
      ((s.proj s.length ≫ S.structureMap2 : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hVc.smooth
  have hSmoothT : AlgebraicGeometry.Smooth
      ((t.proj t.length ≫ (S.baseChange2 L f).structureMap2 :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    hTransformedSpec.smooth
  have hLftS : AlgebraicGeometry.LocallyOfFiniteType
      ((s.proj s.length ≫ S.structureMap2 : s.obj s.length ⟶ Spec (CommRingCat.of S.base))) :=
    hFiniteType
  have hLftT : AlgebraicGeometry.LocallyOfFiniteType
      ((t.proj t.length ≫ (S.baseChange2 L f).structureMap2 :
        t.obj t.length ⟶ Spec (CommRingCat.of L))) :=
    hLocallyFiniteType
  have hbase : IsPullback (D.comp t.length le_rfl)
      (t.toPrincipalization2.toBlowupSequence2.structureMap2 t.length)
      (s.toPrincipalization2.toBlowupSequence2.structureMap2 t.length)
      (pullback.fst S.structureMap2 (fieldSpecMap S.base L f)) :=
    isPullback_projection
      (pullback.fst S.structureMap2 (fieldSpecMap S.base L f))
      t.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2 t.length D.comp D.comp_zero D.pullback
      t.length le_rfl
  have hPullback4 := isPullback_eqToHom_index s.toPrincipalization2.toBlowupSequence2 hlen hbase
  have hPasted := hPullback4.paste_vert
    (IsPullback.of_hasPullback S.structureMap2 (fieldSpecMap S.base L f))
  have e1 : t.toPrincipalization2.toBlowupSequence2.structureMap2 t.length = t.proj t.length :=
    MarkedBlowupSequenceData.toPrincipalization_proj t t.length
  have e2 : s.toPrincipalization2.toBlowupSequence2.structureMap2 s.length = s.proj s.length :=
    MarkedBlowupSequenceData.toPrincipalization_proj s s.length
  have hsq : IsPullback D.finalMap (t.proj t.length ≫ (S.baseChange2 L f).structureMap2)
      (s.proj s.length ≫ S.structureMap2) (fieldSpecMap S.base L f) := by
    rw [← e1, ← e2]
    exact hPasted
  have hFinalPullback : IsPullback D.finalMap (t.proj t.length ≫ (S.baseChange2 L f).structureMap2)
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2
      (fieldSpecMap (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).base L f) := hsq
  obtain ⟨ι, hfst, hsnd⟩ :
      ∃ e : t.obj t.length ≅ pullback (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).base L f),
        (e.hom ≫ pullback.fst (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2
            (fieldSpecMap (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).base L f) = D.finalMap) ∧
          (e.hom ≫ pullback.snd (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2
              (fieldSpecMap (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).base L f)
            = t.proj t.length ≫ (S.baseChange2 L f).structureMap2) :=
    ⟨hFinalPullback.isoPullback, hFinalPullback.isoPullback_hom_fst, hFinalPullback.isoPullback_hom_snd⟩
  have hIsoHom : IsIso ι.hom := inferInstance
  have hSmoothHom : AlgebraicGeometry.Smooth ι.hom := inferInstance
  have hSurjHom : AlgebraicGeometry.Surjective ι.hom := inferInstance
  have hStageData := (MarkedBlowupSequenceData.toBlowupSequenceData_admissible s).factorization2
  have hpi := MarkedBlowupSequenceData.ideal_eq_comap_of_divisibility (d := s.toBlowupSequenceData) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.structureMap2 (fieldSpecMap S.base L f)) t D hStageData
    t.length le_rfl
  have hpb := MarkedBlowupSequenceData.boundary_eq_map_comap_of_flat (d := s.toBlowupSequenceData) (I := S.ideal) (m := S.mult)
    (E := S.boundary) (g := pullback.fst S.structureMap2 (fieldSpecMap S.base L f)) t D hStagesNoeth hStep67
    t.length le_rfl
  have hComparison : MarkedBlowupSequenceData.stageComparison2 (q := (S.baseChange2 L f).structureMap2)
      (g := pullback.fst S.structureMap2 (fieldSpecMap S.base L f)) (I := S.ideal) (m := S.mult)
      (E := S.boundary) (d := s.toBlowupSequenceData) t D t.length le_rfl ≫
        eqToHom (congrArg (fun n => s.obj n) hlen) = D.finalMap := rfl
  have hIdealEq9 : t.ideal t.length = (s.ideal s.length).comap D.finalMap := by
    refine hpi.trans ?_
    rw [MarkedBlowupSequenceData.controlledIdeal_eq_ideal s t.length (le_of_eq hlen),
      MarkedBlowupSequenceData.ideal_eq_of_index_eq s hlen, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => (s.ideal s.length).comap q) hComparison
  have hBoundaryEq3 : t.boundary t.length
      = (s.boundary s.length).map (fun A => A.comap D.finalMap) := by
    refine hpb.trans ?_
    rw [MarkedBlowupSequenceData.boundary_of_marked_sequence_eq s t.length (le_of_eq hlen),
      MarkedBlowupSequenceData.boundary_eq_of_index_eq s hlen, List.map_map]
    refine List.map_congr_left fun A _ => ?_
    simp only [Function.comp_apply, ← Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun q => A.comap q) hComparison
  have hPullbackComp := coefficient_ideal_base_change hderiv S.base L f
    (s.proj s.length ≫ S.structureMap2) (t.proj t.length ≫ (S.baseChange2 L f).structureMap2)
    D.finalMap hsq (s.ideal s.length) S.mult
  have hIdealEq : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
        (pullbackBoundaryList S L f s t D extra) keep).ideal
      = ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).ideal.comap ι.hom := by
    have hA : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).ideal.comap ι.hom
        = (CoordinateCoverRecursion.terminalCoefficientIdeal S s hFiniteType).comap D.finalMap := by
      refine Eq.trans (congrArg (fun I => I.comap ι.hom)
        (ResolutionProblem.base_change_ideal (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep) L f)) ?_
      refine Eq.trans (Scheme.IdealSheafData.comap_comp _ _ _).symm ?_
      refine Eq.trans (congrArg
        (fun m => (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).ideal.comap m) hfst) ?_
      exact congrArg (fun I => I.comap D.finalMap)
        (CoordinateCoverRecursion.auxiliary_problem_ideal S s hFiniteType extra keep)
    have hB : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
          (pullbackBoundaryList S L f s t D extra) keep).ideal
        = (CoordinateCoverRecursion.terminalCoefficientIdeal S s hFiniteType).comap D.finalMap := by
      rw [CoordinateCoverRecursion.auxiliary_problem_ideal (S.baseChange2 L f) t hLocallyFiniteType (pullbackBoundaryList S L f s t D extra) keep,
        CoordinateCoverRecursion.terminal_coefficient_ideal_eq (S.baseChange2 L f) t hLocallyFiniteType, CoordinateCoverRecursion.terminal_coefficient_ideal_eq S s hFiniteType,
        hIdealEq9]
      exact hPullbackComp
    exact hB.trans hA.symm
  have hBoundaryEq : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
        (pullbackBoundaryList S L f s t D extra) keep).boundary
      = (((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).boundary).map
          (fun ideal5 => ideal5.comap ι.hom) := by
    have r1 : (((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).boundary).map
          (fun ideal5 => ideal5.comap ι.hom)
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.finalMap) := by
      refine Eq.trans (congrArg (fun l => l.map (fun ideal5 => ideal5.comap ι.hom))
        (ResolutionProblem.base_change_boundary
          (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep) L f)) ?_
      refine Eq.trans (list_map_comap_comp ι.hom
        (pullback.fst (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2
          (fieldSpecMap (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).base L f))
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).boundary) ?_
      refine Eq.trans (congrArg (fun m =>
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).boundary.map
          (fun A => A.comap m)) hfst) ?_
      exact congrArg (fun l => l.map (fun A => A.comap D.finalMap))
        (CoordinateCoverResolutionEquations.auxiliary_problem_boundary S s hFiniteType extra keep)
    have r2 : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
          (pullbackBoundaryList S L f s t D extra) keep).boundary
        = (extra ++ (s.boundary s.length).drop keep).map (fun A => A.comap D.finalMap) := by
      refine Eq.trans (CoordinateCoverResolutionEquations.auxiliary_problem_boundary (S.baseChange2 L f) t hLocallyFiniteType
        (pullbackBoundaryList S L f s t D extra) keep) ?_
      exact append_drop_map_comap D.finalMap extra (s.boundary s.length)
        (pullbackBoundaryList S L f s t D extra) (t.boundary t.length) keep hbe hBoundaryEq3
    exact r2.trans r1.symm
  have hPullbackEq : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).pullbackAlong
        (t.obj t.length)
        (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
          (pullbackBoundaryList S L f s t D extra) keep).structureMap2 ι.hom
      = CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType (pullbackBoundaryList S L f s t D extra) keep :=
    resolution_problem_mk_congr _ hIdealEq.symm rfl hBoundaryEq.symm
  have hAuxFiniteType : AlgebraicGeometry.LocallyOfFiniteType
      (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).structureMap2 := hVc.locallyOfFiniteType
  have hAuxOrderBound2 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).OrderBoundedByMult :=
    CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hV hm hO s hFiniteType extra keep hVc
  have hD1 : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).DifferentialPowerCondition hAuxFiniteType :=
    CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hV hm hO s hFiniteType extra keep hVc
  have hj1 : j < (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).boundary.length :=
    lt_of_lt_of_eq hj (congrArg List.length
      (CoordinateCoverResolutionEquations.auxiliary_problem_boundary S s hFiniteType extra keep)).symm
  have hBaseChangeProp : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff _).mpr hValLtOne6
  have hBoundaryLen : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).boundary.length
      = (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).boundary.length :=
    (congrArg List.length
      (ResolutionProblem.base_change_boundary (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep) L f)).trans
      (List.length_map _)
  have hjLt :
      j < ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f).boundary.length :=
    lt_of_lt_of_eq hj1 hBoundaryLen.symm
  have hbc := hspec.field_extension_stagewise_pullback (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep)
    hVc hP hAuxOrderBound2 hD1 hj1 L f hStdBase hPb hBaseChangeProp (hDiffPow2 hStdBase.locallyOfFiniteType) hjLt
  have hAuxOrderBound : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep).OrderBoundedByMult :=
    CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter (S.baseChange2 L f) hV' hm' hOrderBound11 t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep hTransformedSpec
  have hBaseChangeEq : (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep).DifferentialPowerCondition hTransformedSpec.locallyOfFiniteType :=
    CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter (S.baseChange2 L f) hV' hm' hOrderBound11 t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep hTransformedSpec
  have hj2 : j < (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep).boundary.length :=
    lt_of_lt_of_eq hj' (congrArg List.length
      (CoordinateCoverResolutionEquations.auxiliary_problem_boundary (S.baseChange2 L f) t hLocallyFiniteType
        (pullbackBoundaryList S L f s t D extra) keep)).symm
  have hComponent8 := @BoundaryPrefixCompatibility.surjective_smooth_pullback P j (A j) limitAlg hspec
    ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f) hStdBase hPb hBaseChangeProp
    (hDiffPow2 hStdBase.locallyOfFiniteType) hjLt (t.obj t.length)
    (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep).structureMap2
    ι.hom hSmoothHom hSurjHom hsnd
    (isStandard_of_eq hPullbackEq hTransformedSpec) (dim_prop_of_eq P hPullbackEq hP')
    (orderBounded_of_eq hPullbackEq hAuxOrderBound)
    (differentialPower_of_eq hPullbackEq _ _ hBaseChangeEq)
    (boundary_length_lt_of_eq hPullbackEq hj2)
  have hTransform : IsSequencePullback ι.hom
      (A j (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
        (pullbackBoundaryList S L f s t D extra) keep)).toBlowupSequence2
      (A j ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep).baseChange2 L f)).toBlowupSequence2 :=
    isSequencePullback_algorithm_congr (A j) hPullbackEq (HEq.refl ι.hom) hComponent8
  have hcomp := isSequencePullback_congr_hom hfst (hTransform.comp hbc)
  have hCompStage := (hcomp.of_source_iso (BlowupSequenceData.to_of_blowup_sequence_iso _).symm).of_target_iso
    (BlowupSequenceData.to_of_blowup_sequence_iso _).symm
  have hSeqBase2 := BlowupSequenceData.toMarked_toPrincipalization_eq
    (BlowupSequenceData.ofBlowupSequence (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hFiniteType extra keep)).toBlowupSequence2)
    (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult (s.boundary s.length) appendedSeq2
  have hSeqBase := BlowupSequenceData.toMarked_toPrincipalization_eq
    (BlowupSequenceData.ofBlowupSequence (A j (CoordinateCoverResolutionEquations.auxiliaryProblem (S.baseChange2 L f) t hLocallyFiniteType
      (pullbackBoundaryList S L f s t D extra) keep)).toBlowupSequence2)
    (t.proj t.length ≫ (S.baseChange2 L f).structureMap2) (t.ideal t.length) (S.baseChange2 L f).mult
    (t.boundary t.length) appendedSeq
  have hIsoComp := sequencePullbackData_cast hSeqBase.symm hSeqBase2.symm hCompStage.pullbackDataOfLevels
  have main := isSequencePullback_principalization_congr heq1.symm heq2.symm
    (MarkedBlowupSequenceData.append_isSequencePullback
      (pullback.fst S.structureMap2 (fieldSpecMap S.base L f)) s _ t _ hinv D hIsoComp)
  exact ⟨main.pullbackDataOfLevels⟩

end CoordinateCoverRecursion

end SchemeGeometry

end
