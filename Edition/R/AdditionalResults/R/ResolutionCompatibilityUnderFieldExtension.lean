/- Reading edition
Combines flat descent of residual ideals, isomorphism transport and bounded order tower
compatibility to establish resolution rule compatibility under extensions of the base
field.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.SurjectiveRefinementOfSequencePullbacks
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.F.FlatBaseChangeCompatibility
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.B.BoundaryFactorizationAndBaseChange
import R.AdditionalResults.O.OrderPreservationUnderPullback
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.B.BaseChangeSquareProperties
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.B.BoundaryCenterAlgorithmReindexedPullback
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.B.BoundaryAlgorithmFieldBaseChange
import R.AdditionalResults.B.BoundaryMonomialFactorization
import R.AdditionalResults.B.BoundaryFactorizationPullback
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

abbrev baseChangeProjection2 (T : ResolutionProblem.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange2 L f).scheme ⟶ T.scheme :=
  pullback.fst T.structureMap2 (fieldSpecMap T.base L f)

abbrev baseChangeStructureMap2 (T : ResolutionProblem.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (T.baseChange2 L f).scheme ⟶ Spec (CommRingCat.of L) :=
  pullback.snd T.structureMap2 (fieldSpecMap T.base L f)

private theorem comap_iso_inv_hom {A B : Scheme.{u}} (e : A ≅ B) (D : A.IdealSheafData) :
    (D.comap e.inv).comap e.hom = D := by
  rw [← Scheme.IdealSheafData.comap_comp, e.hom_inv_id]
  simp

private theorem residual_part_eq_of_unique {X : Scheme.{u}} {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : BoundaryFactorization E I M N)
    (hu : ∀ M' N' : X.IdealSheafData, BoundaryFactorization E I M' N' → M = M' ∧ N = N') :
    residualPart E I = N := by
  have hex : ∃ q : X.IdealSheafData × X.IdealSheafData, BoundaryFactorization E I q.1 q.2 :=
    ⟨(M, N), hs⟩
  have hch : BoundaryFactorization E I hex.choose.1 hex.choose.2 := hex.choose_spec
  have hNN := (hu _ _ hch).2
  unfold residualPart chooseBoundaryFactorization
  rw [dif_pos hex]
  exact hNN.symm

private theorem resolution_problem_mk_congr3 {k : Type u} [Field k] {A : Scheme.{u}}
    {p q : A ⟶ Spec (CommRingCat.of k)} {I J : A.IdealSheafData} {m n : ℕ}
    {E F : List A.IdealSheafData} (hp : p = q) (hI : I = J) (hm : m = n) (hE : E = F) :
    ResolutionProblem.mk k A p I m E = ResolutionProblem.mk k A q J n F := by
  subst hp; subst hI; subst hm; subst hE; rfl

private theorem sequence_compat_of_problem_eq (F : ResolutionAlgorithm.{u}) (B : ResolutionProblem.{u})
    {W U : ResolutionProblem.{u}} (h : W = U) (g : W.scheme ⟶ B.scheme) (g' : U.scheme ⟶ B.scheme)
    (hg : HEq g g')
    (hh : isPullbackAfterOmittingEmptyCenters g (F W).toBlowupSequence2 (F B).toBlowupSequence2) :
    isPullbackAfterOmittingEmptyCenters g' (F U).toBlowupSequence2 (F B).toBlowupSequence2 := by
  subst h
  have hgg := eq_of_heq hg
  subst hgg
  exact hh

theorem scheme_dim_nat_eq_of_iso {A B : Scheme.{u}} (e : A ≅ B) : schemeDimNat A = schemeDimNat B := by
  have hh := (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph
  rw [schemeDimNat_eq, schemeDimNat_eq]
  congr 1
  exact hh.topologicalKrullDim_eq

theorem standard_of_iso_pullback {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B)
    (s : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData)
    (h : (ResolutionProblem.mk k B s J m E).Valid3) :
    (ResolutionProblem.mk k A (e.hom ≫ s) (J.comap e.hom) m
      (E.map (fun D : B.IdealSheafData => D.comap e.hom))).Valid3 := by
  have hSmooth : AlgebraicGeometry.Smooth s := h.smooth
  have hqc : AlgebraicGeometry.QuasiCompact s := h.valid6
  exact
    { charZero := h.charZero
      locallyOfFiniteType := inferInstance
      ideal_ne_zero := support_avoids_components_comap_iso e J h.ideal_ne_zero
      one_le_mult := h.one_le_mult
      valid6 := inferInstance
      smooth := inferInstance
      hChart8 := simpleNormalCrossings_comap_iso s e E h.hChart8 }

theorem left_satisfies_base_change_condition {T : ResolutionProblem.{u}} (hT : T.Valid3)
    {Y : Scheme.{u}} {g : Y ⟶ T.scheme} (hg : PreservesOrderAfterPullback T g)
    (S : BaseChangeSquare T g) :
    PreservesOrderAfterPullback S.problem2 S.left := by
  intro B b pB ideal6 EB hvalid hCompat66 Q a b' hpb A y
  refine hg B (b ≫ S.proj7) pB ideal6 EB ?_ ?_ Q a (b' ≫ S.top) ?_ A y
  · exact
      { charZero := hvalid.charZero
        locallyOfFiniteType := hvalid.locallyOfFiniteType
        ideal_ne_zero := hvalid.ideal_ne_zero
        one_le_mult := hT.one_le_mult
        valid6 := hvalid.valid6
        smooth := hvalid.smooth
        hChart8 := hvalid.hChart8 }
  · rw [Category.assoc, S.proj_comp]
    exact hCompat66
  · exact hpb.paste_vert S.isPullback

theorem residual_part_descends_of_flat (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g] (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    ResidualPartDescends T g k' q := by
  intro S E hE hV
  have : AlgebraicGeometry.Flat S.left := S.left_flat
  obtain ⟨M, N, hMN⟩ := hG.factorizationExists S.problem2 S.valid
  have hu1 : ∀ M' N' : S.sourceModel.IdealSheafData,
      BoundaryFactorization S.boundary S.ideal M' N' → M = M' ∧ N = N' :=
    fun M' N' h' => hG.factorizationUnique S.problem2 S.valid M N M' N' hMN h'
  have h1 := comap_of_flat S.left hMN
  have hComapBoundary : BoundaryFactorization E (S.ideal.comap S.left) (M.comap S.left)
      (N.comap S.left) := (factorization_iff_of_boundary_equiv hE _ _ _).1 h1
  have hu2 : ∀ M' N' : S.targetModel.IdealSheafData,
      BoundaryFactorization E (S.ideal.comap S.left) M' N' →
        M.comap S.left = M' ∧ N.comap S.left = N' :=
    fun M' N' h' => hG.factorizationUnique (S.targetProblem k' q E) hV (M.comap S.left)
      (N.comap S.left) M' N' hComapBoundary h'
  rw [residual_part_eq_of_unique hComapBoundary hu2, residual_part_eq_of_unique hMN hu1]

theorem boundary_algorithm_base_change (hG : ResolutionBlowupHypotheses.{u}) (τ : IsoTransportAxioms.{u})
    (T : ResolutionProblem.{u}) (hT : T.Valid3) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    [AlgebraicGeometry.Flat g] (hg : PreservesOrderAfterPullback T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) :
    BoundaryAlgorithmBaseChange τ T g k' q := by
  intro S hSValid2 E hE hEProp
  have : AlgebraicGeometry.Flat S.left := S.left_flat
  exact boundary_algorithm_flat_pullback hG.monomialData τ S.problem2 S.targetModel k'
    (S.top ≫ q) S.left E hSValid2 hE.symm hEProp
    (fun B b pB hCompat66 ideal6 EB hEB Q a b' hpb A z =>
      left_satisfies_base_change_condition hT hg S B b pB ideal6 EB hEB hCompat66 Q a b' hpb A z)

namespace BaseChangeSquare

theorem field_extension_pullback2 {T : ResolutionProblem.{u}} {L : Type u} [Field L]
    {f : T.base →+* L} (S : BaseChangeSquare T (baseChangeProjection2 T L f)) :
    IsPullback S.left (S.top ≫ baseChangeStructureMap2 T L f) S.structureMap2 (fieldSpecMap T.base L f) := by
  have h := S.isPullback.paste_vert
    (IsPullback.of_hasPullback T.structureMap2 (fieldSpecMap T.base L f))
  rw [S.proj_comp] at h
  exact h

end BaseChangeSquare

theorem rule_commutes_with_field_extension (hG : ResolutionBlowupHypotheses.{u}) (n : ℕ)
    (F hFilter4 : ResolutionAlgorithm.{u}) (hF : BoundedOrderTowerCompatibility (fun d => d ≤ n) F hFilter4)
    (T : ResolutionProblem.{u}) (hT : T.Valid3) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    RuleCommutesWithBaseChange F n T (baseChangeProjection2 T L f) L (baseChangeStructureMap2 T L f) := by
  intro S hSValid E hE hV hd
  have hBaseChangeValid : PreservesOrderAfterPullback T (baseChangeProjection2 T L f) :=
    preserves_order_pullback_base_change hG T hT L f
  have hsq : IsPullback S.left (S.top ≫ baseChangeStructureMap2 T L f) S.structureMap2
      (fieldSpecMap T.base L f) := BaseChangeSquare.field_extension_pullback2 S
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : S.targetModel ≅ pullback S.structureMap2 (fieldSpecMap T.base L f),
        e.hom ≫ pullback.fst S.structureMap2 (fieldSpecMap T.base L f) = S.left ∧
          e.hom ≫ pullback.snd S.structureMap2 (fieldSpecMap T.base L f) =
            S.top ≫ baseChangeStructureMap2 T L f :=
    ⟨hsq.isoPullback, hsq.isoPullback_hom_fst, hsq.isoPullback_hom_snd⟩
  have hInvFst : e.inv ≫ S.left = pullback.fst S.structureMap2 (fieldSpecMap T.base L f) := by
    rw [← hfst, Iso.inv_hom_id_assoc]
  have hInvSnd : e.inv ≫ (S.top ≫ baseChangeStructureMap2 T L f) =
      pullback.snd S.structureMap2 (fieldSpecMap T.base L f) := by
    rw [← hsnd, Iso.inv_hom_id_assoc]
  have hComapInv : ∀ A : S.sourceModel.IdealSheafData,
      (A.comap S.left).comap e.inv =
        A.comap (pullback.fst S.structureMap2 (fieldSpecMap T.base L f)) := by
    intro A
    have h : (A.comap S.left).comap e.inv = A.comap (e.inv ≫ S.left) := by simp
    rw [h, hInvFst]
  have hComapEq : (S.ideal.comap (pullback.fst S.structureMap2 (fieldSpecMap T.base L f))).comap e.hom
      = S.ideal.comap S.left := by
    have h : (S.ideal.comap (pullback.fst S.structureMap2 (fieldSpecMap T.base L f))).comap e.hom
        = S.ideal.comap (e.hom ≫ pullback.fst S.structureMap2 (fieldSpecMap T.base L f)) := by simp
    rw [h, hfst]
  have hMapComap : ∀ l : List S.sourceModel.IdealSheafData,
      List.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv)
          (List.map (fun D : S.sourceModel.IdealSheafData => D.comap S.left) l)
        = List.map (fun D : S.sourceModel.IdealSheafData =>
            D.comap (pullback.fst S.structureMap2 (fieldSpecMap T.base L f))) l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, hComapInv a]
  have hListComapInv : ∀ l : List S.targetModel.IdealSheafData,
      List.map (fun D : (pullback S.structureMap2 (fieldSpecMap T.base L f)).IdealSheafData =>
          D.comap e.hom) (List.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv) l)
        = l := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, ih, comap_iso_inv_hom e a]
  have hDimLe : S.problem2.dim ≤ n := le_trans S.dim_le hdim
  have hModelValid2 : S.problem2.OrderBoundedByMult := (ResolutionProblem.order_bounded_by_mult_iff _).mpr hSValid
  have hBoundaryProp : ResolutionProblem.BoundaryEquiv (S.problem2.baseChange2 L f).boundary
      (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv)) := by
    have h := ResolutionProblem.BoundaryEquiv.map (fun D => D.comap e.inv) (by simp) hE
    rw [hMapComap] at h
    exact h
  have h0 := standard_of_iso_pullback (k := L) e.symm (S.top ≫ baseChangeStructureMap2 T L f)
    (S.ideal.comap S.left) S.mult E hV
  simp only [Iso.symm_hom] at h0
  rw [hInvSnd, hComapInv S.ideal] at h0
  have hBaseProp : ((S.problem2.baseChange2 L f).withBoundary
      (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))).Valid3 := h0
  have hDimBase : ((S.problem2.baseChange2 L f).withBoundary
      (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))).dim ≤ n := by
    have hde : schemeDimNat S.targetModel = schemeDimNat (pullback S.structureMap2 (fieldSpecMap T.base L f)) :=
      scheme_dim_nat_eq_of_iso e
    show schemeDimNat (pullback S.structureMap2 (fieldSpecMap T.base L f)) ≤ n
    rw [← hde]
    exact hd
  have hPointwise15 : ∀ y : ↥(pullback S.structureMap2 (fieldSpecMap T.base L f)),
      orderAt (S.ideal.comap (pullback.fst S.structureMap2 (fieldSpecMap T.base L f))) y
        ≤ (S.mult : ℕ∞) := by
    intro y
    have hy := S.order_comap_left_le_mult hT hBaseChangeValid hSValid (e.inv y)
    have h3 : orderAt ((S.ideal.comap S.left).comap e.symm.hom) y
        = orderAt (S.ideal.comap S.left) (e.symm.hom y) :=
      order_at_comap_open_immersion e.symm.hom _ y
    simp only [Iso.symm_hom] at h3
    rw [hComapInv S.ideal] at h3
    rw [h3]
    exact hy
  have hBaseChangeModelValid : ((S.problem2.baseChange2 L f).withBoundary
      (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))).OrderBoundedByMult :=
    (ResolutionProblem.order_bounded_by_mult_iff _).mpr hPointwise15
  have hBaseChange := hF.base_change S.problem2 S.valid hDimLe hModelValid2 L f
    (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv)) hBoundaryProp hBaseProp hDimBase hBaseChangeModelValid
  have hPullbackProp : ((((S.problem2.baseChange2 L f).withBoundary
        (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.targetModel (S.top ≫ baseChangeStructureMap2 T L f) e.hom).withBoundary E)
      = S.targetProblem L (baseChangeStructureMap2 T L f) E :=
    resolution_problem_mk_congr3 rfl hComapEq rfl rfl
  have hPullbackBoundary : ResolutionProblem.BoundaryEquiv
      ((((S.problem2.baseChange2 L f).withBoundary
        (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.targetModel (S.top ≫ baseChangeStructureMap2 T L f) e.hom)).boundary E := by
    show ResolutionProblem.BoundaryEquiv
      (List.map (fun D : (pullback S.structureMap2 (fieldSpecMap T.base L f)).IdealSheafData =>
        D.comap e.hom) (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))) E
    rw [hListComapInv]
    exact ResolutionProblem.BoundaryEquiv.refl2 E
  have hPullbackEq3 : (((((S.problem2.baseChange2 L f).withBoundary
        (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.targetModel (S.top ≫ baseChangeStructureMap2 T L f) e.hom)).withBoundary E).Valid3 := by
    rw [hPullbackProp]
    exact hV
  have hPullbackEq2 : (((((S.problem2.baseChange2 L f).withBoundary
        (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.targetModel (S.top ≫ baseChangeStructureMap2 T L f) e.hom)).withBoundary E).dim ≤ n := hd
  have hPullbackEq : (((((S.problem2.baseChange2 L f).withBoundary
        (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv))).pullbackAlong
        S.targetModel (S.top ≫ baseChangeStructureMap2 T L f) e.hom)).withBoundary E).OrderBoundedByMult := by
    rw [hPullbackProp]
    exact (ResolutionProblem.order_bounded_by_mult_iff _).mpr
      (fun y => S.order_comap_left_le_mult hT hBaseChangeValid hSValid y)
  have hSmoothHom : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hHomSurjective : AlgebraicGeometry.Surjective e.hom := inferInstance
  have hstrict := @BoundedOrderTowerCompatibility.dimStep (fun d => d ≤ n) F hFilter4 hF
    ((S.problem2.baseChange2 L f).withBoundary
      (E.map (fun D : S.targetModel.IdealSheafData => D.comap e.inv)))
    hBaseProp hDimBase hBaseChangeModelValid S.targetModel (S.top ≫ baseChangeStructureMap2 T L f) e.hom hSmoothHom hHomSurjective hsnd E hPullbackBoundary
    hPullbackEq3 hPullbackEq2 hPullbackEq
  have hres := hBaseChange.comp_surjective_sequence_pullback hstrict
  rw [hfst] at hres
  exact sequence_compat_of_problem_eq F S.problem2 hPullbackProp S.left S.left HEq.rfl hres

theorem flat_compat_of_field_extension (hG : ResolutionBlowupHypotheses.{u}) (τ : IsoTransportAxioms.{u}) (n : ℕ)
    (F hFilter4 : ResolutionAlgorithm.{u}) (hF : BoundedOrderTowerCompatibility (fun d => d ≤ n) F hFilter4)
    (T : ResolutionProblem.{u}) (hT : T.Valid3) (hdim : T.dim ≤ n) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) :
    FlatBaseChangeCompat τ F n T (baseChangeProjection2 T L f) L (baseChangeStructureMap2 T L f) := by
  have hFlatProj : AlgebraicGeometry.Flat (baseChangeProjection2 T L f) :=
    inferInstanceAs
      (AlgebraicGeometry.Flat (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)))
  exact ⟨rule_commutes_with_field_extension hG n F hFilter4 hF T hT hdim L f, hFlatProj,
    boundary_algorithm_base_change hG τ T hT (baseChangeProjection2 T L f)
      (preserves_order_pullback_base_change hG T hT L f) L (baseChangeStructureMap2 T L f),
    residual_part_descends_of_flat hG T (baseChangeProjection2 T L f) L (baseChangeStructureMap2 T L f),
    preserves_order_pullback_base_change hG T hT L f⟩

end SchemeGeometry

end
