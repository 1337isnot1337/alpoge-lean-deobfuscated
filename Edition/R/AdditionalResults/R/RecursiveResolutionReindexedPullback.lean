/- Reading edition
Proves elementary support lemmas and constructs reindexed pullback data relating a smooth
pullback of a marked sequence to the recursive resolution appended after it, chosen from
an existence statement.
-/

import Mathlib
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.R.ReindexedBlowupPullbacksAndAvoidedCenters
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.B.BoundaryCenterAlgorithmReindexedPullback
import R.AdditionalResults.M.MarkedBlowupBoundaryPropagation
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.B.BoundaryReindexingUnderBaseChange
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace RecursiveResolutionPullback

private theorem apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (x : ↥A) : f x = g x := by
  subst h; rfl

private theorem mem_support_of_eq {A : Scheme.{u}} {M : A.IdealSheafData} {x y : ↥A} (h : x = y)
    (hx : y ∈ M.support) : x ∈ M.support := by
  subst h; exact hx

private theorem proj_zero_isoZero_inv_apply {W : Scheme.{u}} (n : SchemeGeometry.BlowupSequenceData W) (w : ↥W) :
    (n.proj 0) (n.isoZero.inv w) = w := by
  have h1 := apply_congr (SchemeGeometry.BlowupSequenceData.proj_zero3 n) (n.isoZero.inv w)
  exact h1.trans (Scheme.inv_hom_apply n.isoZero w)

private theorem not_mem_support_of_eq_top {A : Scheme.{u}} {M : A.IdealSheafData} (h : M = ⊤)
    (x : ↥A) : x ∉ M.support := by
  have h2 : (↑M.support : Set ↥A) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty M).mp h
  intro hx
  have hx' : x ∈ (↑M.support : Set ↥A) := hx
  rw [h2] at hx'
  exact hx'

private theorem false_of_support_meets_image {X' Y W Z : Scheme.{u}} (q : X' ⟶ Y) (pr : W ⟶ Y)
    (M : W.IdealSheafData)
    (hDisjointImage2 : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ pr) z)
    (hz : g z ∈ M.support) : False :=
  hDisjointImage2 (g z) hz x hx

private theorem false_of_support_meets_image_comp {X' Y W Z Z' : Scheme.{u}} (q : X' ⟶ Y)
    (pr : W ⟶ Y) (M : W.IdealSheafData)
    (hDisjointImage2 : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ Z') (h : Z' ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ (h ≫ pr)) z)
    (hz : h (g z) ∈ M.support) : False :=
  hDisjointImage2 (h (g z)) hz x hx

theorem exists_reindexed_pullback_recursive
    (P : ℕ → Prop) (towerAt : ℕ → ResolutionAlgorithm.{u}) (hTowerSpec2 : ResolutionAlgorithm.{u}) (j₁ : ℕ)
    (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (s' : MarkedBlowupSequenceData (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2
      (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal (BoundaryPullbackComparison.reducedPullbackProblem S q).mult
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary)
    (D : ReindexedPullbackData q s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hCoverCenter : CoverCenterHypotheses.{u}) (hspec : BoundaryPrefixCompatibility P j₁ (towerAt j₁) hTowerSpec2)
    (hV : S.Valid3) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).Valid3)
    (hj : j₁ < (s.boundary s.length).length)
    (hVanish8 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.finalMap = ⊤)
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hdim : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim ≤ T.dim) :
    Nonempty (ReindexedPullbackData q s'.toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => towerAt i S') S s [] 0
        j₁).toPrincipalization2.toBlowupSequence2) := by
  classical
  set boundaryComp := (s.boundary s.length).get ⟨j₁, hj⟩ with hBoundaryComp
  have hFinalMap : s.toPrincipalization2.structureMap2 s.toPrincipalization2.length = s.toBlowupSequenceData.proj s.length :=
    SchemeGeometry.BlowupSequenceData.toBlowupSequence_proj s.toBlowupSequenceData s.length
  have hDisjointImage2 : ∀ y : ↥(s.obj s.length), y ∈ boundaryComp.support →
      ∀ x'' : ↥X', q x'' ≠ (s.toBlowupSequenceData.proj s.length) y := by
    intro y hy x'' hxy
    have hpb := D.is_pullback_final_map
    have hcomm : (s.toPrincipalization2.structureMap2 s.toPrincipalization2.length) y = q x'' :=
      (apply_congr hFinalMap y).trans hxy.symm
    obtain ⟨w, hw1, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y x'' hcomm
    have h3 := apply_congr hpb.isoPullback_inv_fst w
    have h1 : D.finalMap (hpb.isoPullback.inv w) = y := h3.trans hw1
    have h4 : (hpb.isoPullback.inv w) ∈ (boundaryComp.comap D.finalMap).support :=
      Scheme.IdealSheafData.mem_support_comap_iff.mpr (mem_support_of_eq h1 hy)
    exact not_mem_support_of_eq_top hVanish8 _ h4
  have hb : (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary = s.boundary s.length := by
    rw [SchemeGeometry.CoordinateCoverResolutionEquations.auxiliary_problem_boundary]
    simp
  have hj' : j₁ < (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary.length := by
    rw [hb]; exact hj
  have hBoundaryGet : (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary.get ⟨j₁, hj'⟩ = boundaryComp := by
    rw [hBoundaryComp]
    have hgen : ∀ (L L' : List (s.obj s.length).IdealSheafData), L = L' →
        ∀ (h1 : j₁ < L.length) (h2 : j₁ < L'.length), L.get ⟨j₁, h1⟩ = L'.get ⟨j₁, h2⟩ := by
      rintro L L' rfl h1 h2
      rfl
    exact hgen _ _ hb hj' hj
  have hCoverStep := SchemeGeometry.CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hV hm hO s hft [] 0 hVc
  have hCoverAux := SchemeGeometry.CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hV hm hO s hft [] 0 hVc
  obtain ⟨hPlaceDivides, hDegreeBound, -, hD0, hInvariant, idx, hFlatBound3, -, -⟩ :=
    hspec.shape (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0) hVc hP hCoverStep hCoverAux hj'
  have hLengthStep : ∀ r : ℕ,
      r ≤ (towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).length →
      ∀ z : ↥((towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).obj2 r),
        z ∈ (hPlaceDivides r).support →
        ((towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).structureMap2 r) z
          ∈ boundaryComp.support := by
    intro r
    induction r with
    | zero =>
      intro _ z hz
      rw [hD0, hBoundaryGet] at hz
      exact mem_support_of_eq (apply_congr (SchemeGeometry.BlowupSequence2.stage_map_zero _) z)
        (Scheme.IdealSheafData.mem_support_comap_iff.mp hz)
    | succ r ih =>
      intro hr z hz
      have hrLt : r < (towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).length := hr
      have hmem : ((towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).stepMap2 r) z
          ∈ (hPlaceDivides r).support := by
        by_cases hc : hDegreeBound = true ∧ r = 0
        · obtain ⟨hb1, hb2⟩ := hc
          subst hb2
          obtain ⟨-, -, hD1⟩ := idx hb1
          have hz' : z ∈ (hPlaceDivides 1).support := hz
          rw [hD1] at hz'
          exact Scheme.IdealSheafData.mem_support_comap_iff.mp hz'
        · rw [hFlatBound3 r hrLt hc] at hz
          exact SchemeGeometry.strict_transform_support_subset _ _ _ hz
      have hnext := ih (le_of_lt hrLt) _ hmem
      exact mem_support_of_eq (apply_congr (SchemeGeometry.BlowupSequence2.stage_map_succ _ r) z) hnext
  have hUnique : ∀ nn : SchemeGeometry.BlowupSequenceData (s.obj s.length),
      nn = SchemeGeometry.BlowupSequenceData.ofBlowupSequence
        (towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).toBlowupSequence2 →
      ∀ (r : ℕ) (z : ↥(nn.obj r)), z ∈ (nn.center r).support → r < nn.length →
        (nn.proj r) z ∈ boundaryComp.support := by
    rintro nn rfl r z hz hr
    have hr' : r < (towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).length := hr
    have hz2 : z ∈ ((towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).center r).support :=
      hz
    have hmem := hLengthStep r (le_of_lt hr') z (hInvariant r hr' hz2)
    exact mem_support_of_eq (apply_congr (SchemeGeometry.BlowupSequenceData.ofBlowupSequence_proj
      (towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).toBlowupSequence2 r) z) hmem
  have c : SchemeGeometry.ReindexedPullbackData q s'.toBlowupSequence s.toBlowupSequence := by
    rw [← SchemeGeometry.MarkedBlowupSequenceData.toPrincipalization_tower s,
        ← SchemeGeometry.MarkedBlowupSequenceData.toPrincipalization_tower s']
    exact D
  have hcd : ∀ (tt : SchemeGeometry.MarkedBlowupSequenceData (s.proj s.length ≫ S.structureMap2)
      (s.ideal s.length) S.mult (s.boundary s.length)),
      (s.append4 tt hinv).toBlowupSequence = (s.toBlowupSequenceData.append4 tt.toBlowupSequenceData).toBlowupSequence := fun tt =>
    congrArg SchemeGeometry.BlowupSequenceData.toBlowupSequence
      ((SchemeGeometry.MarkedBlowupSequenceData.append_toBlowupSequenceData s tt hinv).trans rfl)
  have main : ∀ (tt : SchemeGeometry.MarkedBlowupSequenceData (s.proj s.length ≫ S.structureMap2)
        (s.ideal s.length) S.mult (s.boundary s.length)),
      tt.toBlowupSequenceData = SchemeGeometry.BlowupSequenceData.ofBlowupSequence
        (towerAt j₁ (SchemeGeometry.CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).toBlowupSequence2 →
      Nonempty (SchemeGeometry.ReindexedPullbackData q s'.toPrincipalization2.toBlowupSequence2
        (s.append4 tt hinv).toPrincipalization2.toBlowupSequence2) := by
    intro tt hTower
    have hEstimate := hUnique tt.toBlowupSequenceData hTower
    rw [SchemeGeometry.MarkedBlowupSequenceData.toPrincipalization_tower s',
        SchemeGeometry.MarkedBlowupSequenceData.toPrincipalization_tower (s.append4 tt hinv), hcd tt]
    refine SchemeGeometry.ReindexedPullbackData.nonempty_append_of_avoids_tail q s'.toBlowupSequenceData s.toBlowupSequenceData
      tt.toBlowupSequenceData c ?_
    intro i hi1 hiLe z hz x'' hx
    rcases eq_or_lt_of_le hi1 with he | hlt
    · subst he
      rw [SchemeGeometry.BlowupSequenceData.append_center_at_length] at hz
      rw [SchemeGeometry.BlowupSequenceData.proj_append_of_le _ _ (le_refl _)] at hx
      have hSupportMem := Scheme.IdealSheafData.mem_support_comap_iff.mp hz
      have hz2 := Scheme.IdealSheafData.mem_support_comap_iff.mp hSupportMem
      have hy := hEstimate 0 _ hz2 (by omega)
      exact false_of_support_meets_image q (s.toBlowupSequenceData.proj s.length) boundaryComp hDisjointImage2 _ z x'' hx
        (mem_support_of_eq (proj_zero_isoZero_inv_apply _ _).symm hy)
    · rw [SchemeGeometry.BlowupSequenceData.append_center_of_gt _ _ hlt] at hz
      rw [SchemeGeometry.BlowupSequenceData.proj_append_of_gt _ _ hlt] at hx
      have hSupportMem := Scheme.IdealSheafData.mem_support_comap_iff.mp hz
      have hy := hEstimate (i - s.toBlowupSequenceData.length) _ hSupportMem (by omega)
      exact false_of_support_meets_image_comp q (s.toBlowupSequenceData.proj s.length) boundaryComp hDisjointImage2 _
        (tt.toBlowupSequenceData.proj (i - s.toBlowupSequenceData.length)) z x'' hx hy
  obtain ⟨witness, heq, -⟩ := SchemeGeometry.CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P towerAt hTowerSpec2 j₁ hspec
      (fun S' _ i => towerAt i S') (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdim hP hVc
      (by simpa using hj) (fun derivCoeffs hCoeff => SchemeGeometry.CoordinateResolutionPullback.order_locus_disjoint_take_zero S s derivCoeffs hCoeff)
  rw [heq]
  exact main _ (SchemeGeometry.BlowupSequenceData.toMarked_toBlowupSequenceData _ _ _ _ _ _)

def reindexedPullbackRecursive
    (P : ℕ → Prop) (towerAt : ℕ → ResolutionAlgorithm.{u}) (hTowerSpec2 : ResolutionAlgorithm.{u}) (j₁ : ℕ)
    (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (s' : MarkedBlowupSequenceData (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2
      (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal (BoundaryPullbackComparison.reducedPullbackProblem S q).mult
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary)
    (D : ReindexedPullbackData q s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
    (hCoverCenter : CoverCenterHypotheses.{u}) (hspec : BoundaryPrefixCompatibility P j₁ (towerAt j₁) hTowerSpec2)
    (hV : S.Valid3) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim)
    (hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).Valid3)
    (hj : j₁ < (s.boundary s.length).length)
    (hVanish8 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.finalMap = ⊤)
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hdim : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim ≤ T.dim) :
    ReindexedPullbackData q s'.toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S' _ i => towerAt i S') S s [] 0
        j₁).toPrincipalization2.toBlowupSequence2 :=
  (exists_reindexed_pullback_recursive P towerAt hTowerSpec2 j₁ S q s s' D hft hCoverCenter hspec hV hm hO hP hVc hj hVanish8
    hinv T hdim).some

end RecursiveResolutionPullback

end SchemeGeometry

end
