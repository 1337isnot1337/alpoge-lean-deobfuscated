/- Reading edition
Packages a resolution problem together with a pullback square along a morphism and
formulates Prop-valued conditions saying the resolution algorithm, boundary algorithm and
residual part commute with flat base change.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.O.OrderPreservationUnderPullback
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

structure BaseChangeSquare (T : ResolutionProblem.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) where
  sourceModel : Scheme.{u}
  targetModel : Scheme.{u}
  proj7 : sourceModel ⟶ T.scheme
  structureMap2 : sourceModel ⟶ Spec (CommRingCat.of T.base)
  ideal : sourceModel.IdealSheafData
  mult : ℕ
  boundary : List sourceModel.IdealSheafData
  left : targetModel ⟶ sourceModel
  top : targetModel ⟶ Y
  proj_comp : proj7 ≫ T.structureMap2 = structureMap2
  dim_le : schemeDimNat sourceModel ≤ T.dim
  isPullback : IsPullback left top proj7 g
  valid : (ResolutionProblem.mk T.base sourceModel structureMap2 ideal mult boundary).Valid3

namespace BaseChangeSquare

variable {T : ResolutionProblem.{u}} {Y : Scheme.{u}} {g : Y ⟶ T.scheme}

abbrev problem2 (S : BaseChangeSquare T g) : ResolutionProblem.{u} :=
  ResolutionProblem.mk T.base S.sourceModel S.structureMap2 S.ideal S.mult S.boundary

abbrev targetProblem (S : BaseChangeSquare T g) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (E : List S.targetModel.IdealSheafData) :
    ResolutionProblem.{u} :=
  (S.problem2.pullbackOverField S.targetModel k' (S.top ≫ q) S.left).withBoundary E

theorem orderAt_comap_left (S : BaseChangeSquare T g) (hT : T.Valid3)
    (hg : PreservesOrderAfterPullback T g) (A : S.sourceModel.IdealSheafData) (y : ↥S.targetModel) :
    orderAt (A.comap S.left) y = orderAt A (S.left.base y) := by
  have hValid :
      (ResolutionProblem.mk T.base S.sourceModel S.structureMap2 S.ideal T.mult S.boundary).Valid3 :=
    { charZero := S.valid.charZero
      locallyOfFiniteType := S.valid.locallyOfFiniteType
      ideal_ne_zero := S.valid.ideal_ne_zero
      one_le_mult := hT.one_le_mult
      valid6 := S.valid.valid6
      smooth := S.valid.smooth
      hChart8 := S.valid.hChart8 }
  exact hg S.sourceModel S.proj7 S.structureMap2 S.ideal S.boundary hValid S.proj_comp
    S.targetModel S.left S.top S.isPullback A y

theorem orderAt_comap_left_le (S : BaseChangeSquare T g) (hT : T.Valid3)
    (hg : PreservesOrderAfterPullback T g) (A : S.sourceModel.IdealSheafData) (c : ℕ∞)
    (hA : ∀ x : ↥S.sourceModel, orderAt A x ≤ c) (y : ↥S.targetModel) :
    orderAt (A.comap S.left) y ≤ c := by
  rw [S.orderAt_comap_left hT hg A y]
  exact hA (S.left.base y)

theorem left_flat (S : BaseChangeSquare T g) [AlgebraicGeometry.Flat g] :
    AlgebraicGeometry.Flat S.left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) S.isPullback.flip ‹AlgebraicGeometry.Flat g›

end BaseChangeSquare

def ResidualPartDescends (T : ResolutionProblem.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme)
    (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : BaseChangeSquare T g) (E : List S.targetModel.IdealSheafData),
    ResolutionProblem.BoundaryEquiv (List.map (fun D => D.comap S.left) S.boundary) E →
    (S.targetProblem k' q E).Valid3 →
      residualPart E (S.ideal.comap S.left)
        = (residualPart S.boundary S.ideal).comap S.left

def RuleCommutesWithBaseChange (F : ResolutionAlgorithm.{u}) (n : ℕ) (T : ResolutionProblem.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : BaseChangeSquare T g),
    (∀ x : ↥S.sourceModel, orderAt S.ideal x ≤ (S.mult : ℕ∞)) →
    ∀ (E : List S.targetModel.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (List.map (fun D => D.comap S.left) S.boundary) E →
      (S.targetProblem k' q E).Valid3 →
      schemeDimNat S.targetModel ≤ n →
        isPullbackAfterOmittingEmptyCenters S.left (F (S.targetProblem k' q E)).toBlowupSequence2 (F S.problem2).toBlowupSequence2

def BoundaryAlgorithmBaseChange (τ : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u}) {Y : Scheme.{u}}
    (g : Y ⟶ T.scheme) (k' : Type u) [Field k'] (q : Y ⟶ Spec (CommRingCat.of k')) : Prop :=
  ∀ (S : BaseChangeSquare T g),
    MonomialInvariant.IsMonomialOnOrderLocus S.problem2 →
    ∀ (E : List S.targetModel.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (List.map (fun D => D.comap S.left) S.boundary) E →
      MonomialInvariant.IsMonomialOnOrderLocus (S.targetProblem k' q E) →
        isPullbackAfterOmittingEmptyCenters S.left
          (boundaryCenterAlgorithm τ (S.targetProblem k' q E)).toBlowupSequence2
          (boundaryCenterAlgorithm τ S.problem2).toBlowupSequence2

structure FlatBaseChangeCompat (τ : IsoTransportAxioms.{u}) (F : ResolutionAlgorithm.{u}) (n : ℕ)
    (T : ResolutionProblem.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) : Prop where
  rule : RuleCommutesWithBaseChange F n T g k' q
  flat : AlgebraicGeometry.Flat g
  baseChange4 : BoundaryAlgorithmBaseChange τ T g k' q
  descent2 : ResidualPartDescends T g k' q
  order : PreservesOrderAfterPullback T g

end SchemeGeometry

end
