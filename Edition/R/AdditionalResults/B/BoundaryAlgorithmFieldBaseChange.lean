/- Reading edition
Defines the hypothesis that ideal orders are preserved under base change to a
characteristic-zero field extension, shows the base-change projection is surjective, and
deduces compatibility of the boundary algorithm.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.B.BlowupSequencePullbackLength
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialityAlongTheOrderLocus
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.B.BoundaryCenterAlgorithmCorrectness
import R.AdditionalResults.B.BoundaryCenterAlgorithmReindexedPullback
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace SchemeGeometry

def OrderStableUnderFieldExtension : Prop :=
  ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structureMap2 = pB →
      ∀ (ideal6 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@ResolutionProblem.mk T.base T.instField B pB ideal6 T.mult EB).Valid3 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.structureMap2 (fieldSpecMap T.base L f)),
          IsPullback a b' b (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) →
          ∀ (A : B.IdealSheafData) (y : ↥Q), orderAt (A.comap a) y = orderAt A (a y)

instance instSurjectivePullbackFieldExt (k L : Type u) [Field k] [Field L]
    (f : k →+* L) (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.Surjective (pullback.fst p (fieldSpecMap k L f)) :=
  inferInstance

private theorem boundary_algorithm_base_change_pullback (hBasic : BoundaryIntersectionHypotheses.{u})
    (hinv : IsoTransportAxioms.{u})
    (hSplit23 : OrderStableUnderFieldExtension.{u}) (T : ResolutionProblem.{u})
    (hT : MonomialInvariant.IsMonomialOnOrderLocus T) (L : Type u) [Field L] [CharZero L]
    (f : T.base →+* L) (E' : List (T.baseChange2 L f).scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.baseChange2 L f).boundary E')
    (hT' : MonomialInvariant.IsMonomialOnOrderLocus ((T.baseChange2 L f).withBoundary E')) :
    isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base L f))
      (boundaryCenterAlgorithm hinv ((T.baseChange2 L f).withBoundary E')).toBlowupSequence2
      (boundaryCenterAlgorithm hinv T).toBlowupSequence2 := by
  have : AlgebraicGeometry.Flat (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) :=
    inferInstance
  have hUniversal : ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base)),
      b ≫ T.structureMap2 = pB →
      ∀ (ideal6 : B.IdealSheafData) (EB : List B.IdealSheafData),
        (@ResolutionProblem.mk T.base T.instField B pB ideal6 T.mult EB).Valid3 →
        ∀ (Q : Scheme.{u}) (a : Q ⟶ B)
          (b' : Q ⟶ pullback T.structureMap2 (fieldSpecMap T.base L f)),
          IsPullback a b' b (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) →
          ∀ (A : B.IdealSheafData) (z : ↥Q), orderAt (A.comap a) z = orderAt A (a z) :=
    hSplit23 T hT.valid L f
  exact boundary_algorithm_flat_pullback hBasic hinv T
    (pullback T.structureMap2 (fieldSpecMap T.base L f)) L
    (pullback.snd T.structureMap2 (fieldSpecMap T.base L f))
    (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) E' hT hE.symm hT' hUniversal

theorem boundary_algorithm_monomial_spec
    (hBasic : BoundaryIntersectionHypotheses.{u}) (hinv : IsoTransportAxioms.{u})
    (hSplit23 : OrderStableUnderFieldExtension.{u}) (P : ℕ → Prop) :
    MonomialInvariant.OrderLocusMonomialResolutionSpec P (boundaryCenterAlgorithm hinv) := by
  have hInv := boundary_center_algorithm_spec hBasic hinv
  have hLengthAll : ∀ T : ResolutionProblem.{u}, MonomialInvariant.IsMonomialOnOrderLocus T →
      ∀ i : ℕ, i < (boundaryCenterAlgorithm hinv T).length →
        (boundaryCenterAlgorithm hinv T).center i ≠ ⊤ := fun T hT i hi =>
    (Scheme.IdealSheafData.support_nonempty_iff_ne_top _).mp
      (algorithm_center_support_nonempty hBasic hinv T hT i hi)
  refine
    { dimensionInduction := fun T hT _ => hInv.dimensionInduction T hT
      cert := fun T hT _ => hInv.cert T hT
      base_change := ?_
      fieldExtension := ?_
      center_eq := fun T hT _ => hInv.center_eq T hT
      stageProperty := fun T hT _ => hInv.stageProperty T hT
      centerValid := fun T hT _ => hInv.centerValid T hT
      centerProperty := fun T hT _ => hInv.centerProperty T hT
      center_nonempty := fun T hT _ => hInv.center_nonempty T hT
      output_satisfies_requirement := fun T hT _ => hInv.output_satisfies_requirement T hT
      smoothPullback := ?_
      dimStep := ?_
      invariance := fun T hT _ => hInv.invariance T hT }
  · intro T hT _ L instL instCharZero f E' hE hT' _
    exact boundary_algorithm_base_change_pullback hBasic hinv hSplit23 T hT L f E' hE hT'
  · intro T hT _ L instL instCharZero f E' hE hT' _
    exact (boundary_algorithm_base_change_pullback hBasic hinv hSplit23 T hT L f E' hE
      hT').is_sequence_pullback_of_surjective (hLengthAll T hT)
  · intro T hT _ Y q h hSmooth5 hq E' hE hT' _
    exact boundary_algorithm_smooth_pullback hBasic hinv T hT Y q h hq E' hE hT'
  · intro T hT _ Y q h hSmooth5 hMorphism hq E' hE hT' _
    exact (boundary_algorithm_smooth_pullback hBasic hinv T hT Y q h hq E' hE
      hT').is_sequence_pullback_of_surjective (hLengthAll T hT)

end SchemeGeometry
