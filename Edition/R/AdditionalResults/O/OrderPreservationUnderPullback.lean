/- Reading edition
Defines preservation of ideal order in pullback squares over standard resolution problems
and establishes it for smooth morphisms and, under blowup hypotheses, field extensions.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.R.ResolutionBlowupHypotheses
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def PreservesOrderAfterPullback (T : ResolutionProblem.{u}) {Y : Scheme.{u}} (g : Y ⟶ T.scheme) : Prop :=
  ∀ (B : Scheme.{u}) (b : B ⟶ T.scheme) (pB : B ⟶ Spec (CommRingCat.of T.base))
    (ideal6 : B.IdealSheafData) (EB : List B.IdealSheafData),
    (ResolutionProblem.mk T.base B pB ideal6 T.mult EB).Valid3 →
    b ≫ T.structureMap2 = pB →
    ∀ (Q : Scheme.{u}) (q : Q ⟶ B) (p : Q ⟶ Y), IsPullback q p b g →
    ∀ (A : B.IdealSheafData) (y : ↥Q),
      orderAt (A.comap q) y = orderAt A (q.base y)

theorem preserves_order_pullback_of_smooth (T : ResolutionProblem.{u}) (_hT : T.Valid3)
    {Y : Scheme.{u}} (g : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth g] :
    PreservesOrderAfterPullback T g := by
  intro B b pB ideal6 EB hB hcomm Q q p hpb A y
  have : CharZero T.base := hB.charZero
  have : AlgebraicGeometry.Smooth pB := hB.smooth
  have : AlgebraicGeometry.Smooth q :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Smooth) hpb.flip inferInstance
  exact order_at_comap_smooth T.base pB q A y

theorem preserves_order_pullback_base_change (hG : ResolutionBlowupHypotheses.{u}) (T : ResolutionProblem.{u})
    (_hT : T.Valid3) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L) :
    PreservesOrderAfterPullback T (pullback.fst T.structureMap2 (fieldSpecMap T.base L f)) := by
  intro B b pB ideal6 EB hB hcomm Q q p hpb A y
  have hPullback : IsPullback q (p ≫ pullback.snd T.structureMap2 (fieldSpecMap T.base L f)) pB
      (fieldSpecMap T.base L f) := by
    rw [← hcomm]
    exact hpb.paste_vert (IsPullback.of_hasPullback T.structureMap2 (fieldSpecMap T.base L f))
  have he : hPullback.isoPullback.hom ≫ pullback.fst pB (fieldSpecMap T.base L f) = q :=
    hPullback.isoPullback_hom_fst
  have : IsOpenImmersion hPullback.isoPullback.hom := inferInstance
  have hResult := hG.baseChangeIdealAt (ResolutionProblem.mk T.base B pB ideal6 T.mult EB) hB L f A
      (hPullback.isoPullback.hom.base y)
  have hq : (pullback.fst pB (fieldSpecMap T.base L f)).base (hPullback.isoPullback.hom.base y)
      = q.base y := congrArg (fun m : Q ⟶ B => m.base y) he
  calc orderAt (A.comap q) y
      = orderAt (A.comap (hPullback.isoPullback.hom ≫
          pullback.fst pB (fieldSpecMap T.base L f))) y := by
        rw [he]
    _ = orderAt ((A.comap (pullback.fst pB (fieldSpecMap T.base L f))).comap
          hPullback.isoPullback.hom) y := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = orderAt (A.comap (pullback.fst pB (fieldSpecMap T.base L f)))
          (hPullback.isoPullback.hom.base y) :=
        order_at_comap_open_immersion _ _ y
    _ = orderAt A ((pullback.fst pB (fieldSpecMap T.base L f)).base
          (hPullback.isoPullback.hom.base y)) := hResult
    _ = orderAt A (q.base y) := by rw [hq]

end SchemeGeometry

end
