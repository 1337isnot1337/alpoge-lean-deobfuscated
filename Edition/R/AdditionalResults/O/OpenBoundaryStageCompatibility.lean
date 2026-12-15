/- Reading edition
Defines and initializes an invariant for lifted boundary resolutions, then uses it to
compare controlled ideals, bound derivative ideals and establish normal crossings for
lifted centers.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.T.TrivialBoundaryDivisorRemoval
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.ControlledTransformsOnBoundaryStages
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BoundaryLiftControlledIdealComparisons
import R.AdditionalResults.C.ControlledIdealPowerComparison
import R.AdditionalResults.R.RestrictedOrderLocusLifting
import R.AdditionalResults.B.BoundaryStageInvariantForLiftedResolution
import R.AdditionalResults.C.ClopenRestrictionsOfBoundaryBlowups
import R.AdditionalResults.L.LiftedBoundaryCentersAndIdentitySteps
import R.AdditionalResults.M.MovingBoundaryEntriesToTheFront
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem comap_iso_eq_top_iff2 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) :
    J.comap e.hom = ⊤ ↔ J = ⊤ := by
  constructor
  · intro h
    have h2 : J.comap (e.inv ≫ e.hom) = (J.comap e.hom).comap e.inv := by
      rw [Scheme.IdealSheafData.comap_comp]
    rw [e.inv_hom_id, Scheme.IdealSheafData.comap_id, h,
      Scheme.IdealSheafData.comap_top] at h2
    exact h2
  · rintro rfl
    exact Scheme.IdealSheafData.comap_top ..

private theorem drop_trivial_cons_of_eq_top {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D = ⊤) (E : List X.IdealSheafData) :
    dropTrivial (D :: E) = dropTrivial E := by
  subst h
  simp [dropTrivial]

private theorem drop_trivial_cons_of_ne_top2 {X : Scheme.{u}} {D : X.IdealSheafData}
    (h : D ≠ ⊤) (E : List X.IdealSheafData) :
    dropTrivial (D :: E) = D :: dropTrivial E := by
  simp [dropTrivial, h]

theorem drop_trivial_map_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (E : List Y.IdealSheafData) :
    dropTrivial (List.map (fun D => D.comap e.hom) E) =
      List.map (fun D => D.comap e.hom) (dropTrivial E) := by
  induction E with
  | nil => simp [dropTrivial]
  | cons D E ih =>
    by_cases h : D = ⊤
    · have h' : D.comap e.hom = ⊤ := (comap_iso_eq_top_iff2 e D).mpr h
      simp only [List.map_cons, drop_trivial_cons_of_eq_top h,
        drop_trivial_cons_of_eq_top h', ih]
    · have h' : D.comap e.hom ≠ ⊤ := fun hc => h ((comap_iso_eq_top_iff2 e D).mp hc)
      simp only [List.map_cons, drop_trivial_cons_of_ne_top2 h,
        drop_trivial_cons_of_ne_top2 h', ih]

private theorem drop_trivial_append {Y : Scheme.{u}} (A B : List Y.IdealSheafData) :
    dropTrivial (A ++ B) = dropTrivial A ++ dropTrivial B := by
  simp only [dropTrivial, List.filter_append]

private theorem drop_trivial_cons_congr {Y : Scheme.{u}} (a : Y.IdealSheafData)
    {L L' : List Y.IdealSheafData} (h : dropTrivial L = dropTrivial L') :
    dropTrivial (a :: L) = dropTrivial (a :: L') := by
  by_cases ha : a = ⊤
  · rw [drop_trivial_cons_of_eq_top ha L, drop_trivial_cons_of_eq_top ha L']
    exact h
  · rw [drop_trivial_cons_of_ne_top2 ha L, drop_trivial_cons_of_ne_top2 ha L', h]

private theorem drop_trivial_map_drop_trivial {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (E : List X.IdealSheafData) :
    dropTrivial (List.map f E) = dropTrivial (List.map f (dropTrivial E)) := by
  induction E with
  | nil => simp [dropTrivial]
  | cons a E ih =>
    by_cases ha : a = ⊤
    · have h1 : dropTrivial (a :: E) = dropTrivial E := drop_trivial_cons_of_eq_top ha E
      have h2 : f a = ⊤ := by rw [ha]; exact hf
      have h3 : dropTrivial (List.map f (a :: E)) = dropTrivial (List.map f E) := by
        rw [List.map_cons]
        exact drop_trivial_cons_of_eq_top h2 (List.map f E)
      rw [h1, h3]
      exact ih
    · have h1 : dropTrivial (a :: E) = a :: dropTrivial E := drop_trivial_cons_of_ne_top2 ha E
      rw [h1]
      simp only [List.map_cons]
      exact drop_trivial_cons_congr (f a) ih

theorem drop_trivial_map_append_congr {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤) (D : Y.IdealSheafData)
    (E E' : List X.IdealSheafData) (h : dropTrivial E = dropTrivial E') :
    dropTrivial (List.map f E ++ [D]) = dropTrivial (List.map f E' ++ [D]) := by
  rw [drop_trivial_append (List.map f E) [D], drop_trivial_append (List.map f E') [D],
    drop_trivial_map_drop_trivial f hf E, drop_trivial_map_drop_trivial f hf E', h]

namespace BoundaryStepCompatibility

theorem restricted_stage_ker_le_lifted_center (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (t : ℕ) (ht : t < s.length) :
    Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) ≤
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t := by
  have hlt : t < s.toBlowupSequence2.length := ht
  have hc := ambient_center_eq_restricted_pushforward T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t hlt
  rw [hc, pushforward_ideal_eq_ker2]
  exact Scheme.Hom.le_ker_comp _ _

structure OpenBoundaryStageInvariant (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens) (t : ℕ) : Prop where
  existsStepIdeal : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l i).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
  hIdx9 : j < ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).length
  derivBound3 : ∀ [locallyFiniteTypeInst : AlgebraicGeometry.LocallyOfFiniteType
        (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      iteratedDerivIdealSheaf T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) n
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t) ≤
        ⨆ l ≤ n, iteratedRelativeDerivIdealSheaf T.base
          (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)) (n - l)
          (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
  boundaryMapEq :
    dropTrivial (List.map (fun D => D.comap (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j)) =
      dropTrivial (List.map (fun D => D.comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) (s.boundary t))
  boundaryCondition : IsSimpleNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t)
  boundaryEntryEq : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t)[j]'hIdx9 =
      Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)
  smooth_structureMap :
    AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)

namespace OpenBoundaryStageInvariant

theorem exceptional_factor_of_invariant {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t) :
    ∀ i < t, ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult i).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := hinv.existsStepIdeal 0 (Nat.zero_le _) i hi
  refine ⟨B, ?_⟩
  have h0 : controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 i =
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult i :=
    controlledIteratedDerivIdeal_zero_order hres hno T j hj I₀ E₀ s hpr i
  simp only [Nat.sub_zero] at hB
  rw [hB, h0]

private theorem comap_eq_of_commutative_square {X A A' B : Scheme.{u}} (ι : A' ⟶ A) (p : A ⟶ X)
    (q : A' ⟶ B) (e : B ⟶ X) (I : X.IdealSheafData) (hsq : ι ≫ p = q ≫ e) :
    (I.comap p).comap ι = (I.comap e).comap q := by
  rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp]

private theorem controlled_transform_comap_eq {A A' B B' : Scheme.{u}} (m : ℕ)
    (π : B ⟶ A) (baseMap6 : A' ⟶ A) (ιB : B' ⟶ B) (ρ : B' ⟶ A')
    (C J : A.IdealSheafData) (J' : B.IdealSheafData)
    (c pulledIdeal : A'.IdealSheafData) (transformedIdeal : B'.IdealSheafData)
    (hsq : ιB ≫ π = ρ ≫ baseMap6)
    (hCenterEq4 : C.comap baseMap6 = c)
    (hInduct : J.comap baseMap6 = pulledIdeal)
    (hPowLe68 : exceptionalIdeal π C ^ m * J' = J.comap π)
    (hsucc : exceptionalIdeal ρ c ^ m * transformedIdeal = pulledIdeal.comap ρ)
    (hCartier2 : isEffectiveCartierIdeal (exceptionalIdeal ρ c)) :
    J'.comap ιB = transformedIdeal := by
  have hComapExceptional : (exceptionalIdeal π C).comap ιB = exceptionalIdeal ρ c := by
    rw [exceptional_ideal_eq_comap, exceptional_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, hsq,
      Scheme.IdealSheafData.comap_comp, hCenterEq4]
  have hFactorEq19 : exceptionalIdeal ρ c ^ m * J'.comap ιB = exceptionalIdeal ρ c ^ m * transformedIdeal := by
    rw [hsucc, ← hComapExceptional, ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul,
      hPowLe68, ← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp, hInduct]
  exact (hCartier2.pow m).mul_left_cancel2 hFactorEq19

private theorem controlled_comap_of_step_existence
    (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents) (t : ℕ) :
    t ≤ s.length →
    (∀ i < t, ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult i).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map i)) →
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.ideal t := by
  induction t with
  | zero =>
      intro _ _
      have hs0 : s.structureMap2 0 = s.isoZero.hom := by
        rw [← BlowupSequenceData.ofBlowupSequence_proj s.toBlowupSequence2 0, BlowupSequenceData.proj_zero3,
          BlowupSequenceData.ofBlowupSequence_isoZero]
      have hsq := (boundary_stage_map_comp_proj hres hno T j hj I₀ E₀ s hpr 0).trans
        (congrArg (fun f => f ≫ boundarySubschemeInclusion T j hj I₀ E₀) hs0)
      have hb := comap_eq_of_commutative_square (boundaryStageMap hres hno T j hj I₀ E₀ s hpr 0)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).proj 0) s.isoZero.hom
        (boundarySubschemeInclusion T j hj I₀ E₀) I₀ hsq
      rw [BlowupSequenceData.proj_zero3] at hb
      rw [BlowupSequenceData.controlledIdeal_zero]
      exact hb.trans s.boundary5.symm
  | succ t ih =>
      intro ht hStepHyp
      have htLtLen : t < s.length := Nat.lt_of_succ_le ht
      have hInduct := ih (Nat.le_of_lt htLtLen) (fun i hi => hStepHyp i (Nat.lt_succ_of_lt hi))
      have := boundary_stage_map_closed_immersion hres hno T j hj I₀ E₀ s hpr t
      have hCenterEq4 : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).comap
            (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
        rw [lift_boundary_center_eq_pushforward]
        exact comap_map_of_closed_immersion _ _
      have hPowLe68 : exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
              ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t) ^ T.mult *
            (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult (t + 1) =
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
            ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) :=
        BlowupSequenceData.exceptional_pow_mul_controlledIdeal_succ (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr) I₀ T.mult t
          (hStepHyp t (Nat.lt_succ_self t))
      have hStepMapProp : isBlowup (s.stepMap2 t) (s.center t) :=
        (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.stepSpec t
          (by rw [MarkedBlowupSequenceData.ofMarkedSequence_length]; exact htLtLen)
      exact controlled_transform_comap_eq T.mult ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t)
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr (t + 1)) (s.stepMap2 t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult (t + 1))
        (s.center t) (s.ideal t) (s.ideal (t + 1))
        (boundaryStageMap_succ_comp_map hres hno T j hj I₀ E₀ s hpr t) hCenterEq4 hInduct hPowLe68
        (s.idealStep t htLtLen) (exceptionalIdeal_isLocallyPrincipal hStepMapProp)

theorem controlledIdeal_comap_boundaryStage {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (boundaryStageMap hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  controlled_comap_of_step_existence hres hno T j hj I₀ E₀ s hpr t ht hinv.exceptional_factor_of_invariant

theorem controlled_comap_restricted_stage {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t) (ht : t ≤ s.length) :
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι := by
  refine Eq.trans (Scheme.IdealSheafData.comap_comp ..) ?_
  exact congrArg
    (fun I : (s.toBlowupSequence2.obj2 t).IdealSheafData =>
      I.comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)
    (controlledIdeal_comap_boundaryStage hinv ht)

theorem center_support_subset_orderLocus2 {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (ht : t < s.length) :
    (↑((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      orderLocus ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t) T.mult := by
  have ht' : t < s.toBlowupSequence2.length := ht
  have hLenLe5 : t ≤ s.length := le_of_lt ht
  have hMultPos : 0 < T.mult := hm
  have : AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structureMap
  have : AlgebraicGeometry.IsClosedImmersion
      (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    isClosedImmersion_restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ hU t
  have : AlgebraicGeometry.Smooth
      (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) := by
    rw [restrictedEmbedding_comp_structureMap T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact smooth_restricted_stage T j hj I₀ E₀ s U₀ hV t (le_of_lt ht')
  have hdom := hinv.derivBound3 (T.mult - 1) (Nat.sub_lt hMultPos Nat.one_pos)
  have hPowLeAll : ∀ l < T.mult,
      controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact controlledIteratedDeriv_pow_le hres hno T j hj I₀ E₀ s hpr hPowerBound22 l hl t hLenLe5
      (hinv.exceptional_factor_of_invariant) (hinv.existsStepIdeal l (le_of_lt hl))
  have hc : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t =
      pushforwardIdeal (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) :=
    ambient_center_eq_restricted_pushforward T j hj I₀ E₀ s hres hno hpr U₀ hU hm hsupp t ht'
  have hFactorEq19 : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
      (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) =
      (s.ideal t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι :=
    controlled_comap_restricted_stage hinv hLenLe5
  intro x hx
  rw [hc, support_pushforward_closed_immersion] at hx
  obtain ⟨y, hy0, rfl⟩ := hx
  have hy1 : y ∈ orderLocus ((s.ideal t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι) T.mult :=
    restricted_center_subset_orderLocus T j hj I₀ E₀ s U₀ hV t ht' hy0
  have hy2 : y ∈ orderLocus
      (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t).comap
        (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)) T.mult := by
    rw [hFactorEq19]
    exact hy1
  exact orderLocus_of_restriction_deriv_bound T.base
    (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
    (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) T.mult hm
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t)
    (fun l => controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hdom hPowLeAll y hy2

private theorem ker_comp_eq_ker_subscheme_comp2 {A S P : Scheme.{u}} (g : A ⟶ S)
    [AlgebraicGeometry.IsClosedImmersion g] (f : S ⟶ P) :
    Scheme.Hom.ker (g ≫ f) = Scheme.Hom.ker ((Scheme.Hom.ker g).subschemeι ≫ f) := by
  symm
  rw [← ker_subscheme_iso_hom_comp g, Category.assoc, Scheme.Hom.ker_comp_of_isIso]

private theorem pushforward_ideal_iso_comp {A S P : Scheme.{u}} (e : A ≅ S) (f : S ⟶ P)
    (C : A.IdealSheafData) :
    pushforwardIdeal (e.hom ≫ f) C = pushforwardIdeal f (C.comap e.inv) := by
  have : AlgebraicGeometry.IsClosedImmersion (C.subschemeι ≫ e.hom) := inferInstance
  have hKerCompIso : Scheme.Hom.ker (C.subschemeι ≫ e.hom) = C.comap e.inv := by
    rw [← pushforward_ideal_eq_ker2]
    exact pushforwardIdeal_iso e C
  rw [pushforward_ideal_eq_ker2, pushforward_ideal_eq_ker2, ← Category.assoc,
    ker_comp_eq_ker_subscheme_comp2 (C.subschemeι ≫ e.hom) f, hKerCompIso]

theorem center_normalCrossings_with_kernel {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : CenterLiftsNormalCrossings.{u}) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (ht : t < s.length) :
    CenterHasNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) := by
  have ht' : t < s.toBlowupSequence2.length := ht
  have hSmooth31 : AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structureMap
  have hci : AlgebraicGeometry.IsClosedImmersion
      (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) :=
    isClosedImmersion_restrictedEmbedding T j hj I₀ E₀ s hres hno hpr U₀ hU t
  obtain ⟨e, he⟩ :
      ∃ e : _ ≅ (Scheme.Hom.ker
          (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subscheme,
        e.hom ≫ (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι =
          restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t :=
    ⟨(kerSubschemeIso (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).symm,
      ker_subscheme_iso_inv_comp (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)⟩
  have hcomp : e.inv ≫ restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t =
      (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
    calc e.inv ≫ restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t
        = e.inv ≫ (e.hom ≫
            (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι) := by
          rw [he]
      _ = (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι := by
          rw [Iso.inv_hom_id_assoc]
  have hLiftedSnc : IsSimpleNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t) ::
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) := by
    have h1 := simple_normal_crossings_move_to_front (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) j hinv.hIdx9 hinv.boundaryCondition
    rwa [move_to_front_eq_cons_erase_idx _ _ hinv.hIdx9, hinv.boundaryEntryEq] at h1
  have hCompositeProp : CenterHasNormalCrossings
      (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j)) := by
    rw [restrictedEmbedding_comp_structureMap T j hj I₀ E₀ s hres hno hpr U₀ t]
    exact center_normal_crossings_of_drop_trivial_eq _ _ _ _ hinv.boundaryMapEq.symm
      (restricted_center_normal_crossings T j hj I₀ E₀ s U₀ hV t ht')
  have hq : e.inv ≫ (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      = (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t := by
    rw [← Category.assoc, hcomp]
  have hBoundaryMapEq : List.map (fun D => D.comap e.inv)
        (List.map (fun D => D.comap (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t))
          (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j))
      = List.map (fun D => D.comap
          (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
          (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro D _
    simp only [Function.comp_apply]
    rw [← Scheme.IdealSheafData.comap_comp, hcomp]
  have hCenterNc : CenterHasNormalCrossings
      ((Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      (((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι).comap e.inv)
      (List.map (fun D => D.comap
          (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι)
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j)) := by
    have h2 := boundaryCompatibility_comap_iso
      (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) e.symm
      ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t))
        (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j)) hCompositeProp
    rw [← hq, ← hBoundaryMapEq]
    exact h2
  have hLiftStep := hlift T.base ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj t)
      (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t))
      (((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t).eraseIdx j) hLiftedSnc
      (((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι).comap e.inv) hCenterNc
  have hKerIso := pushforward_ideal_iso_comp e
      (Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ t)).subschemeι
      ((s.toBlowupSequence2.center t).comap (stageOpen T j hj I₀ E₀ s U₀ t).ι)
  rw [he] at hKerIso
  rw [← hKerIso, ← ambient_center_eq_restricted_pushforward T j hj I₀ E₀ s hres hno hpr U₀ hU hm
    hsupp t ht'] at hLiftStep
  exact hLiftStep

theorem center_normalCrossings_boundary {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hlift : CenterLiftsNormalCrossings.{u}) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3)
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (ht : t < s.length) :
    CenterHasNormalCrossings (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t) := by
  refine center_crossings_of_move_to_front _ _ _ j hinv.hIdx9 ?_
  rw [move_to_front_eq_cons_erase_idx _ j hinv.hIdx9, hinv.boundaryEntryEq]
  exact center_normalCrossings_with_kernel hinv hlift hm hV hU hsupp ht

theorem controlledDeriv_exceptional_factor
    {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (hlift : CenterLiftsNormalCrossings.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      exceptionalIdeal ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t) := by
  by_cases hlm : l < T.mult
  · have hNoetherianNext : AlgebraicGeometry.IsNoetherian
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      liftBoundary_obj_noetherian hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
    have hSmooth31 : AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
      hinv.smooth_structureMap
    have hLenLe5 : t ≤ s.length := le_of_lt ht
    have hPowLe68 : controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t ^ (T.mult - l) :=
      controlledIteratedDeriv_pow_le hres hno T j hj I₀ E₀ s hpr hPowerBound22 l hlm t hLenLe5
        hinv.exceptional_factor_of_invariant (hinv.existsStepIdeal l hl)
    have hcs := order_locus_subset_of_pow_le T.base
      (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t) l T.mult hlm hPowLe68
    have hsub := center_support_subset_orderLocus2 hinv hPowerBound22 hm hV hU hsupp ht
    have hle : controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
      le_center_pow_of_order_locus (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
        (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t)
        (center_normalCrossings_boundary hinv hlift hm hV hU hsupp ht) (T.mult - l)
        (fun x hx => hcs (hsub hx))
    have hlen : t < (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).length := by
      rw [lift_boundary_resolution_length hres hno T j hj I₀ E₀ s hpr]
      exact ht
    obtain ⟨B, hB, -⟩ := blowup_exists_unique_pow_quotient
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
      (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) (T.mult - l)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).stepSpec t hlen) hle
    exact ⟨B, hB⟩
  · refine ⟨(controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, pow_zero, one_mul]

theorem controlledIteratedDerivIdeal_le_center_pow {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : ResolutionProblem.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents}
    {U₀ : (s.toBlowupSequence2.obj2 0).Opens} {t : ℕ}
    (hinv : OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ t)
    (hPowerBound22 : IteratedIdealPowerBound T.base T.structureMap2 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictedBoundaryProblem T j hj I₀ E₀).Valid3) (hlift : CenterLiftsNormalCrossings.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toBlowupSequence2.obj2 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toBlowupSequence2.obj2 0))) ⊆
      (U₀ : Set ↥(s.toBlowupSequence2.obj2 0)))
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
      (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  have hSmooth31 : AlgebraicGeometry.Smooth (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t) :=
    hinv.smooth_structureMap
  refine le_center_pow_of_order_locus (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).center t)
    (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
    ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ t)
    (center_normalCrossings_boundary hinv hlift hm hV hU hsupp ht) (T.mult - l) ?_
  by_cases hlm : l < T.mult
  · have hLenLe5 : t ≤ s.length := le_of_lt ht
    have hPowLe68 : controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t ^ (T.mult - l) :=
      controlledIteratedDeriv_pow_le hres hno T j hj I₀ E₀ s hpr hPowerBound22 l hlm t hLenLe5
        hinv.exceptional_factor_of_invariant (hinv.existsStepIdeal l hl)
    have hcs := order_locus_subset_of_pow_le T.base
      (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr t)
      (controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr l t)
      ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult t) l T.mult hlm hPowLe68
    have hsub := center_support_subset_orderLocus2 hinv hPowerBound22 hm hV hU hsupp ht
    exact fun x hx => hcs (hsub hx)
  · have h0 : T.mult - l = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hlm)
    rw [h0, order_locus_zero]
    exact Set.subset_univ _

end OpenBoundaryStageInvariant

theorem open_boundary_stage_invariant_zero (hres : BlowupRestrictionProperty.{u})
    (hno : BlowupPreservesNoetherian.{u}) (T : ResolutionProblem.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structureMap2]
    [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (restrictedBoundaryProblem T j hj I₀ E₀).Resolution3)
    (hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersAvoidComponents)
    (U₀ : (s.toBlowupSequence2.obj2 0).Opens)
    (hSnc4 : IsSimpleNormalCrossings T.structureMap2 E₀) (hIndexLt7 : j < E₀.length)
    (hGetEq : E₀[j]'hIndexLt7 = Scheme.Hom.ker (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : dropTrivial (List.map
          (fun D => D.comap (restrictedStageEmbedding T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
        dropTrivial (List.map (fun D => D.comap U₀.ι) (s.boundary 0))) :
    OpenBoundaryStageInvariant hres hno T j hj I₀ E₀ s hpr U₀ 0 := by
  have hSmoothStruct : AlgebraicGeometry.Smooth T.structureMap2 := inferInstance
  have hLocFinType : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := inferInstance
  have hps : liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr 0 = T.structureMap2 :=
    liftedStageStructureMap_zero hres hno T j hj I₀ E₀ s hpr
  have hBoundaryZero : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ 0 = E₀ :=
    liftBoundary_boundaryList_zero hres hno T j hj I₀ E₀ s hpr
  have hidx : j < ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).boundaryList2 E₀ 0).length := by
    rw [hBoundaryZero]; exact hIndexLt7
  have hIterDerivZero : iteratedDerivIdealSheaf T.base T.structureMap2 0 I₀ = I₀ := by
    have h1 := penultimateIdeal_eq_iterate T.base T.structureMap2 I₀ 1
    have h2 := penultimateIdeal_one T.base T.structureMap2 I₀
    rw [h1, Nat.sub_self] at h2
    exact h2
  have hControlledZero : (liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult 0 = I₀ := by
    have e1 := controlledIteratedDerivIdeal_zero_order hres hno T j hj I₀ E₀ s hpr 0
    have e2 := controlledIteratedDerivIdeal_zero_stage hres hno T j hj I₀ E₀ s hpr 0
    rw [e2, hIterDerivZero] at e1
    exact e1.symm
  refine
    { existsStepIdeal := ?_
      hIdx9 := hidx
      derivBound3 := ?_
      boundaryMapEq := ?_
      boundaryCondition := ?_
      boundaryEntryEq := ?_
      smooth_structureMap := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro hCond n _
    have hBasePullback := @iteratedDerivIdealSheaf_congr T.base _ _
      (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr 0) T.structureMap2 hCond hLocFinType hps n I₀
    have key : iteratedDerivIdealSheaf T.base (liftedStageStructureMap hres hno T j hj I₀ E₀ s hpr 0) n
        ((liftBoundaryResolution hres hno T j hj I₀ E₀ s hpr).controlledIdeal I₀ T.mult 0) =
        controlledIteratedDerivIdeal hres hno T j hj I₀ E₀ s hpr n 0 := by
      rw [hControlledZero]
      exact hBasePullback.trans (controlledIteratedDerivIdeal_zero_stage hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_trans (le_of_eq key) (le_iSup_of_le n (le_iSup_of_le le_rfl (le_of_eq ?_)))
    simp only [Nat.sub_self, iterated_relative_deriv_sheaf_zero]
  · rw [hBoundaryZero]
    exact hcmp
  · rw [hps, hBoundaryZero]
    exact hSnc4
  · revert hidx
    rw [hBoundaryZero]
    intro h
    exact hGetEq
  · rw [hps]
    exact hSmoothStruct

end BoundaryStepCompatibility

end SchemeGeometry

end
