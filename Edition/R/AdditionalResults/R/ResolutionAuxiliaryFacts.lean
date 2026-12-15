/- Reading edition
Collects auxiliary facts used by the resolution argument, including the blowup lift
agreement and penultimate transform statements, ideal containment for smooth centers, and
the fact that stage centers map into the original order locus.
-/

import Mathlib
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.I.IteratedDerivativeIdealPowerBounds
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.B.BlowupSequencePullbackLength
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BlowupOrderLocusContainment
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.B.BlowupLiftAgreementByAffineDescent
import R.AdditionalResults.P.PenultimateIdealTransformsAlongBlowups
import R.AdditionalResults.S.SmoothCenterRadicalProof
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace ResolutionAuxiliaryFacts

theorem blowup_lift_agreement_holds : BlowupLiftAgreement.{u} := blowup_lift_agreement

theorem le_smooth_center_of_support_subset2 : ∀ (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData),
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
    ∀ J : X.IdealSheafData,
      (((Z.support : Set ↥X)) ⊆ ((J.support : Set ↥X))) → J ≤ Z :=
  smooth_center_radical_holds

theorem marked_stages_locally_noetherian : ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (s : T.Resolution3) (i : ℕ),
    i ≤ s.length → AlgebraicGeometry.IsLocallyNoetherian (s.obj2 i) := by
  intro T hT s i hi
  have : AlgebraicGeometry.IsNoetherian (s.obj2 i) :=
    MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hT s i hi
  infer_instance

theorem iterated_power_bound_comap_smooth : ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
    ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2]
      [AlgebraicGeometry.LocallyOfFiniteType q],
    IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult →
    IteratedIdealPowerBound T.base q (T.ideal.comap h) T.mult := by
  intro T hT Y q f _ hq _ _ hMorphProp
  subst hq
  have : AlgebraicGeometry.Smooth T.structureMap2 := hT.smooth
  refine iteratedIdealPowerBound_of_pow_le T.base (f ≫ T.structureMap2) ?_
  intro i hi
  rw [iterated_deriv_ideal_sheaf_smooth_comap T.base T.structureMap2 f i T.ideal,
    ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
  exact Scheme.IdealSheafData.comap_mono f (IteratedIdealPowerBound.iterated_deriv_ideal_sheaf_pow_le T.base T.structureMap2 hMorphProp hi)

theorem penultimate_transform_bound_holds : PenultimateIdealTransformBound.{u} := by
  intro k _ _ X X₁ p _ _ π Z E hESnc hπ _ _ _ A μ hμ hA A₁ hA₁
  have hct : A₁ = exceptionalPowerQuotient π Z A μ hπ hA :=
    eq_exceptional_power_quotient π Z A μ hπ hA A₁ hA₁
  have key := iterated_deriv_blowup_bound k p π Z E hESnc hπ A μ hA
    (μ - 1) (Nat.sub_le μ 1)
  have hsub : μ - (μ - 1) = 1 := by omega
  rw [hsub, pow_one] at key
  simp only [penultimateIdeal_eq_iterate]
  rw [hct]
  exact key

theorem penultimate_transform_existence_holds : PenultimateIdealTransformExistence.{u} :=
  penultimate_existence_of_step_bound penultimate_transform_bound_holds

theorem stage_orderLocus_maps_to_orderLocus :
    ∀ (T : ResolutionProblem.{u}) (s : T.Resolution3) (i : ℕ), i ≤ s.length → ∀ x : ↥(s.obj2 i),
      x ∈ orderLocus (s.ideal i) T.mult →
      (s.structureMap2 i).base x ∈ orderLocus T.ideal T.mult := by
  intro T s i
  induction i with
  | zero =>
      intro _ x hx
      rw [s.boundary5, orderLocus_comap_iso] at hx
      rw [BlowupSequence2.stage_map_zero]
      exact hx
  | succ n ih =>
      intro hn x hx
      have hn' : n < s.length := hn
      have h1 : (s.stepMap2 n).base x ∈ orderLocus (s.ideal n) T.mult :=
        BlowupOrderLocus.transform_orderLocus_subset_preimage (s.stepMap2 n) (s.center n)
          (s.step_center_spec n hn') (s.ideal n) (s.ideal (n + 1)) T.mult
          (s.idealStep n hn') (s.stepValid n hn') hx
      have h2 := ih (le_of_lt hn') _ h1
      rw [MarkedBlowupSequence.proj_succ_base_apply]
      exact h2

theorem center_support_maps_to_orderLocus : ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (s : T.Resolution3) (i : ℕ),
    i < s.length → ∀ x : ↥(s.obj2 i),
      x ∈ (((s.center i).support : Set ↥(s.obj2 i))) →
      (s.structureMap2 i).base x ∈ orderLocus T.ideal T.mult := by
  intro T hT s i hi x hx
  exact stage_orderLocus_maps_to_orderLocus T s i (le_of_lt hi) x (s.stepValid i hi hx)

theorem is_sequence_pullback : ∀ (X' X : Scheme.{u}) (φ : X' ⟶ X) (s' : BlowupSequence2 X')
    (s : BlowupSequence2 X), isPullbackAfterOmittingEmptyCenters φ s' s →
    (∀ i : ℕ, i < s.length → (((s.center i).support : Set ↥(s.obj2 i))).Nonempty) →
    (∀ i : ℕ, i < s.length → ∀ x ∈ (((s.center i).support : Set ↥(s.obj2 i))),
      (s.structureMap2 i).base x ∈ Set.range φ.base) →
    IsSequencePullback φ s' s := by
  intro X' X φ s' s hpb hPremise hCond
  exact hpb.is_sequence_pullback (pulled_center_support_nonempty φ s hPremise hCond)

end ResolutionAuxiliaryFacts

end SchemeGeometry

end
