/- Reading edition
Uses preservation of standard resolution problems under smooth pullback and induction on
codimension to establish pushforward compatibility for sequences produced by a valid
inductive builder.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.B.BlowupRestrictionToClosedSubschemes
import R.AdditionalResults.L.LocallyCoordinateClosedEmbeddings
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.E.EmptyBoundaryOnSmoothSchemes
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.F.FlatPullbackOfBlowupSequences
import R.AdditionalResults.F.FlatDescentOfBlowupSequenceIsos
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.S.StandardnessUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.S.SmoothClosedSubschemeOrderAndDimension
import R.AdditionalResults.C.ClosedImmersionDivisorChartReduction
import R.AdditionalResults.C.ClosedImmersionChartSubscheme
import R.AdditionalResults.C.ClosedImmersionCoordinateCovers
import R.AdditionalResults.C.CoordinateCoverGeometryAndIdeals
import R.AdditionalResults.Z.ZeroStrictTransformAndIsoPushforward
import R.AdditionalResults.P.PushforwardSequenceComposition
import R.AdditionalResults.F.FlatPullbackOfSequencePushforward
import R.AdditionalResults.B.BlowupSequencePushforwardUniqueness
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.B.BlowupSequencePushforwardIsomorphisms
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.I.InductiveBuilderPrincipalization
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.B.BlowupSequenceIsoInvariance
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

def StandardStableUnderSmoothPullback : Prop :=
  ∀ (T : ResolutionProblem.{u}), T.Valid3 → ∀ (Y : Scheme.{u})
      (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.QuasiCompact q],
      h ≫ T.structureMap2 = q → (T.pullbackAlong Y q h).Valid3

theorem standard_stable_under_smooth_pullback : StandardStableUnderSmoothPullback.{u} := by
  intro T hV Y q h hs hqc hq
  have := hs
  have := hqc
  exact ResolutionProblem.pullback_isStandard_of_smooth T hV Y q h hq

private theorem iterate_node_eq_of_dim_le (builder : InductiveBuilder.{u}) (k : Type u) [Field k]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (N : ℕ) (h : schemeDimNat X ≤ N) :
    (builder.iterateSucc N).nodeData (initialProblem k X p I E) = builder.builtSequence k X p I E :=
  builder.iterateSucc_nodeData_eq_at_dim (initialProblem k X p I E) h

private theorem wrapped_sequence_iso_self {X : Scheme.{u}} (s : BlowupSequence2 X) :
    (BlowupSequenceData.ofBlowupSequence s).toBlowupSequence.IsSequenceIso s := by
  refine ⟨rfl, fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · exact Category.id_comp _
  · intro i hi
    simp only [BlowupSequenceData.toBlowupSequence_stepMap, BlowupSequenceData.ofBlowupSequence_map, Iso.refl_hom]
    exact (Category.id_comp (s.stepMap2 i)).trans (Category.comp_id (s.stepMap2 i)).symm
  · intro i hi
    exact Scheme.IdealSheafData.comap_id _

private theorem sequence_pushforward_congr {S X : Scheme.{u}} {f g : S ⟶ X}
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : f = g) {sourceSeq : BlowupSequence2 S} {targetSequence : BlowupSequence2 X}
    (hp : IsSequencePushforward f sourceSeq targetSequence) : IsSequencePushforward g sourceSeq targetSequence := by
  subst h
  exact hp

private theorem locally_noetherian_model_of_le {X : Scheme.{u}} (s : BlowupSequence2 X)
    [AlgebraicGeometry.IsNoetherian X] (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsLocallyNoetherian (s.obj2 i) := by
  have := noetherian_model_over s i hi
  infer_instance

private theorem kernel_avoids_components_of_pos_codim {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (τ : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion τ] [AlgebraicGeometry.IsNoetherian X'] {c : ℕ}
    (hc : 1 ≤ c) (hLocalForm : IsLocallyCoordinateSubspace p τ c) :
    SupportContainsNoComponent (Scheme.Hom.ker τ) := by
  refine no_component_of_local_coordinate_ideals p (Scheme.Hom.ker τ)
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents ?_
  intro y hy
  have hsupp := Scheme.Hom.support_ker τ
  have hy' : y ∈ closure (Set.range (⇑τ)) := by
    rw [← hsupp]
    exact hy
  have hRangeClosed : IsClosed (Set.range (⇑τ)) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding τ).isClosed_range
  rw [hRangeClosed.closure_eq] at hy'
  obtain ⟨x, rfl⟩ := hy'
  obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := hLocalForm x
  exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩

namespace ClosedImmersionChart

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem is_noetherian_cover_scheme [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.IsNoetherian C.hValid5.coverScheme :=
  noetherian_of_finite_type (C.proj ≫ p)

instance instNoetherianCoverScheme [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.IsNoetherian C.hValid5.coverScheme :=
  is_noetherian_cover_scheme C

theorem is_noetherian_coordinate_subscheme [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.IsNoetherian C.hValid5.coverCoordinateIdeal.subscheme := by
  have := is_noetherian_cover_scheme C
  exact noetherian_of_finite_type C.hValid5.coverCoordinateIdeal.subschemeι

instance instNoetherianCoordinateSubscheme [AlgebraicGeometry.LocallyOfFiniteType p]
    (C : ClosedImmersionChart p τ I c) :
    AlgebraicGeometry.IsNoetherian C.hValid5.coverCoordinateIdeal.subscheme :=
  is_noetherian_coordinate_subscheme C

end ClosedImmersionChart

private def PushforwardAtCodimension (builder : InductiveBuilder.{u}) (c : ℕ) : Prop :=
  ∀ (k : Type u) [Field k], CharZero k → ∀ (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (p' : X' ⟶ Spec (CommRingCat.of k)) (j : X ⟶ X')
    [AlgebraicGeometry.IsClosedImmersion j],
    AlgebraicGeometry.Smooth p → AlgebraicGeometry.LocallyOfFiniteType p →
    AlgebraicGeometry.QuasiCompact p → AlgebraicGeometry.Smooth p' →
    AlgebraicGeometry.LocallyOfFiniteType p' → AlgebraicGeometry.QuasiCompact p' →
    j ≫ p' = p → 1 ≤ c → IsLocallyCoordinateSubspace p' j c →
    ∀ I : X.IdealSheafData, SupportContainsNoComponent I → SupportContainsNoComponent (pushforwardIdeal j I) →
      IsSequencePushforward j (builder.builtSequence k X p I []).toBlowupSequence2
        (builder.builtSequence k X' p' (pushforwardIdeal j I) []).toBlowupSequence2

private theorem pushforward_at_all_codimensions (builder : InductiveBuilder.{u}) (hB : builder.IsValid)
    (hStableSmooth : StandardStableUnderSmoothPullback.{u}) : ∀ c : ℕ, PushforwardAtCodimension builder c := by
  intro c
  induction c with
  | zero =>
      intro k _ _ X X' p p' j _ _ _ _ _ _ _ _ hc
      exact absurd hc (by omega)
  | succ c' ih =>
      intro k _ hcz X X' p p' j hji hJProp hft hqc hStep hRenameEq hCompQuasiCompact hjLtLength hc hLocalForm I hI hSmulIm
      have := hcz
      have := hJProp
      have := hft
      have := hqc
      have := hStep
      have := hRenameEq
      have := hCompQuasiCompact
      have hNX : AlgebraicGeometry.IsNoetherian X := noetherian_of_finite_type p
      have hXPrimeNoetherian : AlgebraicGeometry.IsNoetherian X' := noetherian_of_finite_type p'
      have hStandardX : (initialProblem k X p I []).Valid3 :=
        initialProblem_isStandard k X p I hI [] (simple_normal_crossings_nil_of_smooth p)
      have hStandardPushed : (initialProblem k X' p' (pushforwardIdeal j I) []).Valid3 :=
        initialProblem_isStandard k X' p' (pushforwardIdeal j I) hSmulIm [] (simple_normal_crossings_nil_of_smooth p')
      rcases isEmpty_or_nonempty ↥X with hXe | hXNeZero
      · have := hXe
        have hSubschemeEmpty : IsEmpty ↥I.subscheme := Function.isEmpty (fun y => I.subschemeι y)
        have hPushforwardTop : pushforwardIdeal j I = ⊤ := by
          rw [Scheme.IdealSheafData.eq_top_iff_support_empty, pushforwardIdeal_eq_ker j I,
            Scheme.Hom.support_ker (I.subschemeι ≫ j), Set.range_eq_empty, closure_empty]
        have hOrderLocusEmpty : orderLocus I 1 = (∅ : Set ↥X) := Set.eq_empty_of_isEmpty _
        have hPushforwardOrderLocusEmpty : orderLocus (pushforwardIdeal j I) 1 = (∅ : Set ↥X') := by
          rw [hPushforwardTop]
          exact order_locus_top_of_pos 1 le_rfl
        have hspec := builder.iterateSucc_data_certified hB (schemeDimNat X + schemeDimNat X')
        have h1 := hspec.invariance (initialProblem k X p I []) hStandardX
          (show schemeDimNat X ≤ schemeDimNat X + schemeDimNat X' by omega) hOrderLocusEmpty
        have h2 := hspec.invariance
          (initialProblem k X' p' (pushforwardIdeal j I) []) hStandardPushed
          (show schemeDimNat X' ≤ schemeDimNat X + schemeDimNat X' by omega) hPushforwardOrderLocusEmpty
        rw [iterate_node_eq_of_dim_le builder k X p I [] (schemeDimNat X + schemeDimNat X')
          (show schemeDimNat X ≤ schemeDimNat X + schemeDimNat X' by omega)] at h1
        rw [iterate_node_eq_of_dim_le builder k X' p' (pushforwardIdeal j I) [] (schemeDimNat X + schemeDimNat X')
          (show schemeDimNat X' ≤ schemeDimNat X + schemeDimNat X' by omega)] at h2
        exact IsSequencePushforward.of_length_zero2 j _ _ h1 h2
      · have hch : HasLocalJacobianCharts p' := by
          intro y
          obtain ⟨U, mm, hyU, hAffine, hChart⟩ := exists_affine_jacobian_chart p' y
          exact ⟨U, hyU, mm, hChart⟩
        obtain ⟨C⟩ := nonempty_closed_immersion_chart p' j I (c' + 1) hc hLocalForm hch
        have hNoetherianCover : AlgebraicGeometry.IsNoetherian C.hValid5.coverScheme :=
          ClosedImmersionChart.is_noetherian_cover_scheme C
        have hNoetherianSubscheme : AlgebraicGeometry.IsNoetherian C.hValid5.coverCoordinateIdeal.subscheme :=
          ClosedImmersionChart.is_noetherian_coordinate_subscheme C
        have hAmbientNoetherian : TopologicalSpace.NoetherianSpace ↥C.hValid5.coverScheme := inferInstance
        have hChartNoetherian : TopologicalSpace.NoetherianSpace ↥C.subscheme2 := inferInstance
        have hChartSmooth : AlgebraicGeometry.Smooth C.subschemeStructure := C.subscheme_smooth
        have hSmoothProj : AlgebraicGeometry.Smooth C.proj := by
          rw [C.proj_eq_recursive_proj]
          exact C.hValid5.smooth_cover_projection
        have hProjSurjective : AlgebraicGeometry.Surjective C.proj := C.surjective_proj2
        have hCoverSmooth2 : AlgebraicGeometry.Smooth C.pullbackProjection := C.smooth_pullback_projection
        have hCoverSurjective : AlgebraicGeometry.Surjective C.pullbackProjection := C.surjective_pullback_projection
        have hQuasiCompactSubscheme : AlgebraicGeometry.QuasiCompact C.subschemeStructure := inferInstance
        have hProjCompQuasiCompact : AlgebraicGeometry.QuasiCompact (C.proj ≫ p') := C.quasi_compact_proj_comp
        have hClosedImmersionSubscheme : AlgebraicGeometry.IsClosedImmersion C.hValid5.coverCoordinateIdeal.subschemeι :=
          inferInstance
        have hPullbackComm : C.pullbackProjection ≫ j = C.pullbackImmersion ≫ C.proj := C.pullback_square.w
        have hPullbackComm2 : C.pullbackProjection ≫ p = C.pullbackImmersion ≫ (C.proj ≫ p') := by
          rw [← hjLtLength, ← Category.assoc, hPullbackComm, Category.assoc]
        have hCoverCompQuasiCompact : AlgebraicGeometry.QuasiCompact (C.pullbackProjection ≫ p) := by
          rw [hPullbackComm2]
          infer_instance
        obtain ⟨x0⟩ := hXNeZero
        have hCoverNonempty : Nonempty ↥C.pullbackScheme := by
          obtain ⟨y, -⟩ := AlgebraicGeometry.Surjective.surj (f := C.pullbackProjection) x0
          exact ⟨y⟩
        have hChartNonempty : Nonempty ↥C.subscheme2 := by
          obtain ⟨y⟩ := hCoverNonempty
          exact ⟨C.divisorImmersion.base y⟩
        have hSubschemeDimLt : schemeDimNat C.subscheme2 < schemeDimNat C.hValid5.coverScheme :=
          C.subscheme_dim_lt
        obtain ⟨m, hm⟩ : ∃ m : ℕ, m = schemeDimNat X + schemeDimNat X'
            + schemeDimNat C.hValid5.coverScheme + schemeDimNat C.pullbackScheme
            + schemeDimNat C.subscheme2 := ⟨_, rfl⟩
        have hCompSmooth2 : AlgebraicGeometry.Smooth (j ≫ p') := by
          rw [hjLtLength]
          infer_instance
        have hKerSpec4 : SupportContainsNoComponent (Scheme.Hom.ker j) :=
          kernel_avoids_components_of_pos_codim p' j hc hLocalForm
        have horder : ∀ x : ↥X', orderAt (pushforwardIdeal j I) x ≤ 1 := by
          intro x
          exact order_map_le_one_of_smooth_closed p' j hKerSpec4 I x
        have hChartCompEq : C.divisorImmersion ≫ C.subschemeStructure = C.pullbackProjection ≫ p := by
          show C.divisorImmersion ≫ (C.hValid5.coverCoordinateIdeal.subschemeι ≫ C.proj ≫ p')
            = C.pullbackProjection ≫ p
          rw [C.divisor_immersion_comp_inclusion_assoc2 (C.proj ≫ p'), ← Category.assoc, ← hPullbackComm,
            Category.assoc, hjLtLength]
        have hProjComapEq : (pushforwardIdeal j I).comap C.proj
            = pushforwardIdeal C.hValid5.coverCoordinateIdeal.subschemeι C.divisorIdeal := by
          rw [← C.ambient_cover_ideal_eq_comap]
          exact C.ambient_cover_ideal_eq_pushforward
        have hDivisorIdealEq : C.divisorIdeal = pushforwardIdeal C.divisorImmersion (I.comap C.pullbackProjection) :=
          C.divisor_ideal_eq_pushforward
        have hStandardCover : (initialProblem k C.hValid5.coverScheme (C.proj ≫ p')
            ((pushforwardIdeal j I).comap C.proj) []).Valid3 :=
          @hStableSmooth (initialProblem k X' p' (pushforwardIdeal j I) []) hStandardPushed C.hValid5.coverScheme
            (C.proj ≫ p') C.proj hSmoothProj hProjCompQuasiCompact rfl
        have hStandardPullback : (initialProblem k C.pullbackScheme (C.pullbackProjection ≫ p)
            (I.comap C.pullbackProjection) []).Valid3 :=
          @hStableSmooth (initialProblem k X p I []) hStandardX C.pullbackScheme (C.pullbackProjection ≫ p)
            C.pullbackProjection hCoverSmooth2 hCoverCompQuasiCompact rfl
        have hCoverIdealSpec : SupportContainsNoComponent (I.comap C.pullbackProjection) := hStandardPullback.ideal_ne_zero
        have hChartIdealSpec : SupportContainsNoComponent C.divisorIdeal := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.divisorImmersion := C.divisorImmersion_iso_of_codim_one (by omega)
            have hinv : pushforwardIdeal C.divisorImmersion (I.comap C.pullbackProjection)
                = (I.comap C.pullbackProjection).comap (CategoryTheory.inv C.divisorImmersion) :=
              pushforward_ideal_eq_comap_inv C.divisorImmersion (I.comap C.pullbackProjection)
            have h2 : SupportContainsNoComponent
                ((I.comap C.pullbackProjection).comap (asIso C.divisorImmersion).symm.hom) :=
              support_avoids_components_comap_iso (asIso C.divisorImmersion).symm
                (I.comap C.pullbackProjection) hCoverIdealSpec
            rw [hDivisorIdealEq, hinv]
            exact h2
          · have hLocalPresentation : IsLocallyCoordinateSubspace C.subschemeStructure C.divisorImmersion c' :=
              C.divisorImmersion_codim_pred
            refine C.divisorIdeal_no_component ?_
            intro x
            obtain ⟨U, hxU, mm, ch, S, hcard, heq⟩ := hLocalPresentation x
            exact ⟨U, hxU, mm, ch, S, Finset.card_pos.mp (by omega), heq⟩
        have hStandardSubscheme : (initialProblem k C.subscheme2 C.subschemeStructure C.divisorIdeal []).Valid3 :=
          initialProblem_isStandard k C.subscheme2 C.subschemeStructure C.divisorIdeal hChartIdealSpec []
            (simple_normal_crossings_nil_of_smooth C.subschemeStructure)
        have hspec := builder.iterateSucc_data_certified hB (m + 1)
        have hSuccStep := builder.iterateSucc_positions_certified hB (m + 1)
        have hA : IsSequencePushforward C.divisorImmersion
            (builder.builtSequence k C.pullbackScheme (C.pullbackProjection ≫ p) (I.comap C.pullbackProjection) []).toBlowupSequence2
            (builder.builtSequence k C.subscheme2 C.subschemeStructure C.divisorIdeal []).toBlowupSequence2 := by
          rcases Nat.eq_zero_or_pos c' with hc0 | hc1
          · have hiso : IsIso C.divisorImmersion := C.divisorImmersion_iso_of_codim_one (by omega)
            have hChartMapSmooth : AlgebraicGeometry.Smooth C.divisorImmersion := inferInstance
            have hChartMapSurjective : AlgebraicGeometry.Surjective C.divisorImmersion := inferInstance
            have hcomap : C.divisorIdeal.comap C.divisorImmersion = I.comap C.pullbackProjection := by
              rw [hDivisorIdealEq]
              exact comap_pushforward_ideal_of_iso C.divisorImmersion (I.comap C.pullbackProjection)
            have hCoverData : (initialProblem k C.pullbackScheme (C.pullbackProjection ≫ p)
                (C.divisorIdeal.comap C.divisorImmersion) []).Valid3 := by
              rw [hcomap]
              exact hStandardPullback
            have hSeqPullbackDivisor : IsSequencePullback C.divisorImmersion
                ((builder.iterateSucc (m + 1)).nodeData (initialProblem k C.pullbackScheme
                  (C.pullbackProjection ≫ p) (C.divisorIdeal.comap C.divisorImmersion) [])).toBlowupSequence2
                ((builder.iterateSucc (m + 1)).nodeData (initialProblem k C.subscheme2
                  C.subschemeStructure C.divisorIdeal [])).toBlowupSequence2 :=
              @TowerCompatibility.surjective_smooth_pullback _ _ _ hspec
                (initialProblem k C.subscheme2 C.subschemeStructure C.divisorIdeal []) hStandardSubscheme
                (show schemeDimNat C.subscheme2 ≤ m + 1 by omega)
                C.pullbackScheme (C.pullbackProjection ≫ p) C.divisorImmersion hChartMapSmooth hChartMapSurjective hChartCompEq hCoverData
                (show schemeDimNat C.pullbackScheme ≤ m + 1 by omega)
            rw [hcomap] at hSeqPullbackDivisor
            rw [iterate_node_eq_of_dim_le builder k C.pullbackScheme (C.pullbackProjection ≫ p)
                (I.comap C.pullbackProjection) [] (m + 1) (by omega),
              iterate_node_eq_of_dim_le builder k C.subscheme2 C.subschemeStructure C.divisorIdeal []
                (m + 1) (by omega)] at hSeqPullbackDivisor
            exact IsSequencePushforward.of_pullback_iso C.divisorImmersion hSeqPullbackDivisor
          · have hLocalPresentation : IsLocallyCoordinateSubspace C.subschemeStructure C.divisorImmersion c' :=
              C.divisorImmersion_codim_pred
            rw [hDivisorIdealEq]
            exact ih k hcz C.pullbackScheme C.subscheme2 (C.pullbackProjection ≫ p) C.subschemeStructure
              C.divisorImmersion inferInstance inferInstance hCoverCompQuasiCompact hChartSmooth inferInstance hQuasiCompactSubscheme
              hChartCompEq hc1 hLocalPresentation (I.comap C.pullbackProjection) hCoverIdealSpec
              (by rw [← hDivisorIdealEq]; exact hChartIdealSpec)
        have hAmbientData : (initialProblem k C.hValid5.coverScheme (C.proj ≫ p')
            ((pushforwardIdeal j I).comap C.proj) []).OrderBoundedByMult := by
          rw [ResolutionProblem.order_bounded_by_mult_iff]
          intro x
          have h1 : orderAt ((pushforwardIdeal j I).comap C.proj) x ≤ 1 := by
            rw [order_at_comap_smooth k p' C.proj (pushforwardIdeal j I) x]
            exact horder (C.proj.base x)
          refine le_trans h1 (le_of_eq ?_)
          exact Nat.cast_one.symm
        have hCoordKer : IsSmoothEffectiveCartierDivisor (C.proj ≫ p')
            (Scheme.Hom.ker C.hValid5.coverCoordinateIdeal.subschemeι) := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact C.smooth_cartier_of_coordinate_dichotomy
        have hSubschemeCompat : IsSequencePushforward C.hValid5.coverCoordinateIdeal.subschemeι
            ((builder.iterate5 (m + 1)).nodeData (initialProblem k C.subscheme2 C.subschemeStructure
              C.divisorIdeal [])).toBlowupSequence2
            ((builder.iterateSucc (m + 1)).nodePositions2 (initialProblem k C.hValid5.coverScheme
              (C.proj ≫ p') ((pushforwardIdeal j I).comap C.proj) [])).toBlowupSequence2 :=
          @BoundedOrderTowerCompatibility.pushforward _ _ _ hSuccStep
            (initialProblem k C.hValid5.coverScheme (C.proj ≫ p')
              ((pushforwardIdeal j I).comap C.proj) []) hStandardCover
            (show schemeDimNat C.hValid5.coverScheme ≤ m + 1 by omega) hAmbientData rfl rfl
            C.subscheme2 C.subschemeStructure C.hValid5.coverCoordinateIdeal.subschemeι hClosedImmersionSubscheme rfl hCoordKer
            C.divisorIdeal hStandardSubscheme hSubschemeDimLt hProjComapEq
        rw [builder.iterate_succ2 m, iterate_node_eq_of_dim_le builder k C.subscheme2 C.subschemeStructure
          C.divisorIdeal [] m (by omega)] at hSubschemeCompat
        have hSuccCompat2 : ((builder.iterateSucc (m + 1)).nodeData (initialProblem k
            C.hValid5.coverScheme (C.proj ≫ p') ((pushforwardIdeal j I).comap C.proj) [])).IsSequenceIso
            ((builder.iterateSucc (m + 1)).nodePositions2 (initialProblem k C.hValid5.coverScheme
              (C.proj ≫ p') ((pushforwardIdeal j I).comap C.proj) [])).toBlowupSequence2 :=
          hspec.valuationCompatibility (initialProblem k C.hValid5.coverScheme (C.proj ≫ p')
            ((pushforwardIdeal j I).comap C.proj) []) hStandardCover
            (show schemeDimNat C.hValid5.coverScheme ≤ m + 1 by omega) rfl hAmbientData
        rw [iterate_node_eq_of_dim_le builder k C.hValid5.coverScheme (C.proj ≫ p')
          ((pushforwardIdeal j I).comap C.proj) [] (m + 1) (by omega)] at hSuccCompat2
        have hSubschemeEquiv := IsSequencePushforward.of_sequence_iso C.hValid5.coverCoordinateIdeal.subschemeι
          hSubschemeCompat (BlowupSequence2.IsSequenceIso.symm hSuccCompat2)
        have hChartLevels : ∀ i : ℕ, i ≤ (builder.builtSequence k C.subscheme2 C.subschemeStructure
            C.divisorIdeal []).toBlowupSequence2.length →
            AlgebraicGeometry.IsNoetherian ((builder.builtSequence k C.subscheme2 C.subschemeStructure
              C.divisorIdeal []).toBlowupSequence2.obj2 i) :=
          fun i hi => noetherian_model_over _ i hi
        have hAmbientLevels : ∀ i : ℕ, i ≤ (builder.builtSequence k C.hValid5.coverScheme (C.proj ≫ p')
            ((pushforwardIdeal j I).comap C.proj) []).toBlowupSequence2.length →
            AlgebraicGeometry.IsNoetherian ((builder.builtSequence k C.hValid5.coverScheme (C.proj ≫ p')
              ((pushforwardIdeal j I).comap C.proj) []).toBlowupSequence2.obj2 i) :=
          fun i hi => noetherian_model_over _ i hi
        have hcomp := IsSequencePushforward.comp C.divisorImmersion C.hValid5.coverCoordinateIdeal.subschemeι
          hChartLevels hAmbientLevels hA hSubschemeEquiv
        have hPushforwardPullback : IsSequencePushforward C.pullbackImmersion
            (builder.builtSequence k C.pullbackScheme (C.pullbackProjection ≫ p) (I.comap C.pullbackProjection) []).toBlowupSequence2
            (builder.builtSequence k C.hValid5.coverScheme (C.proj ≫ p')
              ((pushforwardIdeal j I).comap C.proj) []).toBlowupSequence2 :=
          sequence_pushforward_congr C.divisor_immersion_comp_inclusion hcomp
        have hres : BlowupRestrictionProperty.{u} := blowup_restriction_property
        have resCtx : DivisorSupportAvoidsComponents.{u} := divisor_support_avoids_components
        have hCentersAvoid := MarkedBlowupSequence.resolution_centers_avoid_components resCtx hStandardX
          (builder.builtSequence k X p I [])
        have hPushforwardData := pushforward_blowup_sequence_spec j
          (BlowupSequenceData.ofBlowupSequence (builder.builtSequence k X p I []).toBlowupSequence2) hres
          blowup_preserves_noetherian hCentersAvoid
        obtain ⟨u0, hSeqPushforward⟩ : ∃ u0 : BlowupSequence2 X',
            IsSequencePushforward j (builder.builtSequence k X p I []).toBlowupSequence2 u0 :=
          ⟨_, IsSequencePushforward.of_iso_left j (wrapped_sequence_iso_self _) hPushforwardData⟩
        have ht' : IsSequencePullback C.proj (u0.flatPullback C.proj) u0 :=
          is_sequence_pullback_flat_pullback u0 C.proj
        have hsS : IsSequencePullback C.pullbackProjection
            ((builder.iterateSucc (m + 1)).nodeData (initialProblem k C.pullbackScheme
              (C.pullbackProjection ≫ p) (I.comap C.pullbackProjection) [])).toBlowupSequence2
            ((builder.iterateSucc (m + 1)).nodeData (initialProblem k X p I [])).toBlowupSequence2 :=
          @TowerCompatibility.surjective_smooth_pullback _ _ _ hspec
            (initialProblem k X p I []) hStandardX (show schemeDimNat X ≤ m + 1 by omega)
            C.pullbackScheme (C.pullbackProjection ≫ p) C.pullbackProjection hCoverSmooth2 hCoverSurjective rfl hStandardPullback
            (show schemeDimNat C.pullbackScheme ≤ m + 1 by omega)
        rw [iterate_node_eq_of_dim_le builder k C.pullbackScheme (C.pullbackProjection ≫ p) (I.comap C.pullbackProjection) []
            (m + 1) (by omega),
          iterate_node_eq_of_dim_le builder k X p I [] (m + 1) (by omega)] at hsS
        have hSeqPullbackProj : IsSequencePullback C.proj
            ((builder.iterateSucc (m + 1)).nodeData (initialProblem k C.hValid5.coverScheme
              (C.proj ≫ p') ((pushforwardIdeal j I).comap C.proj) [])).toBlowupSequence2
            ((builder.iterateSucc (m + 1)).nodeData
              (initialProblem k X' p' (pushforwardIdeal j I) [])).toBlowupSequence2 :=
          @TowerCompatibility.surjective_smooth_pullback _ _ _ hspec
            (initialProblem k X' p' (pushforwardIdeal j I) []) hStandardPushed
            (show schemeDimNat X' ≤ m + 1 by omega) C.hValid5.coverScheme (C.proj ≫ p')
            C.proj hSmoothProj hProjSurjective rfl hStandardCover
            (show schemeDimNat C.hValid5.coverScheme ≤ m + 1 by omega)
        rw [iterate_node_eq_of_dim_le builder k C.hValid5.coverScheme (C.proj ≫ p')
            ((pushforwardIdeal j I).comap C.proj) [] (m + 1) (by omega),
          iterate_node_eq_of_dim_le builder k X' p' (pushforwardIdeal j I) [] (m + 1) (by omega)] at hSeqPullbackProj
        have hPushforwardCompat := IsSequencePushforward.isSequencePushforward_of_flat_pullback j C.pullbackImmersion C.proj C.pullbackProjection
          C.pullback_square.flip (builder.builtSequence k X p I []).toBlowupSequence2 u0
          (builder.builtSequence k C.pullbackScheme (C.pullbackProjection ≫ p) (I.comap C.pullbackProjection) []).toBlowupSequence2
          (u0.flatPullback C.proj)
          (fun i hi => locally_noetherian_model_of_le u0 i hi)
          (fun i hi => locally_noetherian_model_of_le (u0.flatPullback C.proj) i hi)
          hSeqPushforward hsS ht'
        have huniq := IsSequencePushforward.unique_up_to_sequence_iso C.pullbackImmersion hPushforwardCompat hPushforwardPullback
        have hdesc := IsSequencePullback.descend5 ht' hSeqPullbackProj huniq
        exact IsSequencePushforward.of_sequence_iso j hSeqPushforward hdesc

theorem pushforward_of_smooth_pullback (B : InductiveBuilder.{u}) (hB : B.IsValid)
    (hStableSmooth : StandardStableUnderSmoothPullback.{u}) : BuilderPushforwardCompatible.{u} B := by
  intro k instField instCharZero X X' p ism hFiniteType hBase p' hSmoothPrime hFiniteTypePrime hBasePrime j hClosedImmersion hjLtLength c hc hLocalForm I hI hSmulIm _ _
  exact pushforward_at_all_codimensions B hB hStableSmooth c k instCharZero X X' p p' j ism hFiniteType hBase hSmoothPrime hFiniteTypePrime hBasePrime hjLtLength hc hLocalForm I hI hSmulIm

theorem pushforward_of_valid_builder (B : InductiveBuilder.{u}) (hB : B.IsValid) :
    BuilderPushforwardCompatible.{u} B :=
  pushforward_of_smooth_pullback B hB standard_stable_under_smooth_pullback

end SchemeGeometry
