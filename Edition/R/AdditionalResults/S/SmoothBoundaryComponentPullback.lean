/- Reading edition
Combines smooth pullback of order loci with transfer of standardness across equivalent
boundaries to identify boundary component ideals when the relevant boundary prefixes
agree.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryRestrictionUnderSmoothBaseChange
import R.AdditionalResults.B.BoundaryResolutionByDimensionDescent
import R.AdditionalResults.L.LiftingBoundaryResolutions
import R.AdditionalResults.B.BlowupSequenceClosedImmersionPushforward
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.R.ResolutionDimensionAndBoundaryEquivalence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace BoundaryStepCompatibility

theorem smooth_snd_of_is_pullback (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X)
    (ψ : S' ⟶ S) (hpb : IsPullback σ' ψ φ σ) (hφ : AlgebraicGeometry.Smooth φ) :
    AlgebraicGeometry.Smooth ψ :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hpb hφ

theorem comap_ne_top_of_surjective4 (X Y : Scheme.{u}) (h : Y ⟶ X)
    [AlgebraicGeometry.Surjective h] (Z : X.IdealSheafData) (hDataZ : Z ≠ ⊤) : Z.comap h ≠ ⊤ := by
  intro hc
  have hsupp : ((Z.comap h).support : Set Y) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty (Z.comap h)).1 hc
  have hSupportNonempty : ((Z.support : Set X)).Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun he =>
      hDataZ ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty Z).2 he)
  obtain ⟨x, hx⟩ := hSupportNonempty
  obtain ⟨y, rfl⟩ := AlgebraicGeometry.Surjective.surj (f := h) x
  have hy0 : y ∉ ((Z.comap h).support : Set Y) := by
    rw [hsupp]
    simp
  have hy : SchemeGeometry.stalkIdeal (Z.comap h) y = ⊤ := by
    by_contra hcon
    exact hy0 ((SchemeGeometry.mem_support_iff_stalk_ne_top _ _).2 hcon)
  rw [SchemeGeometry.stalk_ideal_comap] at hy
  have hStalkIdealNeTop : SchemeGeometry.stalkIdeal Z (h.base y) ≠ ⊤ :=
    (SchemeGeometry.mem_support_iff_stalk_ne_top _ _).1 hx
  have hle := IsLocalRing.le_maximalIdeal hStalkIdealNeTop
  have hsub := (Ideal.map_mono (f := (h.stalkMap y).hom) hle).trans
    (IsLocalRing.map_maximalIdeal_le (h.stalkMap y).hom)
  rw [hy] at hsub
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hsub)

theorem order_locus_comap_of_smooth (T : ResolutionProblem.{u}) (hV : T.Valid3) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (_hq : h ≫ T.structureMap2 = q) (m : ℕ) :
    orderLocus (T.ideal.comap h) m = ⇑h ⁻¹' orderLocus T.ideal m := by
  have : CharZero T.base := hV.charZero
  have : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  exact SchemeGeometry.order_locus_comap_smooth T.base T.structureMap2 h T.ideal m

private theorem with_boundary_twice (T : ResolutionProblem.{u})
    (E F : List T.scheme.IdealSheafData) :
    (T.withBoundary E).withBoundary F = T.withBoundary F := rfl

private theorem standard_of_equiv_boundary_standard (S : ResolutionProblem.{u})
    (E : List S.scheme.IdealSheafData) (hBoundaryEquiv : ResolutionProblem.BoundaryEquiv S.boundary E)
    (hV : (S.withBoundary E).Valid3) : S.Valid3 := by
  have h1 : ((S.withBoundary E).withBoundary S.boundary).Valid3 :=
    ResolutionProblem.standard_under_boundary_equiv _ _ hV hBoundaryEquiv.symm
  rw [with_boundary_twice, ResolutionProblem.with_boundary_self] at h1
  exact h1

theorem pullback_standard_of_boundary_equiv :
    ∀ (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').Valid3 → (T.pullbackAlong Y q h).Valid3 := by
  intro T Y q h E' hBoundaryEquiv hV
  exact standard_of_equiv_boundary_standard (T.pullbackAlong Y q h) E' hBoundaryEquiv hV

theorem component_comap_of_standard_transfer
    {hres : BlowupRestrictionProperty.{u}} {hno : BlowupPreservesNoetherian.{u}}
    (hAlgorithm : BoundaryLiftCompatibility hres hno)
    (hStandardTransfer : ∀ (T : ResolutionProblem.{u}) (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base))
      (h : Y ⟶ T.scheme) (E' : List Y.IdealSheafData),
      ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
        ((T.pullbackAlong Y q h).withBoundary E').Valid3 → (T.pullbackAlong Y q h).Valid3) :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
        ∀ (E' : List Y.IdealSheafData),
          ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
              boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 =
                (boundaryComponentIdeal T j hj).comap h := by
  intro T hV Y q h hh hq E' hBoundaryEquiv j hj hIndexLt7 hDivisor hV'
  have : AlgebraicGeometry.Smooth h := hh
  have hj' : j < (T.pullbackAlong Y q h).boundary.length := by
    simpa [ResolutionProblem.pullback_along_boundary] using hj
  have hPullbackStandard : (T.pullbackAlong Y q h).Valid3 := hStandardTransfer T Y q h E' hBoundaryEquiv hV'
  rw [boundary_ideal_eq_of_take_eq T j Y q h E' hIndexLt7 hj' hDivisor]
  exact hAlgorithm.morphismCompatibility T hV Y q h hq hPullbackStandard j hj hj'

theorem boundary_component_comap_of_prefix_eq {hres : BlowupRestrictionProperty.{u}}
    {hno : BlowupPreservesNoetherian.{u}} (hAlgorithm : BoundaryLiftCompatibility hres hno) :
    ∀ (T : ResolutionProblem.{u}), T.Valid3 →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.structureMap2 = q →
        ∀ (E' : List Y.IdealSheafData),
          ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hIndexLt7 : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullbackAlong Y q h).boundary →
            ((T.pullbackAlong Y q h).withBoundary E').Valid3 →
              boundaryComponentIdeal ((T.pullbackAlong Y q h).withBoundary E') j hIndexLt7 =
                (boundaryComponentIdeal T j hj).comap h :=
  component_comap_of_standard_transfer hAlgorithm
    pullback_standard_of_boundary_equiv

end BoundaryStepCompatibility

end SchemeGeometry
