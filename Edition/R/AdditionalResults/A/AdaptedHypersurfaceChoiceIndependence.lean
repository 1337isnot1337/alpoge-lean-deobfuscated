/- Reading edition
Shows the algorithm output does not depend on the chosen adapted hypersurface, together
with étale pullback compatibility and the fact that ideals whose support contains a center
contain that center.
-/

import Mathlib
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.B.BlowupSequenceIsoFromCommonPullback
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

namespace HypersurfaceIndependence

private theorem tow_eq_of_heq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : X.IdealSheafData} {m₁ m₂ : ℕ}
    {E₁ E₂ : List X.IdealSheafData} (s₁ : MarkedBlowupSequence p I₁ m₁ E₁)
    (s₂ : MarkedBlowupSequence p I₂ m₂ E₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hE : E₁ = E₂)
    (h : HEq s₁ s₂) : s₁.toBlowupSequence2 = s₂.toBlowupSequence2 := by
  subst hI
  subst hm
  subst hE
  rw [eq_of_heq h]

theorem subscheme_comp_comap_eq {A B C : Scheme.{u}} (e : A ⟶ B) (J : B.IdealSheafData)
    (f g : B ⟶ C) (h : J.subschemeι ≫ f = J.subschemeι ≫ g) :
    (J.comap e).subschemeι ≫ (e ≫ f) = (J.comap e).subschemeι ≫ (e ≫ g) := by
  have : IsClosedImmersion (Limits.pullback.fst e J.subschemeι) := inferInstance
  have hComapKer : J.comap e = Scheme.Hom.ker (Limits.pullback.fst e J.subschemeι) := rfl
  have hc := Limits.pullback.condition (f := e) (g := J.subschemeι)
  have key : Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
      = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by
    calc Limits.pullback.fst e J.subschemeι ≫ (e ≫ f)
        = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ f := by rw [Category.assoc]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ f := by rw [hc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ f) := by rw [Category.assoc]
      _ = Limits.pullback.snd e J.subschemeι ≫ (J.subschemeι ≫ g) := by rw [h]
      _ = (Limits.pullback.snd e J.subschemeι ≫ J.subschemeι) ≫ g := by rw [Category.assoc]
      _ = (Limits.pullback.fst e J.subschemeι ≫ e) ≫ g := by rw [hc]
      _ = Limits.pullback.fst e J.subschemeι ≫ (e ≫ g) := by rw [Category.assoc]
  rw [hComapKer, ← ker_subscheme_iso_hom_comp (Limits.pullback.fst e J.subschemeι), Category.assoc,
    Category.assoc, key]

theorem le_center_of_center_support_subset (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u}) (T : ResolutionProblem.{u}) (s : T.Resolution3)
    (i : ℕ) (hi : i < s.length) (J : (s.obj2 i).IdealSheafData)
    (hIndexJ : (((s.center i).support : Set ↥(s.obj2 i))) ⊆ ((J.support : Set ↥(s.obj2 i)))) :
    J ≤ s.center i :=
  hSmoothEtale.centerCompat2 T.base (s.obj2 i) (s.structureMap2 i ≫ T.structureMap2) (s.center i)
    (s.smooth_component_union_center i hi) J hIndexJ

theorem etale_pullback_standard_and_sequence
    (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (P : ℕ → Prop) (hDownward : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : ResolutionAlgorithm.{u}) (hspec : BoundaryPrefixCompatibility P 0 A B)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2, T.DifferentialPowerCondition hft)
    (hlen : 0 < T.boundary.length)
    (V : Scheme.{u}) (q : V ⟶ Spec (CommRingCat.of T.base)) (ψ : V ⟶ T.scheme)
    (hψ : AlgebraicGeometry.Etale ψ) (hq : AlgebraicGeometry.QuasiCompact q)
    (hcomp : ψ ≫ T.structureMap2 = q)
    (hcov : orderLocus T.ideal T.mult ⊆ Set.range ψ.base) :
    (T.pullbackAlong V q ψ).Valid3 ∧
      IsSequencePullback ψ (A (T.pullbackAlong V q ψ)).toBlowupSequence2 (A T).toBlowupSequence2 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.structureMap2 := hV.valid6
  have : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  have : AlgebraicGeometry.Etale ψ := hψ
  have : AlgebraicGeometry.QuasiCompact q := hq
  have : AlgebraicGeometry.Smooth ψ := inferInstance
  have := hV.is_noetherian
  have : AlgebraicGeometry.IsLocallyNoetherian T.scheme := inferInstance
  have hValidPull : (T.pullbackAlong V q ψ).Valid3 := hSmoothEtale.pullbackCompat T hV V q ψ hcomp
  have hqLocallyOfFiniteType : AlgebraicGeometry.LocallyOfFiniteType q := hValidPull.locallyOfFiniteType
  have hTProp : T.OrderBoundedByMult := (T.order_bounded_by_mult_iff).2 hO
  have hP' : P (T.pullbackAlong V q ψ).dim := by
    refine hDownward _ _ ?_ hP
    exact hSmoothEtale.schemeDimNat_le_of_etale V T.scheme ψ hV.topologicalKrullDim_lt_top
  have hPullProp : (T.pullbackAlong V q ψ).OrderBoundedByMult := by
    rw [ResolutionProblem.order_bounded_by_mult_iff]
    intro x
    exact le_of_eq_of_le (order_at_comap_smooth T.base T.structureMap2 ψ T.ideal x) (hO _)
  have hBaseProp : IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult := hD hft
  have hComapProp : IteratedIdealPowerBound T.base q (T.ideal.comap ψ) T.mult :=
    hSmoothEtale.iterated_power_bound_comap_smooth T hV V q ψ hcomp hBaseProp
  have hD' : ∀ hLFT : AlgebraicGeometry.LocallyOfFiniteType (T.pullbackAlong V q ψ).structureMap2,
      (T.pullbackAlong V q ψ).DifferentialPowerCondition hLFT := fun _ => hComapProp
  have hj' : 0 < (T.pullbackAlong V q ψ).boundary.length := by
    simpa [ResolutionProblem.pullback_along_boundary] using hlen
  have hSeqPull : isPullbackAfterOmittingEmptyCenters ψ (A (T.pullbackAlong V q ψ)).toBlowupSequence2 (A T).toBlowupSequence2 :=
    hspec.smooth_pullback T hV hP hTProp (hD _) hlen V q ψ hcomp hValidPull hP' hPullProp (hD' _) hj'
  refine ⟨hValidPull, hSmoothEtale.is_sequence_pullback V T.scheme ψ _ _ hSeqPull ?_ ?_⟩
  · intro i hi
    exact hspec.center_nonempty T hV hP hTProp (hD _) hlen i hi
  · intro i hi x hx
    exact hcov (hSmoothEtale.center_support_maps_to_orderLocus T hV (A T) i hi x hx)

theorem resolution_iso_of_adapted_hypersurfaces
    (hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u})
    (P : ℕ → Prop) (hDownward : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A B : ResolutionAlgorithm.{u}) (hspec : BoundaryPrefixCompatibility P 0 A B)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2, T.DifferentialPowerCondition hft)
    (hContainment3 : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      PenultimateProductContainment T.base T.structureMap2 T.ideal T.mult)
    (N : List T.scheme.IdealSheafData) (H₁ H₂ : T.scheme.IdealSheafData)
    (hBoundary10 : T.boundary = H₁ :: N)
    (hV₂ : (T.withBoundary (H₂ :: N)).Valid3)
    (hH₁ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IsAdaptedHypersurface T.base T.structureMap2 T.ideal T.mult H₁)
    (hH₂ : ∀ [AlgebraicGeometry.LocallyOfFiniteType T.structureMap2],
      IsAdaptedHypersurface T.base T.structureMap2 T.ideal T.mult H₂) :
    (A T).toBlowupSequence2.IsSequenceIso (A (T.withBoundary (H₂ :: N))).toBlowupSequence2 := by
  have := hV.charZero
  have hft : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hV.locallyOfFiniteType
  have : AlgebraicGeometry.QuasiCompact T.structureMap2 := hV.valid6
  have : AlgebraicGeometry.Smooth T.structureMap2 := hV.smooth
  have hBoundaryOne : IsSimpleNormalCrossings T.structureMap2 (H₁ :: N) := by
    rw [← hBoundary10]; exact hV.hChart8
  have hBoundaryTwo : IsSimpleNormalCrossings T.structureMap2 (H₂ :: N) := hV₂.hChart8
  obtain ⟨V, ψ₁, ψ₂, hψ₁, hψ₂, hqc, hqLocallyOfFiniteType, hPsiProp, hIdxAux, hIndexedCompat, hidl, hIdlAux, hNN, hmax⟩ :=
    hSmoothEtale.orderCompat T.base T.scheme T.structureMap2 T.ideal T.mult hV.one_le_mult hContainment3 hO
      N H₁ H₂ hBoundaryOne hBoundaryTwo hH₁ hH₂
  have : AlgebraicGeometry.Etale ψ₁ := hψ₁
  have : AlgebraicGeometry.Etale ψ₂ := hψ₂
  have : AlgebraicGeometry.QuasiCompact (ψ₁ ≫ T.structureMap2) := hqc
  have hCompSymm : ψ₂ ≫ (T.withBoundary (H₂ :: N)).structureMap2 = ψ₁ ≫ T.structureMap2 := hPsiProp.symm
  obtain ⟨hFirstLeft, hFirstRight⟩ :=
    etale_pullback_standard_and_sequence hSmoothEtale P hDownward A B hspec T hV hP hO hD
      (by simp [hBoundary10]) V (ψ₁ ≫ T.structureMap2) ψ₁ hψ₁ hqc rfl hIdxAux
  obtain ⟨hSecondLeft, hSecondRight⟩ :=
    etale_pullback_standard_and_sequence hSmoothEtale P hDownward A B hspec (T.withBoundary (H₂ :: N)) hV₂
      (by rw [ResolutionProblem.with_boundary_dim]; exact hP) (fun x => hO x) (fun h2 => hD h2)
      (by simp [ResolutionProblem.with_boundary_boundary])
      V (ψ₁ ≫ T.structureMap2) ψ₂ hψ₂ hqc hCompSymm hIndexedCompat
  have : AlgebraicGeometry.Smooth (ψ₁ ≫ T.structureMap2) := hFirstLeft.smooth
  have : AlgebraicGeometry.LocallyOfFiniteType (ψ₁ ≫ T.structureMap2) := hqLocallyOfFiniteType
  have hBoundaryComap2 : List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N) := by
    rw [hBoundary10]
    simp only [List.map_cons]
    rw [hIdlAux, hNN]
  have hPullbackEq : T.pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₁
      = (T.withBoundary (H₂ :: N)).pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₂ := by
    show ResolutionProblem.mk T.base V (ψ₁ ≫ T.structureMap2) (T.ideal.comap ψ₁) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      = ResolutionProblem.mk T.base V (ψ₁ ≫ T.structureMap2) (T.ideal.comap ψ₂) T.mult
        (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₂) (H₂ :: N))
    rw [hidl, hBoundaryComap2]
  have hSeqEq : (A (T.pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₁)).toBlowupSequence2
      = (A ((T.withBoundary (H₂ :: N)).pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₂)).toBlowupSequence2 :=
    tow_eq_of_heq _ _ hidl rfl hBoundaryComap2 (congr_arg_heq A hPullbackEq)
  rw [← hSeqEq] at hSecondRight
  obtain ⟨c, hc0, hcProp, hcle⟩ :=
    hSmoothEtale.idealPullback T.base V (ψ₁ ≫ T.structureMap2) (T.ideal.comap ψ₁) T.mult hV.one_le_mult
      (List.map (fun D : T.scheme.IdealSheafData => D.comap ψ₁) T.boundary)
      (A (T.pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₁))
      (fun i hi => hSmoothEtale.marked_stages_locally_noetherian (T.pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₁) hFirstLeft
        (A (T.pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₁)) i hi)
      (fun i hi J hIndexJ => le_center_of_center_support_subset hSmoothEtale (T.pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₁)
        (A (T.pullbackAlong V (ψ₁ ≫ T.structureMap2) ψ₁)) i hi J hIndexJ)
  refine BlowupSequence2.is_sequence_iso_of_common_pullback (A T).toBlowupSequence2
    (A (T.withBoundary (H₂ :: N))).toBlowupSequence2 hSmoothEtale.blowup_lift_agreement_holds hFirstRight hSecondRight ?_ ?_ ?_ ?_ c ?_ hcProp hcle
  · intro i hi x hx
    exact hIdxAux (hSmoothEtale.center_support_maps_to_orderLocus T hV (A T) i hi x hx)
  · intro i hi x hx
    exact hIndexedCompat (hSmoothEtale.center_support_maps_to_orderLocus (T.withBoundary (H₂ :: N)) hV₂
      (A (T.withBoundary (H₂ :: N))) i hi x hx)
  · intro i hi J hIndexJ
    exact le_center_of_center_support_subset hSmoothEtale T (A T) i hi J (SetLike.coe_subset_coe.mpr hIndexJ)
  · intro i hi J hIndexJ
    exact le_center_of_center_support_subset hSmoothEtale (T.withBoundary (H₂ :: N)) (A (T.withBoundary (H₂ :: N))) i hi J
      (SetLike.coe_subset_coe.mpr hIndexJ)
  · rw [hc0]
    exact subscheme_comp_comap_eq _ _ ψ₁ ψ₂ hmax

end HypersurfaceIndependence

end SchemeGeometry
