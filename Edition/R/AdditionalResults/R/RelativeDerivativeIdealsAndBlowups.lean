/- Reading edition
Establishes local compatibility of iterated relative derivative ideals with pullback over
an isomorphism and studies their behavior under blowups with normal crossings centers.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.C.CoordinateSubspaceBlowupCharts
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CoordinateDivisorStrictTransforms
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.B.BlowupChartsOnStrictTransforms
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IteratedDerivativeIdealPowerBounds
import R.AdditionalResults.C.CoordinateChartDerivIdealTransforms
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IteratedDerivIdealSheafOpenPullback
import R.AdditionalResults.L.LogarithmicDerivativeIdeals
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private theorem ideal_on_affine_mul {Y : Scheme.{u}} (A B : Y.IdealSheafData) (V : Y.affineOpens) :
    (A * B).ideal V = A.ideal V * B.ideal V := rfl

private theorem ideal_on_affine_pow {Y : Scheme.{u}} (A : Y.IdealSheafData) (n : ℕ)
    (V : Y.affineOpens) : (A ^ n).ideal V = A.ideal V ^ n :=
  congrFun (Scheme.IdealSheafData.ideal_pow A n) V

private theorem ideal_on_affine_top {Y : Scheme.{u}} (V : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal V = ⊤ := by simp

private theorem restrict_ideal_top {Y : Scheme.{u}} (V : Y.Opens) :
    restrictIdeal2 (⊤ : Y.IdealSheafData) V = ⊤ := Scheme.IdealSheafData.comap_top _

private theorem ideal_le_of_le {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B)
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := h V

private theorem ideal_map_eq_of_pointwise_eq {R S : Type u} [CommRing R] [CommRing S] {F G : Type u}
    [FunLike F R S] [RingHomClass F R S] [FunLike G R S] [RingHomClass G R S]
    (f : F) (g : G) (h : ∀ x, f x = g x) (I : Ideal R) :
    Ideal.map f I = Ideal.map g I := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, h x]
    exact Ideal.mem_map_of_mem _ hx
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, ← h x]
    exact Ideal.mem_map_of_mem _ hx

private theorem iterated_relative_deriv_congr_base (k : Type u) [CommRing k]
    [IsNoetherianRing k] {Y : Scheme.{u}} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType q] [LocallyOfFiniteType q'] (h : q = q') (P : Y.IdealSheafData) (r : ℕ)
    (I : Y.IdealSheafData) :
    iteratedRelativeDerivIdealSheaf k q P r I = iteratedRelativeDerivIdealSheaf k q' P r I := by
  subst h
  rfl

theorem relative_deriv_comap_locally_of_iso (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x₁ : ↥X₁) (hx₁ : x₁ ∈ π ⁻¹ᵁ W)
    (a : ℕ) (P K : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((iteratedRelativeDerivIdealSheaf k p P a K).comap π).ideal V =
        (iteratedRelativeDerivIdealSheaf k (π ≫ p) (P.comap π) a (K.comap π)).ideal V := by
  obtain ⟨⟨V, hVAffine⟩, hxV, hVU⟩ :
      ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W := by
    apply AlgebraicGeometry.Scheme.exists_affineOpen_mem_le
    exact hx₁
  refine ⟨⟨V, hVAffine⟩, hxV, hVU, ?_⟩
  have : IsOpenImmersion (π ∣_ W) := inferInstance
  have : LocallyOfFiniteType (W.ι ≫ p) := inferInstance
  have : LocallyOfFiniteType ((π ∣_ W) ≫ (W.ι ≫ p)) := inferInstance
  have : LocallyOfFiniteType ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) := inferInstance
  have hq : (π ∣_ W) ≫ (W.ι ≫ p) = (π ⁻¹ᵁ W).ι ≫ (π ≫ p) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hP : (P.comap W.ι).comap (π ∣_ W) = (P.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have hKc : (K.comap W.ι).comap (π ∣_ W) = (K.comap π).comap (π ⁻¹ᵁ W).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e1 : ((iteratedRelativeDerivIdealSheaf k p P a K).comap π).comap (π ⁻¹ᵁ W).ι
      = ((iteratedRelativeDerivIdealSheaf k p P a K).comap W.ι).comap (π ∣_ W) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      morphismRestrict_ι]
  have e2 : ((iteratedRelativeDerivIdealSheaf k p P a K).comap W.ι).comap (π ∣_ W)
      = (iteratedRelativeDerivIdealSheaf k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W) := by
    rw [iteratedRelDerivIdealSheaf_comap k p W.ι P K a]
  have hComapEq : (iteratedRelativeDerivIdealSheaf k (W.ι ≫ p) (P.comap W.ι) a (K.comap W.ι)).comap (π ∣_ W)
      = iteratedRelativeDerivIdealSheaf k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
          ((K.comap W.ι).comap (π ∣_ W)) :=
    iteratedRelDerivIdealSheaf_comap k (W.ι ≫ p) (π ∣_ W) (P.comap W.ι)
      (K.comap W.ι) a
  have hDerivComp : iteratedRelativeDerivIdealSheaf k ((π ∣_ W) ≫ (W.ι ≫ p)) ((P.comap W.ι).comap (π ∣_ W)) a
        ((K.comap W.ι).comap (π ∣_ W))
      = iteratedRelativeDerivIdealSheaf k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) := by
    rw [hP, hKc]
    exact iterated_relative_deriv_congr_base k hq _ _ _
  have hRestrictComap : (iteratedRelativeDerivIdealSheaf k (π ≫ p) (P.comap π) a (K.comap π)).comap (π ⁻¹ᵁ W).ι
      = iteratedRelativeDerivIdealSheaf k ((π ⁻¹ᵁ W).ι ≫ (π ≫ p)) ((P.comap π).comap (π ⁻¹ᵁ W).ι) a
          ((K.comap π).comap (π ⁻¹ᵁ W).ι) :=
    iteratedRelDerivIdealSheaf_comap k (π ≫ p) (π ⁻¹ᵁ W).ι (P.comap π) (K.comap π) a
  have hRestrictPull : restrictIdeal2 ((iteratedRelativeDerivIdealSheaf k p P a K).comap π) (π ⁻¹ᵁ W)
      = restrictIdeal2 (iteratedRelativeDerivIdealSheaf k (π ≫ p) (P.comap π) a (K.comap π)) (π ⁻¹ᵁ W) :=
    e1.trans (e2.trans (hComapEq.trans (hDerivComp.trans hRestrictComap.symm)))
  exact ideal_eq_of_restrict_eq _ _ ⟨V, hVAffine⟩ (SchemeGeometry.restrict_ideal_eq_of_le hVU hRestrictPull)

theorem relative_deriv_blowup_over_center (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (hLeCenter : H ≤ Z) (hπ : isBlowup π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      ((iteratedRelativeDerivIdealSheaf k p H a K).comap π).ideal V ≤
        (exceptionalIdeal π Z ^ (c - a) *
            iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) a
              (exceptionalPowerQuotient π Z K c hπ hK)).ideal V := by
  have hSmooth31 : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
  obtain ⟨topColumn, hMemU, m, c0, S, aH, hIterBound, hZPos, hLocalIdeal2, hLocalCoords, -, -, -, -⟩ :=
    hNormalCrossings2.exists_chart_of_cons hx₁
  obtain ⟨⟨U, hUAffine⟩, hxU, hAffineU⟩ :
      ∃ V : X.affineOpens, π.base x₁ ∈ V.1 ∧ V.1 ≤ topColumn := by
    apply AlgebraicGeometry.Scheme.exists_affineOpen_mem_le
    exact hMemU
  let c1 : EtaleCoordinateChart p U m := c0.restrict2 hAffineU
  have hRestrictEq : restrictIdeal2 Z U = c1.coordinateIdeal S :=
    restrict_coordinate_ideal_of_le hAffineU c0 Z S hZPos
  have hxPre : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hsS, hChartMem2⟩ := exists_mem_coordinate_blowup_chart π c1 S hπ hRestrictEq x₁ hxPre
  let chartData : CoordinateBlowupChart π c1 S s := coordinateBlowupChart π c1 S hπ hRestrictEq s hsS
  have hMemDomain : x₁ ∈ chartData.domain := hChartMem2
  obtain ⟨chart, hDomEq, hChartSpec6, hMemSubdomain⟩ := chartData.exists_affine_open_in_domain x₁ hMemDomain
  let B : CoordinateBlowupChart π c1 S s := chartData.restrict6 chart hDomEq
  have hdom : B.domain = chart := CoordinateBlowupChart.contract_toward_domain chartData chart hDomEq
  have hDomAffine : IsAffineOpen B.domain := by rw [hdom]; exact hChartSpec6
  have hxDom : x₁ ∈ B.domain := by rw [hdom]; exact hMemSubdomain
  have hExcRestrict : restrictIdeal2 (exceptionalIdeal π Z) B.domain = B.chart2.coordinateIdeal {s} :=
    B.restrict_exceptional_eq_coord_ideal Z hsS hRestrictEq
  have hExceptionalIdeal2 : (exceptionalIdeal π Z).ideal ⟨B.domain, hDomAffine⟩
      = Ideal.span {B.chart2.coord2 s} := by
    have h := EtaleCoordinateChart.ideal_eq_span_coords B.chart2 hDomAffine (exceptionalIdeal π Z) {s} hExcRestrict
    simpa using h
  refine ⟨⟨B.domain, hDomAffine⟩, hxDom, ?_⟩
  have product_bound_of_last_weight_bound : restrictIdeal2 (strictTransformIdeal π Z H) B.domain = ⊤ →
      ((iteratedRelativeDerivIdealSheaf k p H a K).comap π).ideal ⟨B.domain, hDomAffine⟩ ≤
        (exceptionalIdeal π Z ^ (c - a) *
            iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) a
              (exceptionalPowerQuotient π Z K c hπ hK)).ideal ⟨B.domain, hDomAffine⟩ := by
    intro hST
    have hStrictTop : restrictIdeal2 (strictTransformIdeal π Z H) B.domain
        = restrictIdeal2 (⊤ : X₁.IdealSheafData) B.domain := by
      rw [hST, restrict_ideal_top]
    have hStrictIdealTop : (strictTransformIdeal π Z H).ideal ⟨B.domain, hDomAffine⟩ = ⊤ :=
      (ideal_eq_of_restrict_eq _ _ ⟨B.domain, hDomAffine⟩ hStrictTop).trans (ideal_on_affine_top _)
    have h1 : (iteratedRelativeDerivIdealSheaf k p H a K).ideal ⟨U, hUAffine⟩ ≤
        (iteratedDerivIdealSheaf k p a K).ideal ⟨U, hUAffine⟩ :=
      ideal_le_of_le (iterated_relative_le_iterated_deriv k p H a K) _
    have h2 : ((iteratedRelativeDerivIdealSheaf k p H a K).comap π).ideal ⟨B.domain, hDomAffine⟩ ≤
        ((iteratedDerivIdealSheaf k p a K).comap π).ideal ⟨B.domain, hDomAffine⟩ := by
      rw [Scheme.IdealSheafData.comap_ideal_eq_map (iteratedRelativeDerivIdealSheaf k p H a K) π
          ⟨U, hUAffine⟩ ⟨B.domain, hDomAffine⟩ B.domainLePreimage,
        Scheme.IdealSheafData.comap_ideal_eq_map (iteratedDerivIdealSheaf k p a K) π
          ⟨U, hUAffine⟩ ⟨B.domain, hDomAffine⟩ B.domainLePreimage]
      exact Ideal.map_mono h1
    have h3 := iterated_deriv_blowup_bound k p π Z (H :: E) hNormalCrossings2 hπ
      K c hK a ha
    refine le_trans h2 (le_trans (ideal_le_of_le h3 ⟨B.domain, hDomAffine⟩) (le_of_eq ?_))
    rw [ideal_on_affine_mul, ideal_on_affine_mul, iterated_relative_deriv_sheaf_ideal, iteratedDerivIdealSheaf_ideal,
      hStrictIdealTop, iteratedLogDerivIdeal_top_eq_iterated]
  cases hOptionCase : aH with
  | none =>
      have hRestrictTop : restrictIdeal2 H U = ⊤ := restrict_ideal_top_of_le H hAffineU (hLocalIdeal2 hOptionCase)
      exact product_bound_of_last_weight_bound (B.strict_transform_of_restrict_top Z H hRestrictTop)
  | some t =>
      have hRestrictTop : restrictIdeal2 H U = c1.coordinateIdeal {t} :=
        restrict_coordinate_ideal_of_le hAffineU c0 H {t} (hLocalCoords t hOptionCase)
      by_cases hSomeEq3 : t = s
      · subst hSomeEq3
        exact product_bound_of_last_weight_bound (B.strict_transform_of_pivot Z H hsS hRestrictEq hRestrictTop)
      · have htS : t ∈ S :=
          mem_of_le_coordinateIdeal hUAffine c1 Z H S t hLeCenter hRestrictTop hRestrictEq (π.base x₁) hxU hx₁
        have hTransformCoord : restrictIdeal2 (strictTransformIdeal π Z H) B.domain = B.chart2.coordinateIdeal {t} :=
          B.strict_transform_of_mem_ne_pivot Z H hsS hRestrictEq t htS hSomeEq3 hRestrictTop
        have hIdealSpan : H.ideal ⟨U, hUAffine⟩ = Ideal.span {c1.coord2 t} := by
          have h := EtaleCoordinateChart.ideal_eq_span_coords c1 hUAffine H {t} hRestrictTop
          simpa using h
        have hTransformIdeal : (strictTransformIdeal π Z H).ideal ⟨B.domain, hDomAffine⟩
            = Ideal.span {B.chart2.coord2 t} := by
          have h := EtaleCoordinateChart.ideal_eq_span_coords B.chart2 hDomAffine (strictTransformIdeal π Z H) {t} hTransformCoord
          simpa using h
        let algU : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
        let algDom : Algebra k Γ(X₁, B.domain) := sectionsAlgebra4 k (π ≫ p) B.domain
        have hcomm : ∀ r : k,
            (π.appLE U B.domain B.domainLePreimage).hom (baseRingHom2 k p U r)
              = baseRingHom2 k (π ≫ p) B.domain r :=
          app_le_base_ring_hom_apply k p π U B.domain B.domainLePreimage
        let φ : Γ(X, U) →ₐ[k] Γ(X₁, B.domain) :=
          { toRingHom := (π.appLE U B.domain B.domainLePreimage).hom
            commutes' := hcomm }
        have hφ : ∀ x, φ x = (π.appLE U B.domain B.domainLePreimage).hom x := fun _ => rfl
        have hMapIdealEq : ∀ I : Ideal Γ(X, U),
            Ideal.map φ I = Ideal.map (π.appLE U B.domain B.domainLePreimage).hom I :=
          fun I => ideal_map_eq_of_pointwise_eq φ (π.appLE U B.domain B.domainLePreimage).hom hφ I
        have hCoordU : ∀ i : ULift.{u} (Fin m),
            @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i
              = c1.coord2 i.down :=
          fun i => EtaleCoordinateChart.algebra_coord_eq_chart_coord c1 i.down
        have hCoordDom : ∀ i : ULift.{u} (Fin m),
            @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.chart2.algebra i
              = B.chart2.coord2 i.down :=
          fun i => EtaleCoordinateChart.algebra_coord_eq_chart_coord B.chart2 i.down
        have hCoordSource : @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
            (ULift.up t) = c1.coord2 t := EtaleCoordinateChart.algebra_coord_eq_chart_coord c1 t
        have hCoordS : @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chart2.algebra (ULift.up t) = B.chart2.coord2 t :=
          EtaleCoordinateChart.algebra_coord_eq_chart_coord B.chart2 t
        have hCoordS2 : @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chart2.algebra (ULift.up s) = B.chart2.coord2 s :=
          EtaleCoordinateChart.algebra_coord_eq_chart_coord B.chart2 s
        have hOtherCoords : ∀ i ∈ liftedIndexSet m S, i ≠ (ULift.up s : ULift.{u} (Fin m)) →
            φ (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.chart2.algebra i) *
                (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                  B.chart2.algebra (ULift.up s)) := by
          intro i hi hiNe
          rw [hCoordU i, hCoordDom i, hCoordDom (ULift.up s), hφ]
          exact B.appLE_coord_mem_center i.down (down_mem_of_mem_liftedIndexSet hi)
            (fun h => hiNe (congrArg ULift.up h))
        have hPhiCoord : φ (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra
              (ULift.up s))
            = @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _ B.chart2.algebra
              (ULift.up s) := by
          rw [hCoordU (ULift.up s), hCoordDom (ULift.up s), hφ]
          exact B.appLE_coord_self
        have hout : ∀ i ∉ liftedIndexSet m S,
            φ (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X, U) _ c1.algebra i) =
              @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.chart2.algebra i := by
          intro i hi
          rw [hCoordU i, hCoordDom i, hφ]
          exact B.appLE_coord_not_mem i.down (fun h => hi (up_mem_liftedIndexSet h))
        have hnzd : (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
            B.chart2.algebra (ULift.up s)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
          rw [hCoordS2]
          exact coord_mem_non_zero_divisors hDomAffine B.chart2 s
        have hMapLe : Ideal.map φ (K.ideal ⟨U, hUAffine⟩) ≤
            Ideal.span {(@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin m)) Γ(X₁, B.domain) _
                B.chart2.algebra (ULift.up s)) ^ c} *
              (exceptionalPowerQuotient π Z K c hπ hK).ideal ⟨B.domain, hDomAffine⟩ := by
          rw [hCoordS2, hMapIdealEq]
          refine le_of_eq ?_
          rw [← Ideal.span_singleton_pow, ← hExceptionalIdeal2, ← ideal_on_affine_pow, ← ideal_on_affine_mul,
            exceptional_pow_mul_quotient π Z K c hπ hK]
          exact (Scheme.IdealSheafData.comap_ideal_eq_map K π ⟨U, hUAffine⟩
            ⟨B.domain, hDomAffine⟩ B.domainLePreimage).symm
        have key := @CoordinateDerivations2.map_iterated_relative_deriv_ideal_le k _ (ULift.{u} (Fin m))
          (Classical.decEq (ULift.{u} (Fin m)))
          Γ(X, U) _ (sectionsAlgebra4 k p U) c1.algebra c1.is_scalar_tower
          (c1.algebra_formally_etale hUAffine)
          Γ(X₁, B.domain) _ (sectionsAlgebra4 k (π ≫ p) B.domain) B.chart2.algebra
          B.chart2.is_scalar_tower (B.chart2.algebra_formally_etale hDomAffine)
          φ (liftedIndexSet m S) (ULift.up s) _
          hOtherCoords hPhiCoord hout (up_mem_liftedIndexSet hsS) hnzd (ULift.up t) (up_mem_liftedIndexSet htS)
          (fun h => hSomeEq3 (congrArg ULift.down h))
          (K.ideal ⟨U, hUAffine⟩) ((exceptionalPowerQuotient π Z K c hπ hK).ideal ⟨B.domain, hDomAffine⟩)
          c hMapLe a ha
        rw [hCoordSource, hCoordS2, hCoordS, hMapIdealEq] at key
        rw [Scheme.IdealSheafData.comap_ideal_eq_map (iteratedRelativeDerivIdealSheaf k p H a K) π
            ⟨U, hUAffine⟩ ⟨B.domain, hDomAffine⟩ B.domainLePreimage,
          iterated_relative_deriv_sheaf_ideal, hIdealSpan, ideal_on_affine_mul, ideal_on_affine_pow, hExceptionalIdeal2,
          iterated_relative_deriv_sheaf_ideal, hTransformIdeal, Ideal.span_singleton_pow]
        exact key

theorem relative_deriv_blowup (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (hLeCenter : H ≤ Z) (hπ : isBlowup π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
    (iteratedRelativeDerivIdealSheaf k p H a K).comap π ≤
      exceptionalIdeal π Z ^ (c - a) *
        iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) a
          (exceptionalPowerQuotient π Z K c hπ hK) := by
  have hSmooth31 : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
  refine ideal_le_of_local_affine_le ?_
  intro y
  by_cases hy : π.base y ∈ Z.support
  · exact relative_deriv_blowup_over_center k p π Z H E hNormalCrossings2 hLeCenter hπ K c hK a ha
      y hy
  · have : IsIso (π ∣_ Z.support.compl) :=
      blowup_restrict_iso_off_center hπ Z.support.compl (fun x hx => hx)
    have hyCompl : y ∈ π ⁻¹ᵁ Z.support.compl := hy
    obtain ⟨V, hyV, hVW, heq⟩ :=
      relative_deriv_comap_locally_of_iso k p π Z.support.compl y hyCompl a H K
    have hExceptionalTop : restrictIdeal2 (exceptionalIdeal π Z) V.1
        = restrictIdeal2 (⊤ : X₁.IdealSheafData) V.1 := by
      rw [exceptional_restrict_eq_top_of_le π Z V.1 hVW, restrict_ideal_top]
    have hExcTop : (exceptionalIdeal π Z).ideal V = ⊤ :=
      (ideal_eq_of_restrict_eq _ _ V hExceptionalTop).trans (ideal_on_affine_top _)
    have hTransformEqComap : (strictTransformIdeal π Z H).ideal V = (H.comap π).ideal V :=
      ideal_eq_of_restrict_eq _ _ V
        (strict_restrict_eq_comap_of_le π Z H V.1 hVW)
    have hControlledEqComap : (exceptionalPowerQuotient π Z K c hπ hK).ideal V = (K.comap π).ideal V := by
      have h := congrArg (fun A : X₁.IdealSheafData => A.ideal V)
        (exceptional_pow_mul_quotient π Z K c hπ hK)
      simp only [ideal_on_affine_mul, ideal_on_affine_pow, hExcTop] at h
      rw [← Ideal.one_eq_top, one_pow, one_mul] at h
      exact h
    have hProdLe : (exceptionalIdeal π Z ^ (c - a) *
          iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) a
            (exceptionalPowerQuotient π Z K c hπ hK)).ideal V
        = (iteratedRelativeDerivIdealSheaf k (π ≫ p) (H.comap π) a (K.comap π)).ideal V := by
      rw [ideal_on_affine_mul, ideal_on_affine_pow, hExcTop, ← Ideal.one_eq_top, one_pow, one_mul,
        iterated_relative_deriv_sheaf_ideal, iterated_relative_deriv_sheaf_ideal, hTransformEqComap, hControlledEqComap]
    exact ⟨V, hyV, le_of_eq (heq.trans hProdLe.symm)⟩

theorem relative_deriv_blowup_of_power_bound (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (hLeCenter : H ≤ Z) (hπ : isBlowup π Z)
    (K : X.IdealSheafData) (c : ℕ) (hK : K ≤ Z ^ c) (a : ℕ) (ha : a ≤ c)
    (hLocMap2 : iteratedRelativeDerivIdealSheaf k p H a K ≤ Z ^ (c - a)) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
    exceptionalPowerQuotient π Z (iteratedRelativeDerivIdealSheaf k p H a K) (c - a) hπ hLocMap2 ≤
      iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) a
        (exceptionalPowerQuotient π Z K c hπ hK) := by
  have hSmooth31 : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
  have hExcProp : isEffectiveCartierIdeal (exceptionalIdeal π Z) := hπ.1
  refine (hExcProp.pow (c - a)).le_of_mul_le_mul_left4 ?_
  rw [exceptional_pow_mul_quotient π Z (iteratedRelativeDerivIdealSheaf k p H a K) (c - a) hπ hLocMap2]
  exact relative_deriv_blowup k p π Z H E hNormalCrossings2 hLeCenter hπ K c hK
    a ha

end SchemeGeometry
