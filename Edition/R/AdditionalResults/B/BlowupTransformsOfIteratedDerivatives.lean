/- Reading edition
Studies local and global behavior of iterated derivative ideals under blowup when their
pullbacks factor through prescribed powers of the exceptional ideal.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CoordinateDivisorStrictTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.B.BlowupChartsOnStrictTransforms
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IteratedDerivativeIdealPowerBounds
import R.AdditionalResults.B.BlowupChartDerivativeBounds
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.L.LogarithmicDerivativeIdeals
import R.AdditionalResults.R.RelativeDerivIdealSheafIteration
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private theorem top_ideal_eq_top {Y : Scheme.{u}} (U : Y.affineOpens) :
    (⊤ : Y.IdealSheafData).ideal U = ⊤ := by
  simp [Scheme.IdealSheafData.ideal_top]

private theorem ideal_pow_apply2 {Y : Scheme.{u}} (A : Y.IdealSheafData)
    (U : Y.affineOpens) : ∀ j : ℕ, (A ^ j).ideal U = A.ideal U ^ j :=
  fun j => congrFun (Scheme.IdealSheafData.ideal_pow A j) U

private theorem restrict_top_ideal {Y : Scheme.{u}} (U : Y.Opens) :
    restrictIdeal2 (⊤ : Y.IdealSheafData) U = ⊤ := by
  simp [restrict_ideal_eq_comap]

private theorem ideal_eq_top_of_restrict_eq_top {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : restrictIdeal2 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have h2 : restrictIdeal2 D V = restrictIdeal2 (⊤ : Y.IdealSheafData) V := by
    rw [restrict_top_ideal]
    exact h
  rw [ideal_eq_of_restrict_eq D ⊤ ⟨V, hV⟩ h2, top_ideal_eq_top]

theorem iterated_deriv_transform_over_center
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (hLeCenter : H ≤ Z) (hπ : isBlowup π Z)
    [QuasiCompact (offCenterInclusion π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      exceptionalIdeal π Z ^ (m - l) * L l = (iteratedDerivIdealSheaf k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) (x₁ : ↥X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
    ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (iteratedDerivIdealSheaf k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (L l)).ideal V := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
  show ∃ V : X₁.affineOpens, x₁ ∈ V.1 ∧
      (iteratedDerivIdealSheaf k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (L l)).ideal V
  obtain ⟨U, hxU, mm, c, S, aH, a, hZU, hLocalRel, hLocalDescription, -, -, -, -⟩ :=
    hNormalCrossings2.exists_chart_of_cons hx₁
  obtain ⟨U', hAffineShrink, hxMemOpen, hShrinkLe, hAffineScheme, -⟩ := exists_affine_jacobian_chart_inside p (π.base x₁) U hxU
  obtain ⟨jacChart, hCenterOnShrink, hChartProp⟩ : ∃ jacChart : EtaleCoordinateChart p U' mm, restrictIdeal2 Z U' = jacChart.coordinateIdeal S ∧
      (restrictIdeal2 H U' = ⊤ ∨ ∃ t : Fin mm, restrictIdeal2 H U' = jacChart.coordinateIdeal {t}) := by
    refine ⟨c.restrict2 hShrinkLe, restrict_coordinate_ideal_of_le hShrinkLe c Z S hZU, ?_⟩
    cases hCase15 : aH with
    | none => exact Or.inl (SchemeGeometry.restrict_ideal_top_of_le H hShrinkLe (hLocalRel hCase15))
    | some t =>
        exact Or.inr ⟨t, restrict_coordinate_ideal_of_le hShrinkLe c H {t} (hLocalDescription t hCase15)⟩
  have hMemPreimage2 : x₁ ∈ π ⁻¹ᵁ U' := hxMemOpen
  obtain ⟨s, hs, hMemChart⟩ := exists_mem_coordinate_blowup_chart π jacChart S hπ hCenterOnShrink x₁ hMemPreimage2
  obtain ⟨B, hAffineDomain, hxMemDomain⟩ : ∃ B : CoordinateBlowupChart π jacChart S s, IsAffineOpen B.domain ∧ x₁ ∈ B.domain := by
    obtain ⟨V, hVLeDomain, hAffineV, hxV⟩ :=
      (coordinateBlowupChart π jacChart S hπ hCenterOnShrink s hs).exists_affine_open_in_domain x₁ hMemChart
    refine ⟨(coordinateBlowupChart π jacChart S hπ hCenterOnShrink s hs).restrict6 V hVLeDomain, ?_, ?_⟩
    · rw [CoordinateBlowupChart.contract_toward_domain]
      exact hAffineV
    · rw [CoordinateBlowupChart.contract_toward_domain]
      exact hxV
  have hStrictIdealOr : (strictTransformIdeal π Z H).ideal ⟨B.domain, hAffineDomain⟩ = ⊤ ∨
      ∃ t : Fin mm, (strictTransformIdeal π Z H).ideal ⟨B.domain, hAffineDomain⟩
          = Ideal.span {B.chart2.coord2 t} ∧ t ≠ s ∧ t ∈ S := by
    rcases hChartProp with hUnitCase | ⟨t, hWitness39⟩
    · exact Or.inl (ideal_eq_top_of_restrict_eq_top _ hAffineDomain
        (B.strict_transform_of_restrict_top Z H hUnitCase))
    · by_cases hSomeEq3 : t = s
      · subst hSomeEq3
        exact Or.inl (ideal_eq_top_of_restrict_eq_top _ hAffineDomain
          (B.strict_transform_of_pivot Z H hs hCenterOnShrink hWitness39))
      · have htS : t ∈ S :=
          mem_of_le_coordinateIdeal hAffineScheme jacChart Z H S t hLeCenter hWitness39 hCenterOnShrink
            (π.base x₁) hxMemOpen hx₁
        refine Or.inr ⟨t, ?_, hSomeEq3, htS⟩
        rw [B.chart2.ideal_eq_span_coords hAffineDomain _ {t}
          (B.strict_transform_of_mem_ne_pivot Z H hs hCenterOnShrink t htS hSomeEq3 hWitness39)]
        simp
  rcases hStrictIdealOr with hP | ⟨t, hP, hSomeEq3, htS⟩
  · refine ⟨⟨B.domain, hAffineDomain⟩, hxMemDomain, ?_⟩
    refine le_trans ?_ (Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (L l)) 0
      (Nat.zero_le n)) _)
    rw [iteratedDerivIdealSheaf_ideal, iterated_relative_deriv_sheaf_ideal, hP,
      iteratedLogDerivIdeal_top_eq_iterated, Nat.sub_zero]
  · refine ⟨⟨B.domain, hAffineDomain⟩, hxMemDomain, ?_⟩
    let sectionAlgU : Algebra k Γ(X, U') := sectionsAlgebra4 k p U'
    let algDom : Algebra k Γ(X₁, B.domain) := sectionsAlgebra4 k (π ≫ p) B.domain
    let polyAlgU : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') := jacChart.algebra
    let polyAlgebra4 : Algebra (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chart2.algebra
    have hScalarTowerU : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      jacChart.is_scalar_tower
    have hScalarTower : IsScalarTower k (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chart2.is_scalar_tower
    have hFormallyEtaleU : Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X, U') :=
      jacChart.algebra_formally_etale hAffineScheme
    have hFormallyEtaleB :
        Algebra.FormallyEtale (MvPolynomial (ULift.{u, 0} (Fin mm)) k) Γ(X₁, B.domain) :=
      B.chart2.algebra_formally_etale hAffineDomain
    let decEqCoords : DecidableEq (ULift.{u, 0} (Fin mm)) := Classical.decEq _
    have hCoordEqU : ∀ j : Fin mm,
        CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X, U') ⟨j⟩ = jacChart.coord2 j :=
      fun j => jacChart.algebra_coord_eq_chart_coord j
    have hCoordEqB : ∀ j : Fin mm,
        CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨j⟩ = B.chart2.coord2 j :=
      fun j => B.chart2.algebra_coord_eq_chart_coord j
    have hDomainLePre : B.domain ≤ π ⁻¹ᵁ U' := B.domainLePreimage
    let φ : Γ(X, U') →ₐ[k] Γ(X₁, B.domain) :=
      { ((π.appLE U' B.domain hDomainLePre).hom) with
        commutes' := fun x => app_le_base_ring_hom_apply k p π U' B.domain hDomainLePre x }
    obtain ⟨T, hTSpec⟩ : ∃ T : Finset (ULift.{u, 0} (Fin mm)),
        ∀ i : ULift.{u, 0} (Fin mm), i ∈ T ↔ i.down ∈ S := by
      refine ⟨S.map ⟨ULift.up, fun x y hxy => by simpa using hxy⟩, fun i => ?_⟩
      constructor
      · intro hi
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 hi
        rw [← hji]
        exact hj
      · intro hi
        exact Finset.mem_map.2 ⟨i.down, hi, rfl⟩
    have hsMemT : (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (hTSpec ⟨s⟩).2 hs
    have htMemT : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ∈ T := (hTSpec ⟨t⟩).2 htS
    have htNeS : (⟨t⟩ : ULift.{u, 0} (Fin mm)) ≠ ⟨s⟩ := fun hh => hSomeEq3 (congrArg ULift.down hh)
    have hOtherCoord : ∀ i ∈ T, i ≠ (⟨s⟩ : ULift.{u, 0} (Fin mm)) →
        φ (CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i *
            CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rintro ⟨i⟩ hMemT11 hCoordNe
      rw [hCoordEqU, hCoordEqB, hCoordEqB]
      exact B.appLE_coord_mem_center i ((hTSpec ⟨i⟩).1 hMemT11) (fun hh => hCoordNe (congrArg ULift.up hh))
    have hPhiCoord : φ (CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X, U')
          (⟨s⟩ : ULift.{u, 0} (Fin mm))) =
        CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) ⟨s⟩ := by
      rw [hCoordEqU, hCoordEqB]
      exact B.appLE_coord_self
    have hout : ∀ i ∉ T,
        φ (CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X, U') i) =
          CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain) i := by
      rintro ⟨i⟩ hMemT11
      rw [hCoordEqU, hCoordEqB]
      exact B.appLE_coord_not_mem i (fun hh => hMemT11 ((hTSpec ⟨i⟩).2 hh))
    have hnzd : CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
        (⟨s⟩ : ULift.{u, 0} (Fin mm)) ∈ nonZeroDivisors Γ(X₁, B.domain) := by
      rw [hCoordEqB]
      exact coord_mem_non_zero_divisors hAffineDomain B.chart2 s
    have hE : (exceptionalIdeal π Z).ideal ⟨B.domain, hAffineDomain⟩
        = Ideal.span {B.chart2.coord2 s} := by
      rw [B.chart2.ideal_eq_span_coords hAffineDomain _ {s} (B.restrict_exceptional_eq_coord_ideal Z hs hCenterOnShrink)]
      simp
    have hL' : ∀ i ≤ m,
        Ideal.span {CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨s⟩ : ULift.{u, 0} (Fin mm)) ^ (m - i)} * (L i).ideal ⟨B.domain, hAffineDomain⟩ =
          Ideal.map φ (iteratedDerivIdeal k i (A.ideal ⟨U', hAffineScheme⟩)) := by
      intro i hi
      have hmul : (exceptionalIdeal π Z ^ (m - i) * L i).ideal ⟨B.domain, hAffineDomain⟩ =
          (exceptionalIdeal π Z ^ (m - i)).ideal ⟨B.domain, hAffineDomain⟩ *
            (L i).ideal ⟨B.domain, hAffineDomain⟩ := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [hCoordEqB, ← Ideal.span_singleton_pow, ← hE, ← ideal_pow_apply2, ← hmul,
        hL i hi,
        Scheme.IdealSheafData.comap_ideal_eq_map _ π ⟨U', hAffineScheme⟩ ⟨B.domain, hAffineDomain⟩ hDomainLePre,
        iteratedDerivIdealSheaf_ideal]
      rfl
    have key : iteratedDerivIdeal k n ((L 0).ideal ⟨B.domain, hAffineDomain⟩) ≤
        ⨆ i, ⨆ _ : i ≤ n, iteratedLogDerivIdeal k
          (Ideal.span {CoordinateDerivations2.coord2 k (ULift.{u, 0} (Fin mm)) Γ(X₁, B.domain)
            (⟨t⟩ : ULift.{u, 0} (Fin mm))}) (n - i) ((L i).ideal ⟨B.domain, hAffineDomain⟩) :=
      CoordinateDerivations2.iterated_deriv_le_log_transform_sum
        k (ULift.{u, 0} (Fin mm)) Γ(X, U') Γ(X₁, B.domain) φ T ⟨s⟩ ⟨t⟩
        hsMemT hOtherCoord hPhiCoord hout hnzd htMemT htNeS (A.ideal ⟨U', hAffineScheme⟩)
        (fun i => (L i).ideal ⟨B.domain, hAffineDomain⟩) m hL' n hn
    rw [hCoordEqB] at key
    rw [iteratedDerivIdealSheaf_ideal]
    refine le_trans key ?_
    refine iSup_le fun i => ?_
    refine iSup_le fun hi => ?_
    have hCoordIdeal : iteratedLogDerivIdeal k (Ideal.span {B.chart2.coord2 t}) (n - i)
          ((L i).ideal ⟨B.domain, hAffineDomain⟩) =
        (iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - i) (L i)).ideal
          ⟨B.domain, hAffineDomain⟩ := by
      rw [iterated_relative_deriv_sheaf_ideal, hP]
    rw [hCoordIdeal]
    exact Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
      iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (L l)) i hi) _

theorem iterated_deriv_transform_on_blowup
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (hLeCenter : H ≤ Z) (hπ : isBlowup π Z)
    [QuasiCompact (offCenterInclusion π Z H)]
    (A : X.IdealSheafData) (m : ℕ) (L : ℕ → X₁.IdealSheafData)
    (hL : ∀ l ≤ m,
      exceptionalIdeal π Z ^ (m - l) * L l = (iteratedDerivIdealSheaf k p l A).comap π)
    (n : ℕ) (hn : n ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
    iteratedDerivIdealSheaf k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (L l) := by
  let hsmooth : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hNormalCrossings2 hπ
  show iteratedDerivIdealSheaf k (π ≫ p) n (L 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (L l)
  have main : ∀ y : ↥X₁, ∃ V : X₁.affineOpens, y ∈ V.1 ∧
      (iteratedDerivIdealSheaf k (π ≫ p) n (L 0)).ideal V ≤
        (⨆ l, ⨆ _ : l ≤ n,
            iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (L l)).ideal V := by
    intro y
    by_cases hy : π.base y ∈ Z.support
    · exact iterated_deriv_transform_over_center
        k p π Z H E hNormalCrossings2 hLeCenter hπ A m L hL n hn y hy
    · have hyPreimage : y ∈ π ⁻¹ᵁ (Z.support.compl) := hy
      have : IsIso (π ∣_ (Z.support.compl)) :=
        blowup_restrict_iso_off_center hπ (Z.support.compl) (fun x hx => hx)
      obtain ⟨V, hyV, hVW, heq⟩ :=
        iterated_deriv_comap_on_iso_open k p π (Z.support.compl) y hyPreimage n A
      refine ⟨V, hyV, ?_⟩
      have hExceptionalTop : (exceptionalIdeal π Z).ideal V = ⊤ :=
        ideal_eq_top_of_restrict_eq_top _ V.2
          (exceptional_restrict_eq_top_of_le π Z (V : X₁.Opens) hVW)
      have hIdealEqComap : ∀ l, l ≤ m →
          (L l).ideal V = ((iteratedDerivIdealSheaf k p l A).comap π).ideal V := by
        intro l hl
        have hx : (exceptionalIdeal π Z ^ (m - l) * L l).ideal V
            = ((iteratedDerivIdealSheaf k p l A).comap π).ideal V := by rw [hL l hl]
        have hmul : (exceptionalIdeal π Z ^ (m - l) * L l).ideal V
            = (exceptionalIdeal π Z ^ (m - l)).ideal V * (L l).ideal V := by
          simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
        rw [hmul, ideal_pow_apply2, hExceptionalTop, Ideal.top_pow, Ideal.top_mul] at hx
        exact hx
      have h0 : (L 0).ideal V = (A.comap π).ideal V := by
        have hZeroIdeal := hIdealEqComap 0 (Nat.zero_le m)
        rwa [iteratedDerivIdealSheaf_zero] at hZeroIdeal
      have hIterDerivEq : (iteratedDerivIdealSheaf k (π ≫ p) n (L 0)).ideal V = (L n).ideal V := by
        rw [iteratedDerivIdealSheaf_ideal, h0,
          ← iteratedDerivIdealSheaf_ideal k (π ≫ p) n (A.comap π) V, ← heq, ← hIdealEqComap n hn]
      rw [hIterDerivEq]
      have hmono := Scheme.IdealSheafData.le_def.mp (le_iSup₂ (f := fun l (_ : l ≤ n) =>
        iteratedRelativeDerivIdealSheaf k (π ≫ p) (strictTransformIdeal π Z H) (n - l) (L l)) n
        (le_refl n)) V
      rwa [Nat.sub_self, iterated_relative_deriv_sheaf_zero] at hmono
  exact ideal_le_of_local_affine_le main

end SchemeGeometry
