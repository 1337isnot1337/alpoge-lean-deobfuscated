/- Reading edition
Uses local ideal comparisons to bound iterated derivatives of products and shows that j
derivatives of an ideal contained in Zᵐ lie in Zᵐ⁻ʲ.
-/

import Mathlib
import R.AdditionalResults.B.BlowupIsomorphismOffCenter
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.C.CoordinateSubspaceBlowupCharts
import R.AdditionalResults.S.SmoothBlowupsAlongNormalCrossingsCenters
import R.AdditionalResults.C.CartierCancellationAndExceptionalQuotients
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.C.CoordinateDerivationsUnderBlowupChart
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

private theorem presheaf_map_eq_of_parallel2 {X : Scheme.{u}} {A B : (X.Opens)ᵒᵖ} (f g : A ⟶ B) :
    X.presheaf.map f = X.presheaf.map g := by
  have h : f = g := Quiver.Hom.unop_inj (Subsingleton.elim f.unop g.unop)
  rw [h]

private theorem comp_restrictions_eq_of_parallel {X : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C D : (X.Opens)ᵒᵖ} (f : R ⟶ X.presheaf.obj A)
    (g : A ⟶ B) (g' : B ⟶ D) (e : A ⟶ C) (e' : C ⟶ D) :
    (f ≫ X.presheaf.map g) ≫ X.presheaf.map g' = f ≫ X.presheaf.map e ≫ X.presheaf.map e' := by
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, presheaf_map_eq_of_parallel2 (g ≫ g') (e ≫ e')]

private theorem ideal_sheaf_mul_mono2 {Y : Scheme.{u}} {A B C D : Y.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_mono (Scheme.IdealSheafData.le_def.mp h1 U)
    (Scheme.IdealSheafData.le_def.mp h2 U)

private theorem ideal_sheaf_mul_le_left2 {Y : Scheme.{u}} (A B : Y.IdealSheafData) :
    A * B ≤ A := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right _ _ hr

private theorem ideal_pow_antitone {Y : Scheme.{u}} (A : Y.IdealSheafData) {i j : ℕ}
    (h : j ≤ i) : A ^ i ≤ A ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  calc A ^ (j + d) = A ^ j * A ^ d := by rw [pow_add]
    _ ≤ A ^ j := ideal_sheaf_mul_le_left2                  _ _

private theorem open_inclusion_app_top_bijective {Y : Scheme.{u}} (V : Y.Opens)
    (e : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V) :
    Function.Bijective (V.ι.appLE V ⊤ e).hom := by
  have h : V.ι.appLE V ⊤ e = V.topIso.inv := by
    simp
    exact presheaf_map_eq_of_parallel2 _ _
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

private theorem ideal_eq_of_comap_inclusion_eq {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (V : Y.affineOpens) (h : A.comap (V : Y.Opens).ι = B.comap (V : Y.Opens).ι) :
    A.ideal V = B.ideal V := by
  have : IsAffine (V : Y.Opens).toScheme := V.2
  have e : (⊤ : (V : Y.Opens).toScheme.Opens) ≤ (V : Y.Opens).ι ⁻¹ᵁ (V : Y.Opens) := by simp
  have h1 := A.comap_ideal_eq_map (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  have h2 := B.comap_ideal_eq_map (V : Y.Opens).ι V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h, h2] at h1
  have hbij := open_inclusion_app_top_bijective (V : Y.Opens) e
  have hbot : Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom
      (⊥ : Ideal Γ((V : Y.Opens).toScheme, ⊤)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp hbij.1
  have h3 := congrArg (Ideal.comap ((V : Y.Opens).ι.appLE (V : Y.Opens) ⊤ e).hom) h1
  rw [Ideal.comap_map_of_surjective _ hbij.2, Ideal.comap_map_of_surjective _ hbij.2, hbot,
    sup_bot_eq, sup_bot_eq] at h3
  exact h3.symm

private theorem exists_affine_open_mem_le {X : Scheme.{u}} (x : ↥X) (W : X.Opens)
    (hx : x ∈ W) : ∃ V : X.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨U, hU, hxU, hUW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hx
  exact ⟨⟨U, hU⟩, hxU, hUW⟩

private theorem exists_pow_mul_mem_of_basic_open {Y : Scheme.{u}} (U : Y.affineOpens)
    (f : Γ(Y, U.1)) (J : Ideal Γ(Y, U.1)) (x : Γ(Y, U.1))
    (hx : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
      J.map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom) :
    ∃ n : ℕ, f ^ n * x ∈ J := by
  have := U.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(Y, U.1) Γ(Y, Y.basicOpen f)) =
      (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hx
  obtain ⟨⟨⟨y, hy⟩, ⟨m, hm⟩⟩, hxy⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hx
  simp only at hxy
  rw [← map_mul] at hxy
  obtain ⟨⟨c, hc⟩, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(Y, Y.basicOpen f)).mp hxy
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hc
  refine ⟨b + a, ?_⟩
  simp only at hcc
  have h2 : f ^ (b + a) * x = f ^ b * y := by rw [← hcc]; ring
  rw [h2]
  exact J.mul_mem_left _ hy

theorem ideal_le_of_local_affine_le {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ y : ↥Y, ∃ U : Y.affineOpens, y ∈ U.1 ∧ A.ideal U ≤ B.ideal U) :
    A ≤ B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine of_affine_open_cover (P := fun W : Y.affineOpens => A.ideal W ≤ B.ideal W)
    (fun y : ↥Y => (h y).choose) ?_ U ?_ ?_ ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, (h y).choose_spec.1⟩
  · intro W f hW
    rw [← A.map_ideal_basicOpen W f, ← B.map_ideal_basicOpen W f]
    exact Ideal.map_mono hW
  · intro W s hSpanTop hs x hxA
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (B.ideal W) (s : Set Γ(Y, W.1)) hSpanTop x ?_
    rintro ⟨f, hf⟩
    have hmem : (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom x ∈
        (B.ideal W).map (Y.presheaf.map (homOfLE (Y.basicOpen_le f)).op).hom := by
      rw [B.map_ideal_basicOpen W f]
      refine hs ⟨f, Finset.mem_coe.mp hf⟩ ?_
      rw [← A.map_ideal_basicOpen W f]
      exact Ideal.mem_map_of_mem _ hxA
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_basic_open W f (B.ideal W) x hmem
    exact ⟨n, by simpa [smul_eq_mul] using hn⟩
  · intro y
    exact (h y).choose_spec.2

theorem deriv_pow_mul_le (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (n : ℕ) :
    derivIdealSheaf k q (F ^ (n + 1) * J) ≤ F ^ n * derivIdealSheaf k q J := by
  refine le_trans (derivIdealSheaf_mul_le k q (F ^ (n + 1)) J) (sup_le ?_ ?_)
  · exact ideal_sheaf_mul_mono2 (ideal_pow_antitone F (Nat.le_succ n)) le_rfl
  · calc J * derivIdealSheaf k q (F ^ (n + 1))
        ≤ J * (F ^ n * derivIdealSheaf k q F) :=
          ideal_sheaf_mul_mono2 le_rfl (derivIdealSheaf_pow_succ_le k q F n)
      _ = F ^ n * (J * derivIdealSheaf k q F) := mul_left_comm _ _ _
      _ ≤ F ^ n * derivIdealSheaf k q J :=
          ideal_sheaf_mul_mono2 le_rfl
            (le_trans (ideal_sheaf_mul_le_left2 J (derivIdealSheaf k q F))
              (le_derivIdealSheaf k q J))

theorem iterated_deriv_pow_mul_le (k : Type u) [Field k] [CharZero k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    (F J : Y.IdealSheafData) (m j : ℕ) (hj : j ≤ m) :
    iteratedDerivIdealSheaf k q j (F ^ m * J) ≤ F ^ (m - j) * iteratedDerivIdealSheaf k q j J := by
  revert hj
  induction j with
  | zero =>
    intro _
    rw [iteratedDerivIdealSheaf_zero, iteratedDerivIdealSheaf_zero, Nat.sub_zero]
  | succ j ih =>
    intro hj
    have hj' : j ≤ m := Nat.le_of_succ_le hj
    have h1 : m - j = (m - (j + 1)) + 1 := by omega
    rw [iteratedDerivIdealSheaf_succ, iteratedDerivIdealSheaf_succ]
    refine le_trans (derivIdealSheaf_monotone k q (ih hj')) ?_
    rw [h1]
    exact deriv_pow_mul_le k q F (iteratedDerivIdealSheaf k q j J) (m - (j + 1))

private theorem iterated_deriv_congr_structure_map (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (q q' : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    [LocallyOfFiniteType q'] (hq : q = q') (r : ℕ) (I : X.IdealSheafData) :
    iteratedDerivIdealSheaf k q r I = iteratedDerivIdealSheaf k q' r I := by
  subst hq
  rfl

theorem iterated_deriv_comap_on_iso_open (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (W : X.Opens)
    [IsIso (AlgebraicGeometry.morphismRestrict π W)] (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ W)
    (j : ℕ) (I : X.IdealSheafData) :
    ∃ V : X₁.affineOpens, x ∈ V.1 ∧ V.1 ≤ π ⁻¹ᵁ W ∧
      ((iteratedDerivIdealSheaf k p j I).comap π).ideal V =
        (iteratedDerivIdealSheaf k (π ≫ p) j (I.comap π)).ideal V := by
  obtain ⟨V, hxV, hVW⟩ := exists_affine_open_mem_le x (π ⁻¹ᵁ W) hx
  refine ⟨V, hxV, hVW, ?_⟩
  have hfac : (V : X₁.Opens).ι ≫ π
      = X₁.homOfLE hVW ≫ (AlgebraicGeometry.morphismRestrict π W ≫ W.ι) := by
    rw [morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have : IsOpenImmersion ((V : X₁.Opens).ι ≫ π) := by rw [hfac]; infer_instance
  have : AlgebraicGeometry.Smooth ((V : X₁.Opens).ι ≫ π) := inferInstance
  have hcomp : ∀ A : X.IdealSheafData,
      A.comap ((V : X₁.Opens).ι ≫ π) = (A.comap π).comap (V : X₁.Opens).ι := by
    intro A
    simp [Scheme.IdealSheafData.comap_comp]
  have hAssoc : ((V : X₁.Opens).ι ≫ π) ≫ p = (V : X₁.Opens).ι ≫ (π ≫ p) := Category.assoc _ _ _
  have h1 := iterated_deriv_ideal_sheaf_smooth_comap k p ((V : X₁.Opens).ι ≫ π) j I
  have h2 := iterated_deriv_ideal_sheaf_smooth_comap k (π ≫ p) (V : X₁.Opens).ι j (I.comap π)
  rw [hcomp I] at h1
  rw [iterated_deriv_congr_structure_map k (((V : X₁.Opens).ι ≫ π) ≫ p)
      ((V : X₁.Opens).ι ≫ (π ≫ p)) hAssoc j ((I.comap π).comap (V : X₁.Opens).ι)] at h1
  have key : ((iteratedDerivIdealSheaf k p j I).comap π).comap (V : X₁.Opens).ι
      = (iteratedDerivIdealSheaf k (π ≫ p) j (I.comap π)).comap (V : X₁.Opens).ι := by
    rw [← hcomp (iteratedDerivIdealSheaf k p j I), ← h1]
    exact h2
  exact ideal_eq_of_comap_inclusion_eq V key

theorem iterated_deriv_blowup_bound (k : Type u) [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁] (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) (I : X.IdealSheafData) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) (hj : j ≤ m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hDataZ hπ
    (iteratedDerivIdealSheaf k p j I).comap π ≤
      exceptionalIdeal π Z ^ (m - j) *
        iteratedDerivIdealSheaf k (π ≫ p) j (exceptionalPowerQuotient π Z I m hπ hI) := by
  have : AlgebraicGeometry.Smooth (π ≫ p) := smooth_blowup_of_normal_crossings hDataZ hπ
  refine ideal_le_of_local_affine_le ?_
  intro x
  by_cases hxs : π.base x ∈ Z.support
  · obtain ⟨U, hxU, n, c, a, S, -, -, -, hZU⟩ := hDataZ.exists_adapted_coordinates hxs
    obtain ⟨U₀, hU0Affine, hUZeroSubset⟩ := exists_affine_open_mem_le (π.base x) U hxU
    have hle : (U₀ : X.Opens) ≤ U := hUZeroSubset
    set c₀ := c.restrict2 hle with hc₀
    have hCoordIdeal : restrictIdeal2 Z (U₀ : X.Opens) = c₀.coordinateIdeal S := by
      rw [hc₀]
      exact restrict_coordinate_ideal_of_le hle c Z S hZU
    have hx' : x ∈ π ⁻¹ᵁ (U₀ : X.Opens) := hU0Affine
    obtain ⟨s, hs, hxB⟩ := exists_mem_coordinate_blowup_chart π c₀ S hπ hCoordIdeal x hx'
    set coverB := coordinateBlowupChart π c₀ S hπ hCoordIdeal s hs with hBc
    obtain ⟨V, hxV, hVLe⟩ := exists_affine_open_mem_le x coverB.domain hxB
    refine ⟨V, hxV, ?_⟩
    have hVLeDomain : (V : X₁.Opens) ≤ coverB.domain := hVLe
    have hVU : (V : X₁.Opens) ≤ π ⁻¹ᵁ (U₀ : X.Opens) := le_trans hVLeDomain coverB.domainLePreimage
    set coordsV := coverB.chart2.restrict2 hVLeDomain with hVAux4
    have hCoordRestrict : ∀ i : Fin n,
        coordsV.coord2 i = (X₁.presheaf.map (homOfLE hVLeDomain).op).hom (coverB.chart2.coord2 i) := by
      intro i
      rw [hVAux4]
      exact EtaleCoordinateChart.restrict_coord coverB.chart2 hVLeDomain i
    have hE : (exceptionalIdeal π Z).ideal V = Ideal.span {coordsV.coord2 s} := by
      have h1 : restrictIdeal2 (exceptionalIdeal π Z) (V : X₁.Opens) = coordsV.coordinateIdeal {s} := by
        rw [hVAux4]
        exact restrict_coordinate_ideal_of_le hVLeDomain coverB.chart2 (exceptionalIdeal π Z) {s}
          (coverB.restrict_exceptional_eq_coord_ideal Z hs hCoordIdeal)
      have h2 := EtaleCoordinateChart.ideal_eq_span_coords coordsV V.2 (exceptionalIdeal π Z) {s} h1
      simpa using h2
    have hPowerMulIdeal : ∀ (t : ℕ) (C : X₁.IdealSheafData),
        (exceptionalIdeal π Z ^ t * C).ideal V = Ideal.span {coordsV.coord2 s ^ t} * C.ideal V := by
      intro t C
      rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
      show (exceptionalIdeal π Z).ideal V ^ t * C.ideal V
        = Ideal.span {coordsV.coord2 s ^ t} * C.ideal V
      rw [hE, Ideal.span_singleton_pow]
    let algU0 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, (U₀ : X.Opens)) := c₀.algebra
    let algV : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X₁, (V : X₁.Opens)) := coordsV.algebra
    let algKU0 : Algebra k Γ(X, (U₀ : X.Opens)) := sectionsAlgebra4 k p (U₀ : X.Opens)
    let algKV : Algebra k Γ(X₁, (V : X₁.Opens)) := sectionsAlgebra4 k (π ≫ p) (V : X₁.Opens)
    have hSourceChart := c₀.is_scalar_tower
    have hTargetChart := coordsV.is_scalar_tower
    have hSourceAffine := c₀.algebra_formally_etale U₀.2
    have hTargetAffine := coordsV.algebra_formally_etale V.2
    let liftHom : Γ(X, (U₀ : X.Opens)) →ₐ[k] Γ(X₁, (V : X₁.Opens)) :=
      { (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom with
        commutes' := fun a => app_le_base_ring_hom_apply k p π _ _ hVU a }
    have hφ : ∀ y : Γ(X, (U₀ : X.Opens)), liftHom y
        = (X₁.presheaf.map (homOfLE hVLeDomain).op).hom
            ((π.appLE (U₀ : X.Opens) coverB.domain coverB.domainLePreimage).hom y) := by
      intro y
      show (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom y = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    have hMapIdeal : ∀ J : Ideal Γ(X, (U₀ : X.Opens)),
        Ideal.map liftHom J
          = Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom J := fun J => rfl
    have hCoordU0 : ∀ i : ULift.{u} (Fin n),
        @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algU0 i
          = c₀.coord2 i.down := by
      rintro ⟨i⟩
      exact c₀.algebra_coord_eq_chart_coord i
    have hCoordV : ∀ i : ULift.{u} (Fin n),
        @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV i
          = coordsV.coord2 i.down := by
      rintro ⟨i⟩
      exact coordsV.algebra_coord_eq_chart_coord i
    have hDistinguishedCoord :
        @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
          (ULift.up s) = coordsV.coord2 s := coordsV.algebra_coord_eq_chart_coord s
    have hOtherCoord : ∀ i ∈ liftedIndexSet n S, i ≠ (ULift.up s : ULift.{u} (Fin n)) →
        liftHom (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algU0 i)
          = @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV i *
            @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
              (ULift.up s) := by
      intro i hi his
      have hiDownNe : i.down ≠ s := fun hh => his (ULift.ext i (ULift.up s) hh)
      have hmem : i.down ∈ S := down_mem_of_mem_liftedIndexSet hi
      rw [hCoordU0 i, hCoordV i, hDistinguishedCoord]
      rw [hφ, coverB.appLE_coord_mem_center i.down hmem hiDownNe, map_mul, hCoordRestrict, hCoordRestrict]
    have hLiftCoord : liftHom (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algU0
          (ULift.up s))
        = @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
            (ULift.up s) := by
      rw [hCoordU0 (ULift.up s), hDistinguishedCoord]
      rw [hφ, coverB.appLE_coord_self, hCoordRestrict]
    have hout : ∀ i ∉ liftedIndexSet n S,
        liftHom (@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X, (U₀ : X.Opens)) _ algU0 i)
          = @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV i := by
      intro i hi
      have hiNotMem : i.down ∉ S := fun hh => hi ((mem_liftedIndexSet S i).mpr hh)
      rw [hCoordU0 i, hCoordV i]
      rw [hφ, coverB.appLE_coord_not_mem i.down hiNotMem, hCoordRestrict]
    have hsMem : (ULift.up s : ULift.{u} (Fin n)) ∈ liftedIndexSet n S := up_mem_liftedIndexSet hs
    have hnzd : @CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
        (ULift.up s) ∈ nonZeroDivisors Γ(X₁, (V : X₁.Opens)) := by
      rw [hDistinguishedCoord]
      exact coord_mem_non_zero_divisors V.2 coordsV s
    have hMapLe : Ideal.map liftHom (I.ideal U₀) ≤
        Ideal.span {(@CoordinateDerivations2.coord2 k _ (ULift.{u} (Fin n)) Γ(X₁, (V : X₁.Opens)) _ algV
          (ULift.up s)) ^ m} * (exceptionalPowerQuotient π Z I m hπ hI).ideal V := by
      have h1 : Ideal.map (π.appLE (U₀ : X.Opens) (V : X₁.Opens) hVU).hom (I.ideal U₀)
          ≤ (I.comap π).ideal V :=
        I.map_ideal_le_comap π U₀ V hVU
      rw [← exceptional_pow_mul_quotient π Z I m hπ hI,
        hPowerMulIdeal m (exceptionalPowerQuotient π Z I m hπ hI)] at h1
      rw [hDistinguishedCoord, hMapIdeal]
      exact h1
    have hDerivAux := CoordinateDerivations2.map_iteratedDerivIdeal_le_span_pow k (ULift.{u} (Fin n))
      Γ(X, (U₀ : X.Opens)) Γ(X₁, (V : X₁.Opens)) liftHom (liftedIndexSet n S) (ULift.up s)
      hOtherCoord hLiftCoord hout hsMem hnzd (I.ideal U₀) ((exceptionalPowerQuotient π Z I m hπ hI).ideal V) m hMapLe j hj
    rw [hDistinguishedCoord] at hDerivAux
    rw [(iteratedDerivIdealSheaf k p j I).comap_ideal_eq_map π U₀ V hVU,
      iteratedDerivIdealSheaf_ideal,
      hPowerMulIdeal (m - j) (iteratedDerivIdealSheaf k (π ≫ p) j (exceptionalPowerQuotient π Z I m hπ hI)),
      iteratedDerivIdealSheaf_ideal, ← hMapIdeal]
    exact hDerivAux
  · have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
      blowup_iso_off_center X X₁ π Z hπ
    have hx : x ∈ π ⁻¹ᵁ Z.support.compl := by exact hxs
    obtain ⟨V, hxV, hVW, heq⟩ :=
      iterated_deriv_comap_on_iso_open k p π Z.support.compl x hx j I
    refine ⟨V, hxV, ?_⟩
    rw [heq]
    have h2 := iterated_deriv_pow_mul_le k (π ≫ p) (exceptionalIdeal π Z)
      (exceptionalPowerQuotient π Z I m hπ hI) m j hj
    rw [exceptional_pow_mul_quotient π Z I m hπ hI] at h2
    exact Scheme.IdealSheafData.le_def.mp h2 V

theorem iterated_deriv_le_center_pow (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z I : X.IdealSheafData) (E : List X.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E) (m : ℕ)
    (hI : I ≤ Z ^ m) (j : ℕ) :
    iteratedDerivIdealSheaf k p j I ≤ Z ^ (m - j) :=
  le_center_pow_of_order_locus p Z (iteratedDerivIdealSheaf k p j I) E hDataZ (m - j)
    (Set.Subset.trans (support_subset_order_locus_of_le_pow Z I m hI)
      (order_locus_subset_iterated_deriv k p I j m))

end SchemeGeometry
