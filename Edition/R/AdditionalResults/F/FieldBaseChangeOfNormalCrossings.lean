/- Reading edition
Pulls back étale coordinate charts along field extensions and uses their coordinate
formulas to preserve simple normal crossings and normal crossings of centers with
boundaries.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

section ImportedGeneralCase

variable {k K : Type u} [Field k] [Field K] {φ : CommRingCat.of k ⟶ CommRingCat.of K}
  {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of K)}
  {f : Y ⟶ X}

theorem affine_hom_of_spec_map_pullback (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.IsAffineHom f := by
  have hφ : AlgebraicGeometry.IsAffineHom (Spec.map φ) := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsAffineHom) hsq hφ

theorem smooth_of_spec_map_pullback [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.Smooth q := by
  have hp : AlgebraicGeometry.Smooth p := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Smooth)
    hsq.flip hp

def pullbackChartCoords (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) :
    ULift.{u} (Fin m) → Γ(↑(g ⁻¹ᵁ U), ⊤) :=
  fun i => (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.coord2 i.down))

theorem pullback_chart_coords_apply (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (i : ULift.{u} (Fin m)) :
    pullbackChartCoords g c i =
      (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.coord2 i.down)) :=
  rfl

private theorem presheaf_map_endo_eq_id {Z : Scheme.{u}} {A : (Z.Opens)ᵒᵖ} (g : A ⟶ A) :
    Z.presheaf.map g = 𝟙 _ := by
  obtain rfl : g = 𝟙 A := Subsingleton.elim g (𝟙 A)
  exact Z.presheaf.map_id A

private theorem app_le_top_eq_app_top3 {Z W : Scheme.{u}} (g : Z ⟶ W)
    (e : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) : g.appLE ⊤ ⊤ e = g.appTop := by
  have h1 : Z.presheaf.map (homOfLE e).op = 𝟙 Γ(Z, ⊤) := presheaf_map_endo_eq_id _
  calc g.appLE ⊤ ⊤ e = g.app ⊤ ≫ Z.presheaf.map (homOfLE e).op := rfl
    _ = g.appTop := by rw [h1]; exact Category.comp_id _

private theorem inclusion_app_le_eq_top_iso_inv2 {Z : Scheme.{u}} (A : Z.Opens)
    (e : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A) : A.ι.appLE A ⊤ e = A.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel _ _ _

private theorem app_le_comp_app_le {X₁ X₂ X₃ : Scheme.{u}} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
    {A : X₃.Opens} {B : X₂.Opens} {C : X₁.Opens} (e₁ : B ≤ b ⁻¹ᵁ A) (e₂ : C ≤ a ⁻¹ᵁ B)
    (e₃ : C ≤ (a ≫ b) ⁻¹ᵁ A) :
    b.appLE A B e₁ ≫ a.appLE B C e₂ = (a ≫ b).appLE A C e₃ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem app_top_top_iso_inv_of_comm_sq {Z W : Scheme.{u}} (g : Z ⟶ W) {A : W.Opens}
    {B : Z.Opens} (e : B ≤ g ⁻¹ᵁ A) (r : B.toScheme ⟶ A.toScheme) (hr : r ≫ A.ι = B.ι ≫ g)
    (x : Γ(W, A)) :
    r.appTop.hom (A.topIso.inv.hom x) = B.topIso.inv.hom ((g.appLE A B e).hom x) := by
  have eA : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A := by intro z _; exact z.2
  have eB : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := by intro z _; exact z.2
  have hTopLePreimage : (⊤ : B.toScheme.Opens) ≤ r ⁻¹ᵁ (⊤ : A.toScheme.Opens) := by simp
  have hTopLePreimage2 : (⊤ : B.toScheme.Opens) ≤ (B.ι ≫ g) ⁻¹ᵁ A := by intro z _; exact e z.2
  have hTopLePreimageR : (⊤ : B.toScheme.Opens) ≤ (r ≫ A.ι) ⁻¹ᵁ A := by rw [hr]; exact hTopLePreimage2
  have hgen : ∀ m₁ m₂ : B.toScheme ⟶ W, m₁ = m₂ →
      ∀ (k₁ : (⊤ : B.toScheme.Opens) ≤ m₁ ⁻¹ᵁ A) (k₂ : (⊤ : B.toScheme.Opens) ≤ m₂ ⁻¹ᵁ A),
        m₁.appLE A ⊤ k₁ = m₂.appLE A ⊤ k₂ := by
    rintro m₁ m₂ rfl _ _
    rfl
  have key : A.topIso.inv ≫ r.appTop = g.appLE A B e ≫ B.topIso.inv := by
    rw [← inclusion_app_le_eq_top_iso_inv2 A eA, ← inclusion_app_le_eq_top_iso_inv2 B eB,
      ← app_le_top_eq_app_top3 r hTopLePreimage, app_le_comp_app_le r A.ι eA hTopLePreimage hTopLePreimageR,
      app_le_comp_app_le B.ι g e eB hTopLePreimage2]
    exact hgen _ _ hr hTopLePreimageR hTopLePreimage2
  have h2 := congrArg (fun ψ : Γ(W, A) ⟶ Γ(B.toScheme, ⊤) => ψ.hom x) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

theorem etale_pullback_chart_map (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pullbackChartCoords f c)) := by
  have hRestrictComm : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
  have hRestrictPullback : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have hRestrictPullback2 : IsPullback ((f ⁻¹ᵁ U).ι ≫ q) (f ∣_ U) (Spec.map φ) (U.ι ≫ p) :=
    hRestrictPullback.flip.paste_horiz hsq
  have hHomOfVector : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pullbackChartCoords f c)
      ≫ affineSpaceProjection2 K m = (f ⁻¹ᵁ U).ι ≫ q := AffineSpace.homOfVector_over _ _
  have hmo : AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) ≫ affineSpaceProjection2 k m
      = affineSpaceProjection2 K m ≫ Spec.map φ := by simp
  have clippedSquare : IsPullback (affineSpaceProjection2 K m)
      (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) (Spec.map φ) (affineSpaceProjection2 k m) :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) (Spec.map φ)).flip
  have hL2 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pullbackChartCoords f c)
        ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) ≫ affineSpaceProjection2 k m
      = (f ⁻¹ᵁ U).ι ≫ q ≫ Spec.map φ := by
    rw [Category.assoc, hmo, ← Category.assoc, hHomOfVector, Category.assoc]
  have hCompEq : ((f ∣_ U) ≫ c.map) ≫ affineSpaceProjection2 k m = (f ⁻¹ᵁ U).ι ≫ f ≫ p := by
    rw [Category.assoc, c.map_comp2, ← Category.assoc, hRestrictComm, Category.assoc]
  have hHomOfVector2 : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pullbackChartCoords f c)
      ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) = (f ∣_ U) ≫ c.map := by
    refine AffineSpace.hom_ext ?_ ?_
    · refine hL2.trans ?_
      rw [hsq.w]
      exact hCompEq.symm
    · intro i
      have hAppTop : (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = AffineSpace.coord (Spec (CommRingCat.of K)) i := by simp
      have hHomVectorEq : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q)
            (pullbackChartCoords f c)).appTop.hom
              (AffineSpace.coord (Spec (CommRingCat.of K)) i)
          = pullbackChartCoords f c i :=
        AffineSpace.homOfVector_appTop_coord _ _ i
      have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = U.topIso.inv.hom (c.coord2 i.down) := by
        rw [EtaleCoordinateChart.coord_def]
        exact (CommRingCat.inv_hom_apply ..).symm
      simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply]
      rw [hAppTop, hHomVectorEq, hc, pullback_chart_coords_apply]
      exact (app_top_top_iso_inv_of_comm_sq (A := U) (B := f ⁻¹ᵁ U) f le_rfl (f ∣_ U) hRestrictComm
        (c.coord2 i.down)).symm
  have hVectorPullback : IsPullback
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pullbackChartCoords f c)
        ≫ affineSpaceProjection2 K m) (f ∣_ U) (Spec.map φ) (c.map ≫ affineSpaceProjection2 k m) := by
    rw [hHomOfVector, c.map_comp2]
    exact hRestrictPullback2
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Etale) (hVectorPullback.of_right hHomOfVector2 clippedSquare).flip c.etale2

def EtaleCoordinateChart.baseChange9 {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) : EtaleCoordinateChart q (f ⁻¹ᵁ U) m :=
  EtaleCoordinateChart.ofVector q (f ⁻¹ᵁ U) (pullbackChartCoords f c)
    (etale_pullback_chart_map hsq c)

theorem EtaleCoordinateChart.base_change_map {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.baseChange9 hsq).map =
      AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pullbackChartCoords f c) :=
  EtaleCoordinateChart.power_coordinate_map_map q (f ⁻¹ᵁ U) (pullbackChartCoords f c)
    (etale_pullback_chart_map hsq c)

private theorem top_iso_inv_comp_res_le_app_top {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ (g.resLE U V hgU).appTop = g.appLE U V hgU ≫ V.topIso.inv := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

private theorem res_le_app_top_top_iso_inv_apply {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) (x : Γ(A, U)) :
    (g.resLE U V hgU).appTop.hom (U.topIso.inv.hom x)
      = V.topIso.inv.hom ((g.appLE U V hgU).hom x) := by
  have h := congrArg (fun u : Γ(A, U) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom u x)
    (top_iso_inv_comp_res_le_app_top g hgU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h

theorem EtaleCoordinateChart.base_change_map_comp_affine_space_map {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.baseChange9 hsq).map ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) =
      f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map := by
  rw [EtaleCoordinateChart.base_change_map c hsq]
  apply AffineSpace.hom_ext
  · simp [hsq.w, EtaleCoordinateChart.map_comp2]
  · intro i
    have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = U.topIso.inv.hom (c.coord2 i.down) := by
      rw [EtaleCoordinateChart.coord_def]
      exact (CommRingCat.inv_hom_apply ..).symm
    have hL : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (pullbackChartCoords f c) ≫
          AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = pullbackChartCoords f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hR : (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = pullbackChartCoords f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [hc, pullback_chart_coords_apply]
      exact res_le_app_top_top_iso_inv_apply f le_rfl (c.coord2 i.down)
    exact hL.trans hR.symm

@[simp] theorem EtaleCoordinateChart.base_change_coord {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hsq : IsPullback q f (Spec.map φ) p) (j : Fin m) :
    (c.baseChange9 hsq).coord2 j = (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.coord2 j) := by
  have h1 := AffineSpace.homOfVector_appTop_coord ((f ⁻¹ᵁ U).ι ≫ q) (pullbackChartCoords f c)
    (ULift.up j : ULift.{u} (Fin m))
  rw [EtaleCoordinateChart.coord_def, EtaleCoordinateChart.base_change_map, h1,
    pullback_chart_coords_apply f c (ULift.up j : ULift.{u} (Fin m))]
  exact CommRingCat.hom_inv_apply ..

private theorem presheaf_map_comp_apply_eq {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ}
    (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ D) (g₄ : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x) := by
  have h1 : (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map (g₁ ≫ g₂)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x)
      = (Z.presheaf.map (g₃ ≫ g₄)).hom x := by
    rw [Functor.map_comp]; rfl
  rw [h1, h2, AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel Z (g₁ ≫ g₂) (g₃ ≫ g₄)]

private theorem app_le_eq_comp_restriction {Z W : Scheme.{u}} (g : Z ⟶ W) (A : W.Opens)
    (B C : Z.Opens) (e : B ≤ g ⁻¹ᵁ A) (hCB : C ≤ B) (hCA : C ≤ g ⁻¹ᵁ A) :
    g.appLE A C hCA = g.appLE A B e ≫ Z.presheaf.map (homOfLE hCB).op := by
  have hL : g.appLE A C hCA = g.app A ≫ Z.presheaf.map (homOfLE hCA).op := rfl
  have hR : g.appLE A B e = g.app A ≫ Z.presheaf.map (homOfLE e).op := rfl
  have hPresheafMap : Z.presheaf.map ((homOfLE e).op ≫ (homOfLE hCB).op)
      = Z.presheaf.map (homOfLE hCA).op :=
    AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel _ _ _
  rw [hL, hR, Category.assoc, ← Functor.map_comp, hPresheafMap]

theorem exists_affine_chart_of_pullback (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : ↥Y) (hy : f.base y ∈ U) :
    ∃ (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (c' : EtaleCoordinateChart q V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m, c'.coord2 j = (f.appLE U V hV).hom (c.coord2 j) := by
  have hyMemPreimage : y ∈ (f ⁻¹ᵁ U : Y.Opens) := hy
  obtain ⟨V, hVAffine2, hyV, hVSubPreimage⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hyMemPreimage
  have hV : V ≤ f ⁻¹ᵁ U := hVSubPreimage
  refine ⟨V, hV, (c.baseChange9 hsq).restrict2 hV, hVAffine2, hyV, fun j => ?_⟩
  have happ : f.appLE U V hV
      = f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ Y.presheaf.map (homOfLE hV).op :=
    app_le_eq_comp_restriction f U (f ⁻¹ᵁ U) V le_rfl hV hV
  have h2 : (f.appLE U V hV).hom (c.coord2 j)
      = (Y.presheaf.map (homOfLE hV).op).hom
          ((f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.coord2 j)) := by
    rw [happ]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [EtaleCoordinateChart.restrict_coord (c.baseChange9 hsq) hV j,
    EtaleCoordinateChart.base_change_coord c hsq j]
  exact h2.symm

private theorem restrict_top_of_ideal_top {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    restrictIdeal2 D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  apply AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine
  rw [restrict_ideal_eq_comap,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD, Ideal.map_top]
  simp

private theorem ideal_eq_top_of_restrict_ideal_eq_top {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : restrictIdeal2 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  have hD' : D.comap V.ι = ⊤ := by
    rw [← restrict_ideal_eq_comap]
    exact hD
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD']
    simp
  rw [inclusion_app_le_eq_top_iso_inv2] at h1
  have hCompId : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  have h2 : Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    rw [Ideal.map_map, hCompId, Ideal.map_id]
  rw [h1, Ideal.map_top] at h2
  exact h2.symm

theorem normal_crossings_at_of_pullback (hsq : IsPullback q f (Spec.map φ) p)
    (E : List X.IdealSheafData) (y : ↥Y) (hy : HasNormalCrossingsAt p E (f.base y)) :
    HasNormalCrossingsAt q (E.map fun D => D.comap f) y := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hy.exists_adapted_coordinates
  obtain ⟨W, hW, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', hVAffine2, hyV, hCoordEq31⟩ :=
    exists_affine_chart_of_pullback hsq (c.restrict2 hWU) y hxW
  refine normal_crossings_at_of_chart ⟨V, hyV, m, c', a, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    simp only [List.length_map] at hi hj
    exact hinj i hi j hj t h1 h2
  · intro i hi hai
    have hiLtLength2 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hiLtLength2).comap f := by simp
    rw [hgi]
    have h1 : restrictIdeal2 (E[i]'hiLtLength2) W = ⊤ :=
      restrict_ideal_top_of_le (E[i]'hiLtLength2) hWU (hnone i hiLtLength2 hai)
    have h2 : (E[i]'hiLtLength2).ideal ⟨W, hW⟩ = ⊤ :=
      ideal_eq_top_of_restrict_ideal_eq_top hW (E[i]'hiLtLength2) h1
    refine restrict_top_of_ideal_top hVAffine2 ((E[i]'hiLtLength2).comap f) ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map (E[i]'hiLtLength2) f
      ⟨W, hW⟩ ⟨V, hVAffine2⟩ hVW, h2, Ideal.map_top]
  · intro i hi t hai
    have hiLtLength2 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hiLtLength2).comap f := by simp
    rw [hgi]
    have h1 : restrictIdeal2 (E[i]'hiLtLength2) W = (c.restrict2 hWU).coordinateIdeal {t} :=
      restrict_coordinate_ideal_of_le hWU c (E[i]'hiLtLength2) {t} (hsome i hiLtLength2 t hai)
    have h2 : (E[i]'hiLtLength2).ideal ⟨W, hW⟩
        = Ideal.span ((c.restrict2 hWU).coord2 '' ((({t} : Finset (Fin m))) : Set (Fin m))) :=
      EtaleCoordinateChart.ideal_eq_span_coords (c.restrict2 hWU) hW (E[i]'hiLtLength2) {t} h1
    refine restrict_ideal_eq_of_span_coordinates hVAffine2 c' ((E[i]'hiLtLength2).comap f) {t} ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_span_image (E[i]'hiLtLength2) f
      ⟨W, hW⟩ ⟨V, hVAffine2⟩ hVW _ h2]
    congr 1
    rw [Set.image_image]
    exact Set.image_congr fun j _ => (hCoordEq31 j).symm

theorem smooth_cartier_member_of_pullback [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    IsSmoothEffectiveCartierDivisor q (D.comap f) := by
  obtain ⟨i, hi, hDEq⟩ := List.mem_iff_getElem.1 hD
  refine smooth_cartier_of_local_coordinate (D.comap f) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ :=
    (((simple_normal_crossings_iff p E).1 hE).2 (f.base y)).exists_adapted_coordinates
  obtain ⟨W, hWAffine3, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', hVAffine2, hyV, hCoordEq31⟩ :=
    exists_affine_chart_of_pullback hsq (c.restrict2 hWU) y hxW
  have hcomap : (D.comap f).ideal ⟨V, hVAffine2⟩
      = Ideal.map (f.appLE W V hVW).hom (D.ideal ⟨W, hWAffine3⟩) :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map D f ⟨W, hWAffine3⟩
      ⟨V, hVAffine2⟩ hVW
  refine ⟨V, hyV, m, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [hDEq] at h1
      have h2 : restrictIdeal2 D W = ⊤ := restrict_ideal_top_of_le D hWU h1
      have h3 : D.ideal ⟨W, hWAffine3⟩ = ⊤ := ideal_eq_top_of_restrict_ideal_eq_top hWAffine3 D h2
      rw [h3, Ideal.map_top] at hcomap
      exact restrict_top_of_ideal_top hVAffine2 (D.comap f) hcomap
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h1 := hsome i hi t hai
      rw [hDEq] at h1
      have h2 : restrictIdeal2 D W = (c.restrict2 hWU).coordinateIdeal {t} :=
        restrict_coordinate_ideal_of_le hWU c D {t} h1
      have h3 : D.ideal ⟨W, hWAffine3⟩
          = Ideal.span ((c.restrict2 hWU).coord2 '' ((({t} : Finset (Fin m)) : Finset (Fin m)) :
              Set (Fin m))) :=
        EtaleCoordinateChart.ideal_eq_span_coords (c.restrict2 hWU) hWAffine3 D {t} h2
      refine restrict_ideal_eq_of_span_coordinates hVAffine2 c' (D.comap f) {t} ?_
      rw [hcomap, h3, Ideal.map_span, Set.image_image]
      exact congrArg Ideal.span (Set.image_congr fun j _ => (hCoordEq31 j).symm)

theorem simple_normal_crossings_of_pullback [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    IsSimpleNormalCrossings q (E.map fun D => D.comap f) := by
  rw [simple_normal_crossings_iff]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, hDZeroMem, rfl⟩ := hD
    exact smooth_cartier_member_of_pullback hsq E hE D₀ hDZeroMem
  · intro y
    exact normal_crossings_at_of_pullback hsq E y
      (((simple_normal_crossings_iff p E).1 hE).2 (f.base y))

private theorem restrict_ideal_comap_eq_top_of_eq_top {A B : Scheme.{u}} (g : A ⟶ B) {W : B.Opens}
    (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ W)
    (D : B.IdealSheafData) (hD : restrictIdeal2 D W = ⊤) :
    restrictIdeal2 (D.comap g) V = ⊤ := by
  refine restrict_top_of_ideal_top hV (D.comap g) ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    ideal_eq_top_of_restrict_ideal_eq_top hW D hD, Ideal.map_top]

private theorem restrict_comap_eq_coordinate_ideal {A B : Scheme.{u}} {targetField2 sourceField : Type u} [Field targetField2]
    [Field sourceField] {pB : B ⟶ Spec (CommRingCat.of targetField2)} {structA : A ⟶ Spec (CommRingCat.of sourceField)}
    (g : A ⟶ B) {W : B.Opens} (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ W) {n : ℕ} (targetChart : EtaleCoordinateChart pB W n) (sourceChart : EtaleCoordinateChart structA V n)
    (hCoordEq31 : ∀ j : Fin n, sourceChart.coord2 j = (g.appLE W V e).hom (targetChart.coord2 j))
    (D : B.IdealSheafData) (T : Finset (Fin n)) (hD : restrictIdeal2 D W = targetChart.coordinateIdeal T) :
    restrictIdeal2 (D.comap g) V = sourceChart.coordinateIdeal T := by
  have hIdealSpan : D.ideal ⟨W, hW⟩ = Ideal.span (targetChart.coord2 '' (T : Set (Fin n))) :=
    EtaleCoordinateChart.ideal_eq_span_coords targetChart hW D T hD
  refine restrict_ideal_eq_of_span_coordinates hV sourceChart (D.comap g) T ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    hIdealSpan, Ideal.map_span, Set.image_image]
  exact congrArg Ideal.span (Set.image_congr fun j _ => (hCoordEq31 j).symm)

theorem center_normal_crossings_of_pullback (hsq : IsPullback q f (Spec.map φ) p)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E) :
    CenterHasNormalCrossings q (Z.comap f) (E.map fun D => D.comap f) := by
  refine center_normal_crossings_of_charts ?_
  intro y hy
  have hx : f.base y ∈ Z.support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := hDataZ.exists_adapted_coordinates hx
  obtain ⟨W, hWAffine3, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVLeW, c', hVAffine2, hyV, hCoordEq31⟩ :=
    exists_affine_chart_of_pullback hsq (c.restrict2 hWU) y hxW
  refine ⟨V, hyV, m, c', a, S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    exact hinj i (by simpa using hi) j (by simpa using hj) t h1 h2
  · intro i hi hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact restrict_ideal_comap_eq_top_of_eq_top f hWAffine3 hVAffine2 hVLeW _
      (restrict_ideal_top_of_le _ hWU (hnone i hi' hai))
  · intro i hi t hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact restrict_comap_eq_coordinate_ideal f hWAffine3 hVAffine2 hVLeW (c.restrict2 hWU) c' hCoordEq31 _ {t}
      (restrict_coordinate_ideal_of_le hWU c _ {t} (hsome i hi' t hai))
  · exact restrict_comap_eq_coordinate_ideal f hWAffine3 hVAffine2 hVLeW (c.restrict2 hWU) c' hCoordEq31 Z S
      (restrict_coordinate_ideal_of_le hWU c Z S hZU)

end ImportedGeneralCase

section Chosen

theorem field_base_change_is_pullback {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    IsPullback (pullback.snd p (Spec.map φ)) (pullback.fst p (Spec.map φ)) (Spec.map φ) p :=
  (IsPullback.of_hasPullback p (Spec.map φ)).flip

theorem smooth_field_base_change {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    AlgebraicGeometry.Smooth (pullback.snd p (Spec.map φ)) :=
  smooth_of_spec_map_pullback (field_base_change_is_pullback p φ)

theorem exists_affine_chart_field_base_change {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : ↥(pullback p (Spec.map φ)))
    (hy : (pullback.fst p (Spec.map φ)).base y ∈ U) :
    ∃ (V : (pullback p (Spec.map φ)).Opens) (hV : V ≤ pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (c' : EtaleCoordinateChart (pullback.snd p (Spec.map φ)) V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.coord2 j = ((pullback.fst p (Spec.map φ)).appLE U V hV).hom (c.coord2 j) :=
  exists_affine_chart_of_pullback (field_base_change_is_pullback p φ) c y hy

theorem normal_crossings_at_field_base_change {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (y : ↥(pullback p (Spec.map φ)))
    (hy : HasNormalCrossingsAt p E ((pullback.fst p (Spec.map φ)).base y)) :
    HasNormalCrossingsAt (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) y :=
  normal_crossings_at_of_pullback (field_base_change_is_pullback p φ) E y hy

theorem simple_normal_crossings_base_change {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    IsSimpleNormalCrossings (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  simple_normal_crossings_of_pullback (field_base_change_is_pullback p φ) E hE

theorem smooth_cartier_member_base_change {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    IsSmoothEffectiveCartierDivisor (pullback.snd p (Spec.map φ)) (D.comap (pullback.fst p (Spec.map φ))) :=
  smooth_cartier_member_of_pullback (field_base_change_is_pullback p φ) E hE D hD

theorem center_normal_crossings_base_change {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E) :
    CenterHasNormalCrossings (pullback.snd p (Spec.map φ)) (Z.comap (pullback.fst p (Spec.map φ)))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  center_normal_crossings_of_pullback (field_base_change_is_pullback p φ) Z E hDataZ

end Chosen

end SchemeGeometry
