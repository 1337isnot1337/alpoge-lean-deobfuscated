/- Reading edition
Extends Jacobian coordinates locally along smooth morphisms and uses the extended charts
to preserve simple normal crossings boundaries and normal crossings of centers.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleChartAlgebraOnAffineOpens
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.F.FormallyEtaleCoordinateExtension
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.L.LocalEtaleFactorizationsOfSmoothMaps
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace SchemeGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

private theorem restrict_twice_eq_of_parallel {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ} (f : A ⟶ B)
    (g : B ⟶ C) (f' : A ⟶ D) (g' : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x) := by
  have h1 : (Z.presheaf.map g).hom ((Z.presheaf.map f).hom x)
      = (Z.presheaf.map (f ≫ g)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g').hom ((Z.presheaf.map f').hom x)
      = (Z.presheaf.map (f' ≫ g')).hom x := by
    rw [Functor.map_comp]; rfl
  have h3 : Z.presheaf.map (f ≫ g) = Z.presheaf.map (f' ≫ g') := by
    apply Scheme.presheaf_map_eq_of_parallel
  rw [h1, h2, h3]

private theorem top_iso_hom_inv_apply {Z : Scheme.{u}} (V : Z.Opens) (x : Γ(Z, V)) :
    V.topIso.hom.hom (V.topIso.inv.hom x) = x :=
  V.topIso.commRingCatIsoToRingEquiv.right_inv x

private theorem app_le_top_eq_top_iso_inv {Z : Scheme.{u}} (V : Z.Opens) :
    V.ι.appLE V ⊤ (by simp) = V.topIso.inv := by
  simp
  apply Scheme.presheaf_map_eq_of_parallel

private theorem app_le_factor_through_restriction (f : Y ⟶ X) {U W : X.Opens} {V : Y.Opens} (hWU : W ≤ U)
    (e : V ≤ f ⁻¹ᵁ W) (hVU : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V hVU = X.presheaf.map (homOfLE hWU).op ≫ f.appLE W V e := by
  rw [Scheme.Hom.map_appLE]

private theorem etale_comp_ring_equiv {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (e : A ≃+* B) (hf : f.Etale) : (f.comp e.toRingHom).Etale :=
  RingHom.Etale.respectsIso.2 f e hf

private def uliftFinSumEquiv2 (m d : ℕ) :
    ULift.{u} (Fin (m + d)) ≃ ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d) :=
  Equiv.ulift.trans (finSumFinEquiv.symm.trans (Equiv.sumCongr Equiv.ulift.symm Equiv.ulift.symm))

private theorem ulift_fin_sum_equiv_cast_add (m d : ℕ) (j : Fin m) :
    uliftFinSumEquiv2 m d (ULift.up (Fin.castAdd d j)) = Sum.inl (ULift.up j) := by
  simp [uliftFinSumEquiv2]

private theorem etale_of_formal_etale_finite_pres {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (h1 : @Algebra.FormallyEtale A B _ _ f.toAlgebra)
    (h2 : @Algebra.FinitePresentation A B _ _ f.toAlgebra) : f.Etale :=
  @Algebra.Etale.mk A B _ _ f.toAlgebra h1 h2

private theorem eq_top_of_map_eq_top_of_retraction {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (g : B →+* A) (hgf : ∀ x, g (f x) = x) (I : Ideal A) (hI : Ideal.map f I = ⊤) : I = ⊤ := by
  have h2 : Ideal.map g (Ideal.map f I) = I := by
    rw [Ideal.map_map]
    have hc : g.comp f = RingHom.id A := RingHom.ext hgf
    rw [hc, Ideal.map_id]
  rw [hI, Ideal.map_top] at h2
  exact h2.symm

private theorem restrict_ideal_top_of_affine_top {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    restrictIdeal2 D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [restrict_ideal_eq_comap,
    Scheme.IdealSheafData.comap_ideal_eq_map D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1,
    hD, Ideal.map_top]
  simp

private theorem affine_ideal_top_of_restrict_top {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : restrictIdeal2 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by simp
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_ideal_eq_map D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, ← restrict_ideal_eq_comap, hD]
    simp
  rw [app_le_top_eq_top_iso_inv] at h1
  exact eq_top_of_map_eq_top_of_retraction _ V.topIso.hom.hom (top_iso_hom_inv_apply V) _ h1

private theorem finite_type_sections_smooth_comp (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {V : Y.Opens} (hV : IsAffineOpen V) :
    @Algebra.FiniteType k Γ(Y, V) _ _ (sectionsAlgebra4 k (h ≫ p) V) :=
  @finiteType_sections_of_affine k _ Y (h ≫ p) _ ⟨V, hV⟩ (sectionsAlgebra4 k (h ≫ p) V)
    (algebraMap_sectionAlgebra k (h ≫ p) V)

private theorem exists_etale_polynomial_extension (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    {W : X.Opens} (hW : IsAffineOpen W) {m : ℕ} (chartW : EtaleCoordinateChart p W m)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : V ≤ h ⁻¹ᵁ W) {d : ℕ}
    (g : V.toScheme ⟶ AffineSpace (ULift.{u} (Fin d)) W.toScheme) (hEtale8 : Etale g)
    (hg : g ≫ (AffineSpace (ULift.{u} (Fin d)) W.toScheme ↘ W.toScheme) = h.resLE W V e) :
    ∃ ψ : MvPolynomial (ULift.{u} (Fin (m + d))) k →+* Γ(Y, V),
      ψ.Etale ∧ (∀ a : k, ψ (MvPolynomial.C a) = baseRingHom2 k (h ≫ p) V a) ∧
        ∀ j : Fin m, ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j)))
          = (h.appLE W V e).hom (chartW.coord2 j) := by
  have := hEtale8
  let _ : Algebra k Γ(X, W) := sectionsAlgebra4 k p W
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := chartW.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) := chartW.is_scalar_tower
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, W) :=
    chartW.algebra_formally_etale hW
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) := chartAlgebra4 hW g
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    chartAlgebra_ringHom_etale hW hV g
  set χ : MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k →+* Γ(Y, V) :=
    (chartEvalHom hW g).comp
      (CoordinateDerivations2.extendCoordsAlgHom k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)).toRingHom
    with hChiDef
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) := χ.toAlgebra
  let _ := CoordinateDerivations2.extendCoordsAlgebra k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
  have : IsScalarTower (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      (MvPolynomial (ULift.{u} (Fin d)) Γ(X, W)) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [CoordinateDerivations2.extendCoords_algebraMap_apply]
      rfl)
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) :=
    CoordinateDerivations2.formallyEtale_comp_extendCoords k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
      Γ(Y, V)
  have hConstEq3 : ∀ a : k, χ (MvPolynomial.C a) = baseRingHom2 k (h ≫ p) V a := by
    intro a
    have hc := (CoordinateDerivations2.extendCoordsAlgHom k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
      Γ(X, W)).commutes a
    rw [MvPolynomial.algebraMap_eq] at hc
    have h1 : CoordinateDerivations2.extendCoordsAlgHom k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.C a) = MvPolynomial.C (baseRingHom2 k p W a) := by
      rw [hc, MvPolynomial.algebraMap_apply, algebraMap_sectionAlgebra]
    rw [hChiDef]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, chartEvalHom_C hW h e g hg, app_le_base_ring_hom_apply]
  have hChiX : ∀ j : Fin m, χ (MvPolynomial.X (Sum.inl (ULift.up j)))
      = (h.appLE W V e).hom (chartW.coord2 j) := by
    intro j
    have h1 : CoordinateDerivations2.extendCoordsAlgHom k (ULift.{u} (Fin m)) (ULift.{u} (Fin d)) Γ(X, W)
        (MvPolynomial.X (Sum.inl (ULift.up j)))
        = MvPolynomial.C (CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) Γ(X, W)
            (ULift.up j)) := by
      rw [← CoordinateDerivations2.extendCoords_algebraMap_apply]
      exact CoordinateDerivations2.extendCoords_algebraMap_X_inl k (ULift.{u} (Fin m)) (ULift.{u} (Fin d))
        Γ(X, W) (ULift.up j)
    rw [hChiDef]
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [h1, chartW.algebra_coord_eq_chart_coord j, chartEvalHom_C hW h e g hg]
  let _ : Algebra k Γ(Y, V) := sectionsAlgebra4 k (h ≫ p) V
  have : Algebra.FiniteType k Γ(Y, V) := finite_type_sections_smooth_comp p h hV
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      rw [algebraMap_sectionAlgebra, MvPolynomial.algebraMap_eq]
      exact (hConstEq3 a).symm)
  have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k
      (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) Γ(Y, V)
  have : IsNoetherianRing (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k) :=
    inferInstance
  have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin m) ⊕ ULift.{u} (Fin d)) k)
      Γ(Y, V) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hEtale : χ.Etale := etale_of_formal_etale_finite_pres χ inferInstance inferInstance
  refine ⟨χ.comp (MvPolynomial.renameEquiv k (uliftFinSumEquiv2 m d)).toRingEquiv.toRingHom,
    etale_comp_ring_equiv χ (MvPolynomial.renameEquiv k (uliftFinSumEquiv2 m d)).toRingEquiv hEtale,
    ?_, ?_⟩
  · intro a
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    exact hConstEq3 a
  · intro j
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [ulift_fin_sum_equiv_cast_add]
    exact hChiX j

private theorem exists_smooth_chart_lifting_ideals (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X)
    [Smooth h] {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : Y) (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (d : ℕ) (c' : EtaleCoordinateChart (h ≫ p) V (m + d)) (hVU : V ≤ h ⁻¹ᵁ U),
      IsAffineOpen V ∧ y ∈ V ∧
      (∀ j : Fin m, c'.coord2 (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.coord2 j)) ∧
      (∀ D : X.IdealSheafData, restrictIdeal2 D U = ⊤ → restrictIdeal2 (D.comap h) V = ⊤) ∧
      (∀ (D : X.IdealSheafData) (S : Finset (Fin m)), restrictIdeal2 D U = c.coordinateIdeal S →
        restrictIdeal2 (D.comap h) V = c'.coordinateIdeal (S.map (Fin.castAddEmb d))) := by
  obtain ⟨W, V, d, e, hW, hV, hyV, hWU, -, g, hEtale8, hgSpec⟩ :=
    RegularAffineCharts.exists_etale_resLE_in_neighborhoods h y U hy ⊤ (by trivial)
  obtain ⟨ψ, hPsiEtale, hPsiComp, hPsiSpec⟩ := exists_etale_polynomial_extension p h hW (c.restrict2 hWU) hV e g hEtale8 hgSpec
  have hVU : V ≤ h ⁻¹ᵁ U := fun z hz => hWU (e hz)
  set v : ULift.{u} (Fin (m + d)) → Γ(V.toScheme, ⊤) :=
    fun i => V.topIso.inv.hom (ψ (MvPolynomial.X i)) with hvDef
  have hEtaleHom : Etale (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v) :=
    etale_hom_of_vector_of_etale_map (h ≫ p) hV ψ hPsiComp hPsiEtale
      (y := fun i => ψ (MvPolynomial.X i)) (hX := fun _ => rfl)
  have hCoordEq10 : ∀ j : Fin m,
      (EtaleCoordinateChart.ofVector (h ≫ p) V v hEtaleHom).coord2 (Fin.castAdd d j)
        = ψ (MvPolynomial.X (ULift.up (Fin.castAdd d j))) := by
    intro j
    rw [EtaleCoordinateChart.coord_def, EtaleCoordinateChart.power_coordinate_map_map,
      show (AffineSpace.homOfVector (V.ι ≫ (h ≫ p)) v).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up (Fin.castAdd d j)))
          = v (ULift.up (Fin.castAdd d j)) from
        AffineSpace.homOfVector_appTop_coord _ _ _]
    rw [hvDef]
    exact top_iso_hom_inv_apply V _
  refine ⟨V, d, EtaleCoordinateChart.ofVector (h ≫ p) V v hEtaleHom, hVU, hV, hyV, ?_, ?_, ?_⟩
  · intro j
    refine (hCoordEq10 j).trans ((hPsiSpec j).trans ?_)
    rw [EtaleCoordinateChart.restrict_coord c hWU j]
    have h5 := congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, V) => φ.hom (c.coord2 j))
      (app_le_factor_through_restriction h hWU e hVU)
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h5
    exact h5.symm
  · intro D hD
    have h1 : restrictIdeal2 D W = ⊤ := restrict_ideal_top_of_le D hWU hD
    have h2 : D.ideal ⟨W, hW⟩ = ⊤ := affine_ideal_top_of_restrict_top hW D h1
    have h3 : (D.comap h).ideal ⟨V, hV⟩ = ⊤ := by
      rw [Scheme.IdealSheafData.comap_ideal_eq_map D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_top]
    exact restrict_ideal_top_of_affine_top hV (D.comap h) h3
  · intro D S hD
    have h1 : restrictIdeal2 D W = (c.restrict2 hWU).coordinateIdeal S :=
      restrict_coordinate_ideal_of_le hWU c D S hD
    have h2 : D.ideal ⟨W, hW⟩
        = Ideal.span ((c.restrict2 hWU).coord2 '' (S : Set (Fin m))) :=
      EtaleCoordinateChart.ideal_eq_span_coords (c.restrict2 hWU) hW D S h1
    apply restrict_ideal_eq_of_span_coordinates hV
    rw [Scheme.IdealSheafData.comap_ideal_eq_map D h ⟨W, hW⟩ ⟨V, hV⟩ e, h2, Ideal.map_span]
    congr 1
    rw [Finset.coe_map, Set.image_image, Set.image_image]
    have hAppCoord : ∀ i : Fin m, (h.appLE W V e).hom ((c.restrict2 hWU).coord2 i)
        = (EtaleCoordinateChart.ofVector (h ≫ p) V v hEtaleHom).coord2 (Fin.castAddEmb d i) := by
      intro i
      rw [Fin.castAddEmb_apply]
      exact ((hCoordEq10 i).trans (hPsiSpec i)).symm
    exact Set.image_congr (fun i _ => hAppCoord i)

theorem exists_smooth_chart_extension (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : Y)
    (hy : h.base y ∈ U) :
    ∃ (V : Y.Opens) (hVU : V ≤ h ⁻¹ᵁ U) (d : ℕ) (c' : EtaleCoordinateChart (h ≫ p) V (m + d)),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.coord2 (Fin.castAdd d j) = (h.appLE U V hVU).hom (c.coord2 j) := by
  obtain ⟨V, d, c', hVU, hV, hyV, hChartSpec, -, -⟩ := exists_smooth_chart_lifting_ideals p h c y hy
  exact ⟨V, hVU, d, c', hV, hyV, hChartSpec⟩

theorem smooth_cartier_comap_of_mem_snc (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    IsSmoothEffectiveCartierDivisor (h ≫ p) (D.comap h) := by
  obtain ⟨i, hi, hGetEq⟩ := List.mem_iff_getElem.1 hD
  refine smooth_cartier_of_local_coordinate (D.comap h) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, _, hnone, hsome⟩ := ((simple_normal_crossings_iff p E).1 hE).2 (h.base y)
  obtain ⟨V, d, c', _, _, hyV, _, htop, hCoverSpec⟩ := exists_smooth_chart_lifting_ideals p h c y hxU
  refine ⟨V, hyV, m + d, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [hGetEq] at h1
      exact htop D h1
  | some t =>
      right
      refine ⟨Fin.castAdd d t, ?_⟩
      have h1 := hsome i hi t hai
      rw [hGetEq] at h1
      have h2 := hCoverSpec D {t} h1
      rw [Finset.map_singleton, Fin.castAddEmb_apply] at h2
      exact h2

private theorem lift_boundary_coordinate_assignment (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (E : List X.IdealSheafData) {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (a : ℕ → Option (Fin m))
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → restrictIdeal2 E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      restrictIdeal2 E[i] U = c.coordinateIdeal {t})
    {V : Y.Opens} {d : ℕ} (c' : EtaleCoordinateChart (h ≫ p) V (m + d))
    (htop : ∀ D : X.IdealSheafData, restrictIdeal2 D U = ⊤ → restrictIdeal2 (D.comap h) V = ⊤)
    (hCoverSpec : ∀ (D : X.IdealSheafData) (S : Finset (Fin m)), restrictIdeal2 D U = c.coordinateIdeal S →
      restrictIdeal2 (D.comap h) V = c'.coordinateIdeal (S.map (Fin.castAddEmb d))) :
    (∀ i < (E.map (fun D => D.comap h)).length, ∀ j < (E.map (fun D => D.comap h)).length,
        ∀ t : Fin (m + d), Option.map (Fin.castAdd d) (a i) = some t →
          Option.map (Fin.castAdd d) (a j) = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length),
          Option.map (Fin.castAdd d) (a i) = none →
          restrictIdeal2 (E.map (fun D => D.comap h))[i] V = ⊤) ∧
      (∀ (i : ℕ) (hi : i < (E.map (fun D => D.comap h)).length) (t : Fin (m + d)),
          Option.map (Fin.castAdd d) (a i) = some t →
          restrictIdeal2 (E.map (fun D => D.comap h))[i] V = c'.coordinateIdeal {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    have hi' : i < E.length := by simpa using hi
    have hj' : j < E.length := by simpa using hj
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      cases haj : a j with
      | none => rw [haj] at h2; simp at h2
      | some t₂ =>
        rw [hai] at h1
        rw [haj] at h2
        have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
        have e2 : Fin.castAdd d t₂ = t := Option.some.inj h2
        have ht : t₁ = t₂ := (Fin.castAddEmb d).injective (by
          rw [Fin.castAddEmb_apply, Fin.castAddEmb_apply, e1, e2])
        exact hinj i hi' j hj' t₁ hai (by rw [haj, ht])
  · intro i hi hni
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => exact htop _ (hnone i hi' hai)
    | some _ => rw [hai] at hni; simp at hni
  · intro i hi t h1
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map (fun D => D.comap h))[i]'hi = (E[i]'hi').comap h := by simp
    rw [hgi]
    cases hai : a i with
    | none => rw [hai] at h1; simp at h1
    | some t₁ =>
      rw [hai] at h1
      have e1 : Fin.castAdd d t₁ = t := Option.some.inj h1
      have h2 := hCoverSpec _ {t₁} (hsome i hi' t₁ hai)
      rw [Finset.map_singleton, Fin.castAddEmb_apply, e1] at h2
      exact h2

theorem snc_of_smooth_pullback (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (E : List X.IdealSheafData) (hE : IsSimpleNormalCrossings p E) :
    IsSimpleNormalCrossings (h ≫ p) (E.map (fun D => D.comap h)) := by
  rw [simple_normal_crossings_iff]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, hD0Mem, rfl⟩ := hD
    exact smooth_cartier_comap_of_mem_snc p h E hE D₀ hD0Mem
  · intro y
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := ((simple_normal_crossings_iff p E).1 hE).2 (h.base y)
    obtain ⟨V, d, c', _, _, hyV, _, htop, hCoverSpec⟩ := exists_smooth_chart_lifting_ideals p h c y hxU
    have hL := lift_boundary_coordinate_assignment p h E c a hinj hnone hsome c' htop hCoverSpec
    exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i),
      hL.1, hL.2.1, hL.2.2⟩

theorem snc_singleton_of_smooth_pullback (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (h : Y ⟶ X) [Smooth h] (H : X.IdealSheafData) (hH : IsSimpleNormalCrossings p [H]) :
    IsSimpleNormalCrossings (h ≫ p) [H.comap h] := by
  have hcomp := snc_of_smooth_pullback p h [H] hH
  rw [List.map_cons, List.map_nil] at hcomp
  exact hcomp

private theorem image_mem_support_of_comap (f : Y ⟶ X) (I : X.IdealSheafData) (y : Y)
    (hy : y ∈ (I.comap f).support) : f.base y ∈ I.support := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
  exact hy

theorem center_normal_crossings_smooth_comap (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (h : Y ⟶ X) [Smooth h]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hDataZ : CenterHasNormalCrossings p Z E) :
    CenterHasNormalCrossings (h ≫ p) (Z.comap h) (E.map (fun D => D.comap h)) := by
  intro y hy
  have hSupport : h.base y ∈ Z.support := image_mem_support_of_comap h Z y hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := hDataZ (h.base y) hSupport
  obtain ⟨V, d, c', _, _, hyV, _, htop, hCoverSpec⟩ := exists_smooth_chart_lifting_ideals p h c y hxU
  have hL := lift_boundary_coordinate_assignment p h E c a hinj hnone hsome c' htop hCoverSpec
  exact ⟨V, hyV, m + d, c', fun i => Option.map (Fin.castAdd d) (a i), S.map (Fin.castAddEmb d),
    hL.1, hL.2.1, hL.2.2, hCoverSpec Z S hZU⟩

end SchemeGeometry
