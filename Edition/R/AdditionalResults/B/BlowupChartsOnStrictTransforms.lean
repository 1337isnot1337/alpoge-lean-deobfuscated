/- Reading edition
Restricts coordinate blowup charts to strict transforms of coordinate hypersurfaces,
reindexes the remaining center coordinates, and proves emptiness in the distinguished
coordinate case.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.C.CoordinateDivisorStrictTransforms
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def centerIndicesAfterDeletion (m : ℕ) (S : Finset (Fin m)) (a : Fin m) :
    Finset (Fin (m - ({a} : Finset (Fin m)).card)) :=
  Finset.filter (fun i => complementIndex2 m {a} i ∈ S) Finset.univ

theorem mem_center_indices_after_deletion (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    (i : Fin (m - ({a} : Finset (Fin m)).card)) :
    i ∈ centerIndicesAfterDeletion m S a ↔ complementIndex2 m {a} i ∈ S := by
  simp [centerIndicesAfterDeletion]

theorem mem_after_deletion_of_index_eq (m : ℕ) (S : Finset (Fin m)) (a : Fin m)
    {s : Fin m} (hs : s ∈ S) {i : Fin (m - ({a} : Finset (Fin m)).card)}
    (hi : complementIndex2 m {a} i = s) : i ∈ centerIndicesAfterDeletion m S a := by
  rw [mem_center_indices_after_deletion, hi]
  exact hs

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}

private theorem restrict_chart_comm (B : CoordinateBlowupChart π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) :
    (B.chart2.restrict2 hV).map ≫ coordinateBlowupChartMap k m S s =
      π.resLE U V (hV.trans B.domainLePreimage) ≫ c.map := by
  have key : X₁.homOfLE hV ≫ π.resLE U B.domain B.domainLePreimage
      = π.resLE U V (hV.trans B.domainLePreimage) := by
    apply (cancel_mono (Scheme.Opens.ι U)).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι,
      Scheme.Hom.resLE_comp_ι]
  rw [EtaleCoordinateChart.restrict_map4, Category.assoc, B.comm, ← Category.assoc, key]

def CoordinateBlowupChart.restrict6 (B : CoordinateBlowupChart π c S s) (V : X₁.Opens) (hV : V ≤ B.domain) :
    CoordinateBlowupChart π c S s where
  domain := V
  domainLePreimage := hV.trans B.domainLePreimage
  chart2 := B.chart2.restrict2 hV
  comm := restrict_chart_comm B V hV

@[simp] theorem CoordinateBlowupChart.contract_toward_domain (B : CoordinateBlowupChart π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.restrict6 V hV).domain = V := rfl

theorem CoordinateBlowupChart.contract_toward_chart (B : CoordinateBlowupChart π c S s) (V : X₁.Opens)
    (hV : V ≤ B.domain) : (B.restrict6 V hV).chart2 = B.chart2.restrict2 hV := rfl

theorem CoordinateBlowupChart.exists_affine_open_in_domain (B : CoordinateBlowupChart π c S s) (x : X₁)
    (hx : x ∈ B.domain) :
    ∃ V : X₁.Opens, V ≤ B.domain ∧ IsAffineOpen V ∧ x ∈ V := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X₁.isBasis_affineOpens hx
  exact ⟨V, hVU, hV, hxV⟩

private theorem open_immersion_app_le_eq_top_iso_inv {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (Scheme.Opens.ι_preimage_self V).ge = V.topIso.inv := by
  simp
  rfl

private theorem coordinate_ideal_top_eq_map_span {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} [IsAffine V.toScheme]
    (d : EtaleCoordinateChart p' V n) (T : Finset (Fin n)) :
    (d.coordinateIdeal T).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩ =
      Ideal.map V.topIso.inv.hom (Ideal.span (d.coord2 '' (T : Set (Fin n)))) := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, Scheme.IdealSheafData.comap_ideal_top_eq_map,
    coordinate_subspace_ideal_eq, Scheme.IdealSheafData.of_ideal_top_ideal_top, Ideal.map_span,
    Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem comap_open_ideal_top_eq_map {Y : Scheme.{u}} (J : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) [IsAffine V.toScheme] :
    (J.comap V.ι).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩
      = Ideal.map V.topIso.inv.hom (J.ideal ⟨V, hV⟩) := by
  rw [← open_immersion_app_le_eq_top_iso_inv V]
  exact Scheme.IdealSheafData.comap_ideal_eq_map J V.ι ⟨V, hV⟩
    ⟨⊤, isAffineOpen_top V.toScheme⟩ (Scheme.Opens.ι_preimage_self V).ge

private theorem chart_app_top_coord_eq_top_iso_inv {Y : Scheme.{u}} {K : Type u} [Field K]
    {p' : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (d : EtaleCoordinateChart p' V n)
    (j : Fin n) :
    (Scheme.Hom.appTop d.map).hom (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j))
      = V.topIso.inv.hom (d.coord2 j) := by
  rw [EtaleCoordinateChart.coord_def]
  exact (CommRingCat.inv_hom_apply V.topIso _).symm

private theorem app_le_top_top_eq_app_top3 {A B : Scheme.{u}} (f : A ⟶ B)
    (e : (⊤ : A.Opens) ≤ f ⁻¹ᵁ (⊤ : B.Opens)) :
    f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e = Scheme.Hom.appTop f := by
  have h1 : A.presheaf.map (homOfLE e).op = 𝟙 Γ(A, ⊤) := A.presheaf.map_id (op (⊤ : A.Opens))
  calc f.appLE (⊤ : B.Opens) (⊤ : A.Opens) e
      = f.app (⊤ : B.Opens) ≫ A.presheaf.map (homOfLE e).op := rfl
    _ = f.app (⊤ : B.Opens) ≫ 𝟙 Γ(A, ⊤) := by rw [h1]
    _ = Scheme.Hom.appTop f := Category.comp_id _

theorem coordinate_ideal_on_hypersurface (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (hH : restrictIdeal2 H U = c.coordinateIdeal {a}) :
    restrictIdeal2 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U) =
      (c.coordinateSubschemeChart hU H {a} hH).coordinateIdeal (centerIndicesAfterDeletion m S a) := by
  classical
  have hW : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := affine_open_preimage_subscheme H hU
  have : IsAffine (H.subschemeι ⁻¹ᵁ U).toScheme := hW
  have hmem : c.coord2 a ∈ H.ideal ⟨U, hU⟩ := by
    rw [c.ideal_eq_span_coords hU H {a} hH]
    exact Ideal.subset_span ⟨a, by simp, rfl⟩
  have hφa : (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 a) = 0 := by
    have happ := Scheme.IdealSheafData.subschemeι_app H ⟨U, hU⟩
    have hAppEval := congrArg (fun f => (CommRingCat.Hom.hom f) (c.coord2 a)) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hAppEval
    rw [Scheme.Hom.appLE_eq_app, hAppEval,
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  have hSpanImage : Ideal.span
        ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.coord2 '' (S : Set (Fin m))))
      = Ideal.span ((c.coordinateSubschemeChart hU H {a} hH).coord2 ''
          ((centerIndicesAfterDeletion m S a : Finset (Fin (m - ({a} : Finset (Fin m)).card))) :
            Set (Fin (m - ({a} : Finset (Fin m)).card)))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x ⟨y, ⟨j, hj, rfl⟩, rfl⟩
      by_cases hjEq8 : j = a
      · subst hjEq8
        rw [hφa]
        exact Ideal.zero_mem _
      · have hjNotMemSingleton : j ∉ ({a} : Finset (Fin m)) := by simpa using hjEq8
        obtain ⟨i, hi⟩ := exists_complement_index m ({a} : Finset        (Fin m)) hjNotMemSingleton
        have hiMem : i ∈ centerIndicesAfterDeletion m S a :=
          mem_after_deletion_of_index_eq m S a (Finset.mem_coe.mp               hj) hi
        refine Ideal.subset_span ⟨i, Finset.mem_coe.mpr  hiMem, ?_⟩
        rw [c.coordinate_subscheme_chart_coord hU H {a} hH i,                     hi]
    · rw [Ideal.span_le]
      rintro x ⟨i, hi, rfl⟩
      rw [c.coordinate_subscheme_chart_coord hU H {a} hH i]
      exact Ideal.subset_span ⟨c.coord2 (complementIndex2 m {a} i),
        ⟨complementIndex2 m {a} i, Finset.mem_coe.mpr ((mem_center_indices_after_deletion m S a i).mp
          (Finset.mem_coe.mp hi)), rfl⟩, rfl⟩
  have hRestrictIdeal : (restrictIdeal2 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩
      = ((c.coordinateSubschemeChart hU H {a} hH).coordinateIdeal (centerIndicesAfterDeletion m S a)).ideal
        ⟨⊤, isAffineOpen_top (H.subschemeι ⁻¹ᵁ U).toScheme⟩ := by
    rw [restrict_ideal_eq_comap, comap_open_ideal_top_eq_map (Z.comap H.subschemeι) hW,
      coordinate_ideal_top_eq_map_span,
      Scheme.IdealSheafData.comap_ideal_eq_map Z H.subschemeι ⟨U, hU⟩
        ⟨H.subschemeι ⁻¹ᵁ U, hW⟩ le_rfl,
      c.ideal_eq_span_coords hU Z S hDataZ, Ideal.map_span, hSpanImage]
  exact (Scheme.IdealSheafData.equivOfIsAffine
    (X := (H.subschemeι ⁻¹ᵁ U).toScheme)).injective hRestrictIdeal

private theorem strict_transform_domain_le_preimage (B : CoordinateBlowupChart π c S s)
    (Z H : X.IdealSheafData)
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π) :
    (strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain ≤ q ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) := by
  intro y hy
  have h2 : ((strictTransformIdeal π Z H).subschemeι ≫ π).base y ∈ U := B.domainLePreimage hy
  rw [← hq] at h2
  exact h2

private theorem strict_transform_chart_over_field (B : CoordinateBlowupChart π c S s)
    (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (a : Fin m) (ha : a ∈ S) (haNe : a ≠ s) (hH : restrictIdeal2 H U = c.coordinateIdeal {a})
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π) :
    (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a}
        (B.strict_transform_of_mem_ne_pivot Z H hs hDataZ a ha haNe hH)).map ≫
          affineSpaceProjection2 k (m - ({a} : Finset (Fin m)).card) =
      ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ (q ≫ (H.subschemeι ≫ p)) := by
  have h := (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a}
    (B.strict_transform_of_mem_ne_pivot Z H hs hDataZ a ha haNe hH)).map_comp2
  rw [h, ← Category.assoc (strictTransformIdeal π Z H).subschemeι π p, ← hq, Category.assoc]

private theorem strict_transform_chart_comm (B : CoordinateBlowupChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (a : Fin m) (ha : a ∈ S) (haNe : a ≠ s) (hH : restrictIdeal2 H U = c.coordinateIdeal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complementIndex2 m {a} s' = s)
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π) :
    (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a}
        (B.strict_transform_of_mem_ne_pivot Z H hs hDataZ a ha haNe hH)).map ≫
          coordinateBlowupChartMap k (m - ({a} : Finset (Fin m)).card) (centerIndicesAfterDeletion m S a) s' =
      q.resLE (H.subschemeι ⁻¹ᵁ U) ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain)
          (strict_transform_domain_le_preimage B Z H q hq) ≫
        (c.coordinateSubschemeChart hU H {a} hH).map := by
  classical
  have hle := strict_transform_domain_le_preimage B Z H q hq
  have hr : q.resLE (H.subschemeι ⁻¹ᵁ U)
        ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle ≫ (H.subschemeι ⁻¹ᵁ U).ι
      = ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain).ι ≫ q := by
    rw [Scheme.Hom.resLE_comp_ι]
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, blowup_chart_map_comp_projection,
      strict_transform_chart_over_field B hB Z H hs hDataZ a ha haNe hH q hq,
      (c.coordinateSubschemeChart hU H {a} hH).map_comp2]
    simp only [← Category.assoc]
    rw [hr]
  · rintro ⟨i₀⟩
    have hL : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a}
            (B.strict_transform_of_mem_ne_pivot Z H hs hDataZ a ha haNe hH)).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
              (((strictTransformIdeal π Z H).subschemeι.appLE B.domain
                ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
                (B.chart2.coord2 (complementIndex2 m {a} j))) := by
      intro j
      rw [chart_app_top_coord_eq_top_iso_inv, EtaleCoordinateChart.coordinate_subscheme_chart_coord]
    have hM : ∀ j : Fin (m - ({a} : Finset (Fin m)).card),
        (Scheme.Hom.appTop (c.coordinateSubschemeChart hU H {a} hH).map).hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j))
          = (H.subschemeι ⁻¹ᵁ U).topIso.inv.hom
              ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
                (c.coord2 (complementIndex2 m {a} j))) := by
      intro j
      rw [chart_app_top_coord_eq_top_iso_inv, EtaleCoordinateChart.coordinate_subscheme_chart_coord]
    have hAppLE : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl
          ≫ q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle
        = π.appLE U B.domain B.domainLePreimage
          ≫ (strictTransformIdeal π Z H).subschemeι.appLE B.domain
              ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl := by
      rw [Scheme.Hom.appLE_comp_appLE q H.subschemeι U (H.subschemeι ⁻¹ᵁ U)
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl hle,
        Scheme.Hom.appLE_comp_appLE (strictTransformIdeal π Z H).subschemeι π U B.domain
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) B.domainLePreimage le_rfl]
      exact Scheme.Hom.app_le_congr hq _ _ _ _
    have hAppLESections : ∀ x : Γ(X, U),
        (q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom x)
        = ((strictTransformIdeal π Z H).subschemeι.appLE B.domain
            ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) le_rfl).hom
          ((π.appLE U B.domain B.domainLePreimage).hom x) := by
      intro x
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) x) hAppLE
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have e2 : (⊤ : ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain).toScheme.Opens)
        ≤ (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
            ⁻¹ᵁ (⊤ : (H.subschemeι ⁻¹ᵁ U).toScheme.Opens) := by simp
    have hres : (H.subschemeι ⁻¹ᵁ U).topIso.inv ≫
          Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
        = q.appLE (H.subschemeι ⁻¹ᵁ U)
            ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle
          ≫ ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv := by
      rw [← open_immersion_app_le_eq_top_iso_inv (H.subschemeι ⁻¹ᵁ U),
        ← app_le_top_top_eq_app_top3 (q.resLE (H.subschemeι ⁻¹ᵁ U)
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle) e2,
        Scheme.Hom.appLE_comp_appLE (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle)
          (H.subschemeι ⁻¹ᵁ U).ι (H.subschemeι ⁻¹ᵁ U) ⊤ ⊤ (Scheme.Opens.ι_preimage_self _).ge e2,
        ← open_immersion_app_le_eq_top_iso_inv
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain),
        Scheme.Hom.appLE_comp_appLE
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain).ι q (H.subschemeι ⁻¹ᵁ U)
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) ⊤ hle
          (Scheme.Opens.ι_preimage_self _).ge]
      exact Scheme.Hom.app_le_congr hr _ _ _ _
    have hSurj : ∀ y : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U),
        (Scheme.Hom.appTop (q.resLE (H.subschemeι ⁻¹ᵁ U)
            ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle)).hom
          ((H.subschemeι ⁻¹ᵁ U).topIso.inv.hom y)
        = ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain).topIso.inv.hom
            ((q.appLE (H.subschemeι ⁻¹ᵁ U)
              ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) hle).hom y) := by
      intro y
      have h := congrArg (fun f => (CommRingCat.Hom.hom f) y) hres
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      exact h
    have hComplementSpec : (complementIndex2 m {a} i₀ ∈ S ∧ complementIndex2 m {a} i₀ ≠ s)
        ↔ (i₀ ∈ centerIndicesAfterDeletion m S a ∧ i₀ ≠ s') := by
      rw [mem_center_indices_after_deletion]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 (by rw [hh, hs'])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun hh => h2 ((complementIndex2 m {a}).injective (by rw [hh, hs']))⟩
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [blowup_chart_map_coord, hM i₀, hSurj, hAppLESections,
      CoordinateBlowupChart.appLE_coord_eq_ite B (complementIndex2 m {a} i₀)]
    by_cases hP : complementIndex2 m {a} i₀ ∈ S ∧ complementIndex2 m {a} i₀ ≠ s
    · rw [if_pos hP, if_pos (hComplementSpec.mp hP)]
      simp only [map_mul]
      rw [hL i₀, hL s', hs']
    · rw [if_neg hP, if_neg (fun hh => hP (hComplementSpec.mpr hh))]
      exact hL i₀

def CoordinateBlowupChart.strictTransformChart (B : CoordinateBlowupChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (a : Fin m) (ha : a ∈ S) (haNe : a ≠ s) (hH : restrictIdeal2 H U = c.coordinateIdeal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complementIndex2 m {a} s' = s)
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π) :
    CoordinateBlowupChart q (c.coordinateSubschemeChart hU H {a} hH) (centerIndicesAfterDeletion m S a) s' where
  domain := (strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain
  domainLePreimage := strict_transform_domain_le_preimage B Z H q hq
  chart2 :=
    { map := (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a}
        (B.strict_transform_of_mem_ne_pivot Z H hs hDataZ a ha haNe hH)).map
      map_comp2 :=
        strict_transform_chart_over_field B hB Z H hs hDataZ a ha haNe hH q hq
      etale2 := (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a}
        (B.strict_transform_of_mem_ne_pivot Z H hs hDataZ a ha haNe hH)).etale2 }
  comm :=
    strict_transform_chart_comm B hU hB Z H hs hDataZ a ha haNe hH s' hs' q hq

@[simp] theorem CoordinateBlowupChart.strict_transform_chart_domain (B : CoordinateBlowupChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (a : Fin m) (ha : a ∈ S) (haNe : a ≠ s) (hH : restrictIdeal2 H U = c.coordinateIdeal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complementIndex2 m {a} s' = s)
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π) :
    (B.strictTransformChart hU hB Z H hs hDataZ a ha haNe hH s' hs' q hq).domain =
      (strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain := rfl

theorem CoordinateBlowupChart.strict_transform_chart_map (B : CoordinateBlowupChart π c S s)
    (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain) (Z H : X.IdealSheafData)
    [QuasiCompact (offCenterInclusion π Z H)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (a : Fin m) (ha : a ∈ S) (haNe : a ≠ s) (hH : restrictIdeal2 H U = c.coordinateIdeal {a})
    (s' : Fin (m - ({a} : Finset (Fin m)).card)) (hs' : complementIndex2 m {a} s' = s)
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π) :
    (B.strictTransformChart hU hB Z H hs hDataZ a ha haNe hH s' hs' q hq).chart2.map =
      (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a}
        (B.strict_transform_of_mem_ne_pivot Z H hs hDataZ a ha haNe hH)).map := rfl

theorem CoordinateBlowupChart.pivot_strict_transform_domain_eq_bot (B : CoordinateBlowupChart π c S s)
    (Z H : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z H)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (hH : restrictIdeal2 H U = c.coordinateIdeal {s}) :
    (strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain = ⊥ := by
  have htop : restrictIdeal2 (strictTransformIdeal π Z H) B.domain = ⊤ :=
    B.strict_transform_of_pivot Z H hs hDataZ hH
  rw [eq_bot_iff]
  intro y hy
  have hxB : (strictTransformIdeal π Z H).subschemeι.base y ∈ B.domain := hy
  have hyMemSupport : (strictTransformIdeal π Z H).subschemeι.base y ∈ (strictTransformIdeal π Z H).support := by
    have hr : (strictTransformIdeal π Z H).subschemeι.base y ∈
        Set.range (strictTransformIdeal π Z H).subschemeι.base := Set.mem_range_self y
    rwa [Scheme.IdealSheafData.range_subschemeι] at hr
  have h1 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((strictTransformIdeal π Z H).comap B.domain.ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hyMemSupport
  rw [← restrict_ideal_eq_comap, htop, Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨_, hxB⟩ : ↥B.domain) ∈ ((⊥ : TopologicalSpace.Closeds ↥B.domain) : Set ↥B.domain) :=
    h1
  simp at h2

end SchemeGeometry

end
