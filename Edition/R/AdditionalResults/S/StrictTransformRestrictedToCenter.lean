/- Reading edition
Proves local extensionality for ideal sheaves, builds a lift of the strict transform of a
boundary divisor onto that divisor, and shows strict transforms of other boundary divisors
restrict compatibly using étale coordinate charts.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.B.BlowupRestrictionToClosedSubschemes
import R.AdditionalResults.C.CoordinateDivisorStrictTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.B.BlowupChartsOnStrictTransforms
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem iso_inv_surjective2 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨CommRingCat.Hom.hom e.hom a, ?_⟩
  simp

private theorem subschemeInclusion_app_surjective {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    Function.Surjective (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) := by
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.coe_comp]
  exact (iso_inv_surjective2 (I.subschemeObjIso U)).comp Ideal.Quotient.mk_surjective

theorem subscheme_locallyNoetherian {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) : IsLocallyNoetherian I.subscheme := by
  refine isLocallyNoetherian_of_affine_cover
    (S := fun U : Y.affineOpens =>
      (⟨I.subschemeι ⁻¹ᵁ (U : Y.Opens), affine_open_preimage_subscheme I U.2⟩ :
        I.subscheme.affineOpens)) ?_ ?_
  · ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : I.subschemeι.base x ∈ (⨆ V : Y.affineOpens, (V : Y.Opens)) := by
      rw [iSup_affineOpens_eq_top Y]
      trivial
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨V, hV⟩
  · intro U
    have := IsLocallyNoetherian.component_noetherian U
    exact isNoetherianRing_of_surjective _ _ _ (subschemeInclusion_app_surjective I U)

theorem not_mem_support_of_restrict_ideal_eq_top {Y : Scheme.{u}} (D : Y.IdealSheafData)
    (U : Y.Opens) (x : Y) (hx : x ∈ U) (h : restrictIdeal2 D U = ⊤) : x ∉ D.support :=
  Scheme.IdealSheafData.not_mem_support_of_comap_eq_top D h hx

private theorem ideal_eq_of_map_eq_of_retraction {R S : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ R)
    (hfg : f ≫ g = 𝟙 R) {I J : Ideal R}
    (hIJ : Ideal.map (CommRingCat.Hom.hom f) I = Ideal.map (CommRingCat.Hom.hom f) J) : I = J := by
  have key : ∀ K : Ideal R,
      Ideal.map (CommRingCat.Hom.hom g) (Ideal.map (CommRingCat.Hom.hom f) K) = K := by
    intro K
    rw [Ideal.map_map, ← CommRingCat.hom_comp, hfg, CommRingCat.hom_id, Ideal.map_id]
  rw [← key I, hIJ, key J]

private theorem presheaf_map_endo_eq_id2 {Y : Scheme.{u}} {P : (Y.Opens)ᵒᵖ} (f : P ⟶ P) :
    Y.presheaf.map f = 𝟙 (Y.presheaf.obj P) := by
  have hf : f = 𝟙 P := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hf, CategoryTheory.Functor.map_id]

private theorem presheaf_map_cycle_eq_id {Y : Scheme.{u}} {P Q R : (Y.Opens)ᵒᵖ}
    (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ P) :
    (Y.presheaf.map f ≫ Y.presheaf.map g) ≫ Y.presheaf.map h = 𝟙 (Y.presheaf.obj P) := by
  rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
  exact presheaf_map_endo_eq_id2 _

theorem ideal_eq_of_restrict_eq {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (V : Y.affineOpens) (h : restrictIdeal2 A (V : Y.Opens) = restrictIdeal2 B (V : Y.Opens)) :
    A.ideal V = B.ideal V := by
  have : IsAffine (Scheme.Opens.toScheme (V : Y.Opens)) := V.2
  have e : (⊤ : (Scheme.Opens.toScheme (V : Y.Opens)).Opens) ≤
      Scheme.Opens.ι (V : Y.Opens) ⁻¹ᵁ (V : Y.Opens) := by
    intro x _
    exact x.2
  have h' : A.comap (Scheme.Opens.ι (V : Y.Opens)) = B.comap (Scheme.Opens.ι (V : Y.Opens)) := by
    simpa only [restrict_ideal_eq_comap] using h
  have hA := AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map A
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  have hB := AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map B
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h'] at hA
  refine (ideal_eq_of_map_eq_of_retraction
    (Scheme.Hom.appLE (Scheme.Opens.ι (V : Y.Opens)) (V : Y.Opens) ⊤ e)
    (Scheme.Opens.topIso (V : Y.Opens)).hom ?_ (hB.symm.trans hA)).symm
  simp [AlgebraicGeometry.Scheme.Hom.appLE]
  exact presheaf_map_cycle_eq_id _ _ _

private def colonByElement {R : Type*} [CommRing R] (J : Ideal R) (x : R) : Ideal R where
  carrier := {r | r * x ∈ J}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * x ∈ J
    rw [add_mul]
    exact J.add_mem ha hb
  zero_mem' := by
    show (0 : R) * x ∈ J
    rw [zero_mul]
    exact J.zero_mem
  smul_mem' := fun c a ha => by
    show (c • a) * x ∈ J
    rw [smul_eq_mul, mul_assoc]
    exact J.mul_mem_left c ha

private theorem mem_colonByElement {R : Type*} [CommRing R] (J : Ideal R) (x r : R) :
    r ∈ colonByElement J x ↔ r * x ∈ J := Iff.rfl

private theorem exists_pow_mul_mem_of_away {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (J : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) J) : ∃ n : ℕ, f ^ n * x ∈ J := by
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S] at hx
  obtain ⟨⟨a, m⟩, hxa⟩ := hx
  rw [← map_mul] at hxa
  obtain ⟨c, hcx⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).mp hxa
  obtain ⟨q, hq⟩ := m.2
  obtain ⟨p, hp⟩ := c.2
  refine ⟨p + q, ?_⟩
  have key : f ^ (p + q) * x = (c : R) * (x * (m : R)) := by
    rw [← hp, ← hq]; ring
  rw [key, hcx]
  exact J.mul_mem_left _ a.2

private theorem ideal_le_of_restrict_cover_eq {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, restrictIdeal2 A (U i) = restrictIdeal2 B (U i))
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := by
  intro x hx
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  obtain ⟨T, hT⟩ :
      ∃ T : Ideal ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens))),
        ∀ r, r ∈ T ↔ r * x ∈ B.ideal V :=
    ⟨colonByElement (B.ideal V) x, mem_colonByElement (B.ideal V) x⟩
  have hcover : (V : Y.Opens) ≤
      ⨆ g : (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))),
        Y.basicOpen (g : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) := by
    intro y hy
    have hy' : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp hy'
    obtain ⟨f, hBasicLe, hyf⟩ := hV.exists_basicOpen_le (⟨y, hyi⟩ : ↥(U i)) hy
    have hAB : A.ideal (Y.affineBasicOpen f) = B.ideal (Y.affineBasicOpen f) :=
      ideal_eq_of_restrict_eq A B (Y.affineBasicOpen f)
        (restrict_ideal_eq_of_le hBasicLe (h i))
    have := hV.isLocalization_basicOpen f
    have halg : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) =
        (Y.presheaf.map (CategoryTheory.homOfLE (Y.basicOpen_le f)).op).hom := rfl
    have hmem : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) x ∈
        Ideal.map (algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f)))) (B.ideal V) := by
      rw [halg, B.map_ideal_basicOpen V f, ← hAB, ← A.map_ideal_basicOpen V f]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_away f (B.ideal V) x hmem
    have hPowMem : f ^ (n + 1) ∈ T := by
      have hmul : f ^ (n + 1) * x ∈ B.ideal V := by
        have hfx : f ^ (n + 1) * x = f * (f ^ n * x) := by ring
        rw [hfx]
        exact Ideal.mul_mem_left _ _ hn
      exact (hT _).mpr hmul
    have hyg : y ∈ Y.basicOpen (f ^ (n + 1)) := by
      rw [AlgebraicGeometry.Scheme.basicOpen_pow]
      · exact hyf
      · exact Nat.succ_pos n
    exact Opens.mem_iSup.mpr ⟨⟨f ^ (n + 1), hPowMem⟩, hyg⟩
  have hSpanTop : Ideal.span (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.mp hcover
  have hTTop : T = ⊤ := by
    rw [← Ideal.span_eq T, hSpanTop]
  have h1 : (1 : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) ∈ T := by
    rw [hTTop]; exact Submodule.mem_top
  have h2 := (hT 1).mp h1
  rwa [one_mul] at h2

theorem ext_of_restrict_cover_eq {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, restrictIdeal2 A (U i) = restrictIdeal2 B (U i)) : A = B :=
  AlgebraicGeometry.Scheme.IdealSheafData.ext
    (funext fun V =>
      le_antisymm (ideal_le_of_restrict_cover_eq A B U hU h V)
        (ideal_le_of_restrict_cover_eq B A U hU (fun i => (h i).symm) V))

theorem ext_of_local_restrict_eq {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (h : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧ restrictIdeal2 A U = restrictIdeal2 B U) : A = B := by
  choose U hxU hAB using h
  refine ext_of_restrict_cover_eq A B U ?_ hAB
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  exact Opens.mem_iSup.mpr ⟨x, hxU x⟩

private theorem appLE_vanishes_on_ideal {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) (V : I.subscheme.Opens)
    (e : V ≤ (Opens.map I.subschemeι.base).obj (U : Y.Opens))
    {t : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))} (ht : t ∈ I.ideal U) :
    (CommRingCat.Hom.hom (I.subschemeι.appLE (U : Y.Opens) V e)) t = 0 := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) t = 0 := by
    rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  have hcomp : I.subschemeι.appLE (U : Y.Opens) V e =
      I.subschemeι.app (U : Y.Opens) ≫ I.subscheme.presheaf.map (homOfLE e).op := rfl
  rw [hcomp, CommRingCat.hom_comp, RingHom.comp_apply, happ, map_zero]

private theorem ideal_eq_top_of_one_eq_zero {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens)
    (h1 : (1 : ↑(I.subscheme.presheaf.obj
      (Opposite.op ((Opens.map I.subschemeι.base).obj (U : Y.Opens))))) = 0) :
    I.ideal U = ⊤ := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) 1 = 0 := by
    rw [map_one]
    exact h1
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom] at happ
  have h2 := congrArg (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) happ
  have h4 : (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) 0 = 0 := map_zero _
  have h5 := CommRingCat.hom_inv_apply (I.subschemeObjIso U)
      ((Ideal.Quotient.mk (I.ideal U)) (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))))
  have h3 : (Ideal.Quotient.mk (I.ideal U))
      (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))) = 0 :=
    h5.symm.trans (h2.trans h4)
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h3)

theorem mem_of_le_coordinateIdeal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (hLeCenter : H ≤ Z) (hH : restrictIdeal2 H U = c.coordinateIdeal {a})
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (x : X) (hxU : x ∈ U) (hxSupport3 : x ∈ Z.support) : a ∈ S := by
  by_contra ha
  obtain ⟨i, hi⟩ := exists_complement_index m S ha
  have hCoordProp := c.ideal_eq_span_coords hU H {a} hH
  have hCoordMem : c.coord2 a ∈ H.ideal ⟨U, hU⟩ := by
    rw [hCoordProp]
    refine Ideal.subset_span ⟨a, ?_, rfl⟩
    simp
  have hmem : c.coord2 a ∈ Z.ideal ⟨U, hU⟩ := hLeCenter ⟨U, hU⟩ hCoordMem
  have hV : IsAffineOpen ((Opens.map Z.subschemeι.base).obj U) :=
    affine_open_preimage_subscheme Z hU
  have hCoordZero : (c.coordinateSubschemeChart hU Z S hDataZ).coord2 i = 0 := by
    rw [EtaleCoordinateChart.coordinate_subscheme_chart_coord, hi]
    exact appLE_vanishes_on_ideal Z ⟨U, hU⟩ _ _ hmem
  have hnz := coord_mem_non_zero_divisors hV (c.coordinateSubschemeChart hU Z S hDataZ) i
  have h1 := (mem_nonZeroDivisors_iff.mp hnz).1 1 (by rw [hCoordZero, zero_mul])
  have htop : Z.ideal ⟨U, hU⟩ = ⊤ := ideal_eq_top_of_one_eq_zero Z ⟨U, hU⟩ h1
  exact not_mem_support_of_restrict_ideal_eq_top Z U x hxU
    ((Scheme.IdealSheafData.comap_open_eq_top_iff_ideal_eq_top Z hU).mpr htop) hxSupport3

private theorem exists_strictTransform_factor_through {X X₁ S : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData)
    (hKerEq15 : j.ker = H) :
    ∃ q : (strictTransformIdeal π Z H).subscheme ⟶ S,
      q ≫ j = (strictTransformIdeal π Z H).subschemeι ≫ π := by
  subst hKerEq15
  exact exists_strict_transform_lift j π Z

theorem exists_strictTransform_lift {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    ∃ q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme,
      q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π :=
  exists_strictTransform_factor_through π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H)

def strictTransformLift {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme :=
  (exists_strictTransform_lift π Z H).choose

theorem strictTransformLift_comm {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    strictTransformLift π Z H ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π :=
  (exists_strictTransform_lift π Z H).choose_spec

private theorem lift_isBlowup_of_closedImmersion {X X₁ S : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData) (hKerEq15 : j.ker = H)
    (hπ : isBlowup π Z) (q : (strictTransformIdeal π Z H).subscheme ⟶ S)
    (hq : q ≫ j = (strictTransformIdeal π Z H).subschemeι ≫ π) :
    isBlowup q (Z.comap j) := by
  subst hKerEq15
  have h2 : q ≫ j = strictTransformMap j π Z ≫ j := by
    rw [hq, strict_transform_map_comp]
  have hqEq : q = strictTransformMap j π Z := (cancel_mono j).mp h2
  rw [hqEq]
  exact is_blowup_strict_transform_map j π Z hπ

theorem strictTransformLift_isBlowup {X X₁ : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z H : X.IdealSheafData) (hπ : isBlowup π Z) :
    isBlowup (strictTransformLift π Z H) (Z.comap H.subschemeι) :=
  lift_isBlowup_of_closedImmersion π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H) hπ
    (strictTransformLift π Z H) (strictTransformLift_comm π Z H)

theorem subscheme_iso_of_eq {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A = B) :
    ∃ e : A.subscheme ≅ B.subscheme, e.hom ≫ B.subschemeι = A.subschemeι := by
  subst h
  exact ⟨Iso.refl _, by rw [Iso.refl_hom, Category.id_comp]⟩

private theorem subschemeInclusion_base_mem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : I.subscheme) : I.subschemeι.base x ∈ (I.support : Set X) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self x

private theorem coordinateIdeal_eq_of_map_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p₁ p₂ : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c₁ : EtaleCoordinateChart p₁ U m) (c₂ : EtaleCoordinateChart p₂ U m) (h : c₁.map = c₂.map) (T : Finset (Fin m)) :
    c₁.coordinateIdeal T = c₂.coordinateIdeal T := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  exact congrArg (fun f => (coordinateSubspaceIdeal k m T).comap f) h

private theorem exists_chart_snc_pair {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (D : X.IdealSheafData) (hD : D ∈ E) (y : X)
    (hy : y ∈ Z.support) :
    ∃ (U : X.Opens) (_ : y ∈ U) (_ : IsAffineOpen U) (m : ℕ) (c : EtaleCoordinateChart p U m)
      (S : Finset (Fin m)) (_ : restrictIdeal2 Z U = c.coordinateIdeal S),
      restrictIdeal2 H U = ⊤ ∨ ∃ a : Fin m, restrictIdeal2 H U = c.coordinateIdeal {a} ∧
        (restrictIdeal2 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrictIdeal2 D U = c.coordinateIdeal {b}) := by
  obtain ⟨U, hyU, m, c, hcSpec, S, hinj, hnone, hsome, hDataZ⟩ := hNormalCrossings2 y hy
  obtain ⟨i, hi, hGet⟩ : ∃ (i : ℕ) (h : i < E.length), E[i] = D := List.mem_iff_getElem.mp hD
  have hLenPos : 0 < (H :: E).length := by rw [List.length_cons]; omega
  have hSuccLt : i + 1 < (H :: E).length := by rw [List.length_cons]; omega
  have hSomeCase : ∀ t : Fin m, hcSpec 0 = some t → restrictIdeal2 H U = c.coordinateIdeal {t} := by
    intro t ht
    have h := hsome 0 hLenPos t ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hNoneCase : hcSpec 0 = none → restrictIdeal2 H U = ⊤ := by
    intro ht
    have h := hnone 0 hLenPos ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hD0 : ∀ t : Fin m, hcSpec (i + 1) = some t → restrictIdeal2 D U = c.coordinateIdeal {t} := by
    intro t ht
    have h := hsome (i + 1) hSuccLt t ht
    simp only [List.getElem_cons_succ] at h
    rw [hGet] at h
    exact h
  have hSuccNone : hcSpec (i + 1) = none → restrictIdeal2 D U = ⊤ := by
    intro ht
    have h := hnone (i + 1) hSuccLt ht
    simp only [List.getElem_cons_succ] at h
    rw [hGet] at h
    exact h
  obtain ⟨V, hAffineBasic2, hyV, hVLeRange⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hyU
  refine ⟨V, hyV, hAffineBasic2, m, c.restrict2 hVLeRange, S,
    restrict_coordinate_ideal_of_le hVLeRange c Z S hDataZ, ?_⟩
  cases h0 : hcSpec 0 with
  | none => exact Or.inl (restrict_ideal_top_of_le H hVLeRange (hNoneCase h0))
  | some t =>
      refine Or.inr ⟨t, restrict_coordinate_ideal_of_le hVLeRange c H {t} (hSomeCase t h0), ?_⟩
      cases h1 : hcSpec (i + 1) with
      | none => exact Or.inl (restrict_ideal_top_of_le D hVLeRange (hSuccNone h1))
      | some t' =>
          refine Or.inr ⟨t', ?_, restrict_coordinate_ideal_of_le hVLeRange c D {t'} (hD0 t' h1)⟩
          intro hEq
          subst hEq
          have hz := hinj 0 hLenPos (i + 1) hSuccLt t' h0 h1
          omega

private theorem not_mem_strictTransform_of_restrict_top {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X)
    (Z H : X.IdealSheafData) (hπ : isBlowup π Z)
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) {S : Finset (Fin m)}
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) (hHLocal2 : restrictIdeal2 H U = ⊤)
    (x : (strictTransformIdeal π Z H).subscheme)
    (hxU : (strictTransformIdeal π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) : False := by
  obtain ⟨s, hs, hmem⟩ := exists_mem_coordinate_blowup_chart π c S hπ hDataZ
    ((strictTransformIdeal π Z H).subschemeι.base x) hxU
  have htop : restrictIdeal2 (strictTransformIdeal π Z H)
      (coordinateBlowupChart π c S hπ hDataZ s hs).domain = ⊤ :=
    (coordinateBlowupChart π c S hπ hDataZ s hs).strict_transform_of_restrict_top Z H hHLocal2
  exact not_mem_support_of_restrict_ideal_eq_top (strictTransformIdeal π Z H)
    (coordinateBlowupChart π c S hπ hDataZ s hs).domain
    ((strictTransformIdeal π Z H).subschemeι.base x) hmem htop
    (subschemeInclusion_base_mem_support (strictTransformIdeal π Z H) x)

private theorem strictTransform_restrict_eq_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData)
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (x : (strictTransformIdeal π Z H).subscheme)
    (hx : π.base ((strictTransformIdeal π Z H).subschemeι.base x) ∉ Z.support) :
    ∃ W : (strictTransformIdeal π Z H).subscheme.Opens, x ∈ W ∧
      restrictIdeal2 ((strictTransformIdeal π Z D).comap (strictTransformIdeal π Z H).subschemeι) W =
        restrictIdeal2 (strictTransformIdeal q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (strictTransformIdeal π Z H).subscheme :=
    subscheme_locallyNoetherian _
  have := quasi_compact_off_center_inclusion π Z D
  have := quasi_compact_off_center_inclusion q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hComapComp : (Z.comap H.subschemeι).comap q
      = (Z.comap π).comap (strictTransformIdeal π Z H).subschemeι := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]
  have hNotMemSupport : ∀ z : X₁, z ∈ (π ⁻¹ᵁ Z.support.compl) → π.base z ∉ Z.support := fun z hz => hz
  have hStrictNotMem : ∀ z : (strictTransformIdeal π Z H).subscheme,
      z ∈ ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) →
        q.base z ∉ (Z.comap H.subschemeι).support := by
    intro z hz hmem
    have h1 : z ∈ ((Z.comap H.subschemeι).comap q).support := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [hComapComp, AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    have h2 : (strictTransformIdeal π Z H).subschemeι.base z ∈ (Z.comap π).support := h1
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h2
    have h3 : π.base ((strictTransformIdeal π Z H).subschemeι.base z) ∈ Z.support := h2
    have hz' : π.base ((strictTransformIdeal π Z H).subschemeι.base z) ∉ Z.support := hz
    exact hz' h3
  refine ⟨(strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl), hx, ?_⟩
  rw [restrict_ideal_comap (strictTransformIdeal π Z H).subschemeι
      (strictTransformIdeal π Z D) (π ⁻¹ᵁ Z.support.compl)
      ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    strict_restrict_eq_comap_off_center π Z D _ hNotMemSupport,
    ← restrict_ideal_comap (strictTransformIdeal π Z H).subschemeι
      (D.comap π) (π ⁻¹ᵁ Z.support.compl)
      ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    strict_restrict_eq_comap_off_center q (Z.comap H.subschemeι)
      (D.comap H.subschemeι) _ hStrictNotMem,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]

private theorem strictTransform_restrict_eq_on_chart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} [IsLocallyNoetherian X₁]
    {U : X.Opens} {m : ℕ} {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : CoordinateBlowupChart π c S s) (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain)
    (Z H : X.IdealSheafData) (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (a : Fin m) (ha : a ∈ S) (haNe : a ≠ s) (hH : restrictIdeal2 H U = c.coordinateIdeal {a})
    (D : X.IdealSheafData)
    (hDCases : restrictIdeal2 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrictIdeal2 D U = c.coordinateIdeal {b})
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π) :
    restrictIdeal2 ((strictTransformIdeal π Z D).comap (strictTransformIdeal π Z H).subschemeι)
        ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) =
      restrictIdeal2 (strictTransformIdeal q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) := by
  have : IsLocallyNoetherian (strictTransformIdeal π Z H).subscheme :=
    subscheme_locallyNoetherian _
  have := quasi_compact_off_center_inclusion π Z D
  have := quasi_compact_off_center_inclusion π Z H
  have := quasi_compact_off_center_inclusion q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hsa : s ∉ ({a} : Finset (Fin m)) := by
    simp only [Finset.mem_singleton]
    exact fun h => haNe h.symm
  obtain ⟨s', hs'⟩ := exists_complement_index m ({a} : Finset (Fin m)) hsa
  have hsMem : s' ∈ centerIndicesAfterDeletion m S a := mem_after_deletion_of_index_eq m S a hs hs'
  have hZ' : restrictIdeal2 (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
      = (c.coordinateSubschemeChart hU H {a} hH).coordinateIdeal (centerIndicesAfterDeletion m S a) :=
    coordinate_ideal_on_hypersurface c hU Z H S a hDataZ hH
  have hFa : restrictIdeal2 (strictTransformIdeal π Z H) B.domain = B.chart2.coordinateIdeal {a} :=
    B.strict_transform_of_mem_ne_pivot Z H hs hDataZ a ha haNe hH
  have hMapEq : (B.strictTransformChart hU hB Z H hs hDataZ a ha haNe hH s' hs' q hq).chart2.map
      = (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a} hFa).map :=
    B.strict_transform_chart_map hU hB Z H hs hDataZ a ha haNe hH s' hs' q hq
  rcases hDCases with hCaseEq | ⟨b, hba, hRestrictEq14⟩
  · have hL : restrictIdeal2 ((strictTransformIdeal π Z D).comap (strictTransformIdeal π Z H).subschemeι)
        ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ :=
      restrict_comap_subscheme_top (strictTransformIdeal π Z H) B.domain
        (strictTransformIdeal π Z D) (B.strict_transform_of_restrict_top Z D hCaseEq)
    have hR : restrictIdeal2 (strictTransformIdeal q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
      have h := (B.strictTransformChart hU hB Z H hs hDataZ a ha haNe hH s'
          hs' q hq).strict_transform_of_restrict_top (Z.comap H.subschemeι)
          (D.comap H.subschemeι) (restrict_comap_subscheme_top H U D hCaseEq)
      exact h
    rw [hL, hR]
  · have hb : b ∉ ({a} : Finset (Fin m)) := by
      simp only [Finset.mem_singleton]
      exact hba
    obtain ⟨b', hb'⟩ := exists_complement_index m ({a} : Finset (Fin m)) hb
    have hDCoord : restrictIdeal2 D U = c.coordinateIdeal {complementIndex2 m {a} b'} := by
      rw [hb']
      exact hRestrictEq14
    have hDRestrict : restrictIdeal2 (D.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
        = (c.coordinateSubschemeChart hU H {a} hH).coordinateIdeal {b'} :=
      EtaleCoordinateChart.restrict_remaining_coordinate_ideal c hU H {a} hH b' D hDCoord
    have hiff : (b = s) ↔ (b' = s') := by
      constructor
      · intro h
        apply (complementIndex2 m ({a} : Finset (Fin m))).injective
        rw [hb', hs', h]
      · intro h
        rw [← hb', ← hs', h]
    by_cases hbs : b = s
    · have hL : restrictIdeal2 ((strictTransformIdeal π Z D).comap (strictTransformIdeal π Z H).subschemeι)
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        refine restrict_comap_subscheme_top (strictTransformIdeal π Z H) B.domain
          (strictTransformIdeal π Z D) ?_
        rw [B.strict_transform_coordinate_ideal Z D hs hDataZ b hRestrictEq14, if_pos hbs]
      have hR : restrictIdeal2 (strictTransformIdeal q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        have h := (B.strictTransformChart hU hB Z H hs hDataZ a ha haNe hH s'
            hs' q hq).strict_transform_coordinate_ideal (Z.comap H.subschemeι)
            (D.comap H.subschemeι) hsMem hZ' b' hDRestrict
        rw [if_pos (hiff.mp hbs)] at h
        exact h
      rw [hL, hR]
    · have hL : restrictIdeal2 ((strictTransformIdeal π Z D).comap (strictTransformIdeal π Z H).subschemeι)
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a} hFa).coordinateIdeal {b'} := by
        refine EtaleCoordinateChart.restrict_remaining_coordinate_ideal B.chart2 hB
          (strictTransformIdeal π Z H) {a} hFa b' (strictTransformIdeal π Z D) ?_
        rw [B.strict_transform_coordinate_ideal Z D hs hDataZ b hRestrictEq14, if_neg hbs, hb']
      have hR : restrictIdeal2 (strictTransformIdeal q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.strictTransformChart hU hB Z H hs hDataZ a ha haNe hH s'
              hs' q hq).chart2.coordinateIdeal {b'} := by
        have h := (B.strictTransformChart hU hB Z H hs hDataZ a ha haNe hH s'
            hs' q hq).strict_transform_coordinate_ideal (Z.comap H.subschemeι)
            (D.comap H.subschemeι) hsMem hZ' b' hDRestrict
        rw [if_neg (fun hxx => hbs (hiff.mpr hxx))] at h
        exact h
      rw [hL, hR]
      exact coordinateIdeal_eq_of_map_eq
        (B.chart2.coordinateSubschemeChart hB (strictTransformIdeal π Z H) {a} hFa)
        (B.strictTransformChart hU hB Z H hs hDataZ a ha haNe hH s' hs' q hq).chart2
        hMapEq.symm {b'}

private theorem strictTransform_restrict_eq_near_chart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (hπ : isBlowup π Z)
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ} (c : EtaleCoordinateChart p U m)
    {S : Finset (Fin m)} (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S) {a : Fin m} (ha : a ∈ S)
    (hH : restrictIdeal2 H U = c.coordinateIdeal {a})
    (hDCases : restrictIdeal2 D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrictIdeal2 D U = c.coordinateIdeal {b})
    (x : (strictTransformIdeal π Z H).subscheme)
    (hxU : (strictTransformIdeal π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) :
    ∃ W : (strictTransformIdeal π Z H).subscheme.Opens, x ∈ W ∧
      restrictIdeal2 ((strictTransformIdeal π Z D).comap (strictTransformIdeal π Z H).subschemeι) W =
        restrictIdeal2 (strictTransformIdeal q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (strictTransformIdeal π Z H).subscheme :=
    subscheme_locallyNoetherian _
  have := quasi_compact_off_center_inclusion π Z H
  obtain ⟨s, hs, hmem⟩ := exists_mem_coordinate_blowup_chart π c S hπ hDataZ
    ((strictTransformIdeal π Z H).subschemeι.base x) hxU
  have haNe : a ≠ s := by
    intro hIdealEq10
    have hHCoord : restrictIdeal2 H U = c.coordinateIdeal {s} := by rw [hH, hIdealEq10]
    have hbot := (coordinateBlowupChart π c S hπ hDataZ s hs).pivot_strict_transform_domain_eq_bot
      Z H hs hDataZ hHCoord
    have hx0 : x ∈ (strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ
        (coordinateBlowupChart π c S hπ hDataZ s hs).domain := hmem
    rw [hbot] at hx0
    exact hx0
  obtain ⟨V, hVLeRange, hAffineBasic2, hxV⟩ :=
    (coordinateBlowupChart π c S hπ hDataZ s hs).exists_affine_open_in_domain
      ((strictTransformIdeal π Z H).subschemeι.base x) hmem
  refine ⟨(strictTransformIdeal π Z H).subschemeι ⁻¹ᵁ V, hxV, ?_⟩
  exact strictTransform_restrict_eq_on_chart ((coordinateBlowupChart π c S hπ hDataZ s hs).restrict6 V hVLeRange)
    hU hAffineBasic2 Z H hs hDataZ a ha haNe hH D hDCases q hq

theorem strictTransform_comap_eq_of_lift {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (hLeCenter : H ≤ Z) (hπ : isBlowup π Z)
    (q : (strictTransformIdeal π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (strictTransformIdeal π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (strictTransformIdeal π Z D).comap (strictTransformIdeal π Z H).subschemeι =
      strictTransformIdeal q (Z.comap H.subschemeι) (D.comap H.subschemeι) := by
  refine ext_of_local_restrict_eq _ _ (fun x => ?_)
  by_cases hx : π.base ((strictTransformIdeal π Z H).subschemeι.base x) ∈ Z.support
  · obtain ⟨U, hyU, hU, m, c, S, hZc, hProp⟩ :=
      exists_chart_snc_pair p Z H E hNormalCrossings2 D hD
        (π.base ((strictTransformIdeal π Z H).subschemeι.base x)) hx
    rcases hProp with hHLocal2 | ⟨a, hH, hDCases⟩
    · exact (not_mem_strictTransform_of_restrict_top π Z H hπ c hZc hHLocal2 x hyU).elim
    · exact strictTransform_restrict_eq_near_chart π Z H hπ q hq D hU c hZc
        (mem_of_le_coordinateIdeal hU c Z H S a hLeCenter hH hZc
          (π.base ((strictTransformIdeal π Z H).subschemeι.base x)) hyU hx) hH hDCases x hyU
  · exact strictTransform_restrict_eq_off_center π Z H q hq D x hx

theorem strictTransform_comap_eq {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hNormalCrossings2 : CenterHasNormalCrossings p Z (H :: E)) (hLeCenter : H ≤ Z) (hπ : isBlowup π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (strictTransformIdeal π Z D).comap (strictTransformIdeal π Z H).subschemeι =
      strictTransformIdeal (strictTransformLift π Z H) (Z.comap H.subschemeι) (D.comap H.subschemeι) :=
  strictTransform_comap_eq_of_lift p π Z H E hNormalCrossings2 hLeCenter hπ
    (strictTransformLift π Z H) (strictTransformLift_comm π Z H) D hD

end SchemeGeometry

end
