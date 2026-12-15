/- Reading edition
Establishes restriction formulas for vanishing ideals and proves order one along smooth
irreducible closed subsets containing no ambient component in smooth schemes over
characteristic zero fields.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CoordinateBlowupChartIdealTransforms
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.J.JacobianCoordinateIdealOrder
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.E.ExcludingIntersectingGenericPointPairs
import R.AdditionalResults.V.VanishingIdealLocalAgreementLaws

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry.IdentityPullback

private theorem ideal_le_of_affine_sections_le {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : ∀ V : X.affineOpens, I.ideal V ≤ J.ideal V) : I ≤ J := h

private theorem ring_iso_hom_injective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Injective e.hom.hom :=
  e.commRingCatIsoToRingEquiv.injective

private theorem ring_iso_hom_surjective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective e.hom.hom :=
  e.commRingCatIsoToRingEquiv.surjective

private theorem ring_iso_ker_le {A B : CommRingCat.{u}} (e : A ≅ B) (I : Ideal A) :
    RingHom.ker e.hom.hom ≤ I := by
  intro x hx
  have hx0 : e.hom.hom x = e.hom.hom 0 := by
    simpa [RingHom.mem_ker] using hx
  have hz : x = 0 := ring_iso_hom_injective e hx0
  simp [hz]

private theorem reduced_quotient_of_radical_eq {R : Type u} [CommRing R] (I : Ideal R)
    (h : I.radical = I) : _root_.IsReduced (R ⧸ I) :=
  (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_eq_iff.mp h)

private theorem reduced_localization_of_reduced {R S : Type u} [CommRing R] [CommRing S]
    (alg : Algebra R S) (M : Submonoid R) (hloc : @IsLocalization R _ M S _ alg)
    (hReduced23 : _root_.IsReduced R) : _root_.IsReduced S :=
  @isReduced_localizationPreserves R _ M S _ alg hloc hReduced23

private theorem radical_spectrum_vanishing_ideal {R : Type u} [CommRing R]
    (t : Set (PrimeSpectrum R)) :
    (PrimeSpectrum.vanishingIdeal t).radical = PrimeSpectrum.vanishingIdeal t :=
  (PrimeSpectrum.isRadical_vanishingIdeal t).radical

private theorem reduced_subscheme_of_affine_radical {X : Scheme.{u}} (J : X.IdealSheafData)
    (hIndexJ : ∀ U : X.affineOpens, (J.ideal U).radical = J.ideal U) :
    AlgebraicGeometry.IsReduced J.subscheme := by
  have hst : ∀ y : ↥(J.subscheme), _root_.IsReduced ↑((J.subscheme).presheaf.stalk y) := by
    intro y
    obtain ⟨U, hyU, hU⟩ :=
      AlgebraicGeometry.Scheme.exists_affine_open_mem2 (J.subschemeι.base y)
    have hV : IsAffineOpen (J.subschemeι ⁻¹ᵁ U) := hU.preimage J.subschemeι
    have hy : y ∈ J.subschemeι ⁻¹ᵁ U := hyU
    have hQuotReduced : _root_.IsReduced (↑Γ(X, U) ⧸ J.ideal ⟨U, hU⟩) :=
      reduced_quotient_of_radical_eq _ (hIndexJ ⟨U, hU⟩)
    have hReduced : _root_.IsReduced ↑Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U) := by
      refine ⟨fun z hz => ?_⟩
      obtain ⟨n, hn⟩ := hz
      apply ring_iso_hom_injective (J.subschemeObjIso ⟨U, hU⟩)
      rw [map_zero]
      refine hQuotReduced.eq_zero _ ⟨n, ?_⟩
      rw [← map_pow, hn, map_zero]
    show _root_.IsReduced
      ↑((J.subscheme).presheaf.stalk ((⟨y, hy⟩ : ↥(J.subschemeι ⁻¹ᵁ U)) : ↥(J.subscheme)))
    exact reduced_localization_of_reduced _ (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (hV.isLocalization_stalk ⟨y, hy⟩) hReduced
  have := hst
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk _

private theorem reduced_vanishing_ideal_subscheme {X : Scheme.{u}} (Z : Closeds ↥X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  refine reduced_subscheme_of_affine_radical _ (fun U => ?_)
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact radical_spectrum_vanishing_ideal _

private theorem support_vanishing_ideal3 {X : Scheme.{u}} (Z : Closeds ↥X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem radical_vanishing_ideal {X : Scheme.{u}} (Z : Closeds ↥X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).radical
      = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact Scheme.IdealSheafData.gc.u_l_u_eq_u Z

private theorem le_vanishing_ideal_of_subset_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have h' : Z ≤ I.support := h
  exact (Scheme.IdealSheafData.gc I Z).mp h'

private theorem radical_comap_open_immersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (hI : I.radical = I) :
    (I.comap f).radical = I.comap f := by
  refine le_antisymm (ideal_le_of_affine_sections_le ?_) (Scheme.IdealSheafData.le_radical _)
  intro V
  have hV : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) := fun x hx => ⟨x, hx, rfl⟩
  have hIdealMap := Scheme.IdealSheafData.comap_ideal_eq_map I f
    ⟨f ''ᵁ (V : X.Opens), hV⟩ V e
  have hiso : f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e
      = (f.appIso (V : X.Opens)).hom := (Scheme.Hom.appIso_hom' f (V : X.Opens)).symm
  have hsurj : Function.Surjective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := by
    rw [hiso]; exact ring_iso_hom_surjective _
  have hKerLe8 : RingHom.ker (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom
      ≤ I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩ := by
    rw [hiso]; exact ring_iso_ker_le _ _
  have hRadicalEq : (I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩).radical
      = I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩ := by
    rw [← Scheme.IdealSheafData.radical_ideal, hI]
  have hrw : ((I.comap f).ideal V).radical = (I.comap f).ideal V := by
    rw [hIdealMap, ← Ideal.map_radical_of_surjective hsurj hKerLe8, hRadicalEq]
  exact le_of_eq ((Scheme.IdealSheafData.radical_ideal (I.comap f) V).trans hrw)

private theorem radical_ker_of_reduced_affine_source {A B : Scheme.{u}} (g : A ⟶ B)
    [AlgebraicGeometry.IsAffineHom g] [AlgebraicGeometry.IsReduced A] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm (ideal_le_of_affine_sections_le ?_) (Scheme.IdealSheafData.le_radical _)
  intro V
  have key : ∀ y : Γ(B, (V : B.Opens)), y ∈ (Scheme.Hom.ker g).ideal V ↔
      (Scheme.Hom.app g (V : B.Opens)).hom y = 0 := by
    intro y
    rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    simp [Scheme.IdealSheafData.ideal_bot, Ideal.mem_comap, Pi.bot_apply, Submodule.mem_bot]
  rw [Scheme.IdealSheafData.radical_ideal]
  intro y hy
  obtain ⟨n, hn⟩ := hy
  refine (key y).2 ?_
  have : _root_.IsReduced Γ(A, g ⁻¹ᵁ (V : B.Opens)) := inferInstance
  refine IsNilpotent.eq_zero ⟨n, ?_⟩
  rw [← map_pow]
  exact (key _).1 hn

private theorem is_iso_pullback_snd_of_ideal_le {X : Scheme.{u}} (H J : X.IdealSheafData)
    (h : H ≤ J) : IsIso (Limits.pullback.snd H.subschemeι J.subschemeι) := by
  have hKerLe8 : Scheme.Hom.ker H.subschemeι ≤ Scheme.Hom.ker J.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact h
  have liftHom : AlgebraicGeometry.IsClosedImmersion.lift H.subschemeι J.subschemeι hKerLe8
      ≫ H.subschemeι = J.subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ hKerLe8
  have liftHom2 : AlgebraicGeometry.IsClosedImmersion.lift H.subschemeι J.subschemeι hKerLe8
      ≫ H.subschemeι = 𝟙 J.subscheme ≫ J.subschemeι := by
    rw [liftHom, Category.id_comp]
  refine ⟨Limits.pullback.lift _ _ liftHom2, ?_, Limits.pullback.lift_snd _ _ liftHom2⟩
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
    have hmono : Mono H.subschemeι := inferInstance
    apply hmono.right_cancellation
    rw [Category.assoc, liftHom, Limits.pullback.condition]
  · rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id, Category.id_comp]

private theorem vanishing_ideal_comap_subscheme {X : Scheme.{u}} (H : X.IdealSheafData)
    (Z : Closeds ↥X) (hSubset56 : (Z : Set ↥X) ⊆ (H.support : Set ↥X))
    (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = H.subschemeι.base ⁻¹' (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι =
      Scheme.IdealSheafData.vanishingIdeal S := by
  have hReduced23 : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := reduced_vanishing_ideal_subscheme Z
  have hHVanish : H ≤ Scheme.IdealSheafData.vanishingIdeal Z :=
    le_vanishing_ideal_of_subset_support H Z hSubset56
  have : IsIso (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    is_iso_pullback_snd_of_ideal_le H _ hHVanish
  have : AlgebraicGeometry.IsOpenImmersion (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) := inferInstance
  have : AlgebraicGeometry.IsReduced (Limits.pullback H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have hRadical8 : ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι :=
    radical_ker_of_reduced_affine_source (Limits.pullback.fst H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).support = S := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    show ⇑H.subschemeι ⁻¹'
      ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set ↥X) = (S : Set ↥(H.subscheme))
    rw [support_vanishing_ideal3, hS]
  calc (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι
      = ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).radical := hRadical8.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).support) :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal S := by rw [hsupp]

private theorem support_vanishing_ideal_comap_open {W : Scheme.{u}} (U : W.Opens) (T : Closeds ↥W) :
    ((((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).support) : Set ↥(U.toScheme))
      = U.ι.base ⁻¹' (T : Set ↥W) := by
  rw [Scheme.IdealSheafData.support_comap]
  show ⇑U.ι ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal T).support : Set ↥W)
    = ⇑U.ι ⁻¹' (T : Set ↥W)
  rw [support_vanishing_ideal3]

private theorem comap_open_eq_vanishing_of_support {W : Scheme.{u}} (U : W.Opens)
    (T : Closeds ↥W) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι
      = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).support) := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  exact (radical_comap_open_immersion U.ι _ (radical_vanishing_ideal T)).symm

private theorem le_comap_vanishing_of_subset_support {W : Scheme.{u}} (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W)
    (hPreimageSub2 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme))) :
    H ≤ (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι := by
  rw [comap_open_eq_vanishing_of_support U T]
  refine le_vanishing_ideal_of_subset_support H _ ?_
  rw [support_vanishing_ideal_comap_open]
  exact hPreimageSub2

private theorem vanishing_ideal_comap_open_subscheme {W : Scheme.{u}} (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W))
    (hPreimageSub2 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme))) :
    ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).comap H.subschemeι =
      Scheme.IdealSheafData.vanishingIdeal S := by
  rw [comap_open_eq_vanishing_of_support U T]
  refine vanishing_ideal_comap_subscheme H _ ?_ S ?_
  · rw [support_vanishing_ideal_comap_open]
    exact hPreimageSub2
  · rw [hS, support_vanishing_ideal_comap_open, ← Set.preimage_comp]
    rfl

private theorem exists_comap_subscheme_pullback_iso {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ∃ α : (I.comap f).subscheme ⟶ Limits.pullback f I.subschemeι,
      IsIso α ∧ α ≫ Limits.pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
  ⟨(I.comapIso f).hom, inferInstance, Scheme.IdealSheafData.comapIso_hom_fst I f⟩

private theorem smooth_comap_subscheme_of_smooth_snd {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (g : Y ⟶ S)
    (hSmooth31 : AlgebraicGeometry.Smooth (I.subschemeι ≫ g))
    (hsnd : AlgebraicGeometry.Smooth (Limits.pullback.snd f I.subschemeι)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by
  obtain ⟨α, hα, hFactor17⟩ := exists_comap_subscheme_pullback_iso f I
  have key : (I.comap f).subschemeι ≫ f ≫ g
      = α ≫ (Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ g) := by
    calc (I.comap f).subschemeι ≫ f ≫ g
        = (α ≫ Limits.pullback.fst f I.subschemeι) ≫ f ≫ g := by rw [hFactor17]
      _ = α ≫ ((Limits.pullback.fst f I.subschemeι ≫ f) ≫ g) := by simp
      _ = α ≫ ((Limits.pullback.snd f I.subschemeι ≫ I.subschemeι) ≫ g) := by
            rw [Limits.pullback.condition]
      _ = α ≫ (Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ g) := by simp
  rw [key]
  have := hα
  have := hSmooth31
  have := hsnd
  infer_instance

private theorem exists_irreducible_component_mem (α : Type u) [TopologicalSpace α] (x : α) :
    ∃ C ∈ irreducibleComponents α, x ∈ C :=
  ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
    mem_irreducibleComponent⟩

theorem vanishing_ideal_comap_open_immersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (T : Closeds ↥Y) (S : Closeds ↥X)
    (hS : (S : Set ↥X) = f.base ⁻¹' (T : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap f =
      Scheme.IdealSheafData.vanishingIdeal S := by
  have hRadical8 := radical_comap_open_immersion f
    (Scheme.IdealSheafData.vanishingIdeal T) (radical_vanishing_ideal T)
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal T).comap f).support = S := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    show ⇑f ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal T).support : Set ↥Y) = (S : Set ↥X)
    rw [support_vanishing_ideal3, hS]
  calc (Scheme.IdealSheafData.vanishingIdeal T).comap f
      = ((Scheme.IdealSheafData.vanishingIdeal T).comap f).radical := hRadical8.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal T).comap f).support) :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal S := by rw [hsupp]

theorem comap_subscheme_self_eq_bot (X : Scheme.{u}) (I : X.IdealSheafData) :
    I.comap I.subschemeι = ⊥ := by
  refine le_antisymm ?_ bot_le
  have h := Scheme.IdealSheafData.comap_map_le (⊥ : (I.subscheme).IdealSheafData) I.subschemeι
  rwa [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι] at h

theorem local_agreement_on_subscheme : VanishingIdealSubschemeAgreement.{u} := by
  intro W N U H T S x hS hPreimageSub2 hN
  simp only [vanishing_ideal_assignment_apply] at hN ⊢
  obtain ⟨V, hxV, hVSub⟩ := (ideals_agree_near_iff _ _ _).1 hN
  have hrange : Set.range ⇑(((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ U.ι)
      ⊆ Set.range ⇑V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    have hy : ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι y
        ∈ (((H.subschemeι ≫ U.ι) ⁻¹ᵁ V : (H.subscheme).Opens) : Set ↥(H.subscheme)) := by
      rw [← Scheme.Opens.range_ι ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V)]
      exact ⟨y, rfl⟩
    exact hy
  obtain ⟨g, hg⟩ : ∃ g : ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).toScheme ⟶ V.toScheme,
      g ≫ V.ι = ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ U.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.lift V.ι _ hrange,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hrange⟩
  refine (ideals_agree_near_iff _ _ _).2 ⟨(H.subschemeι ≫ U.ι) ⁻¹ᵁ V, hxV, ?_⟩
  have e : ∀ I : W.IdealSheafData,
      ((I.comap U.ι).comap H.subschemeι).comap ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι
        = (I.comap V.ι).comap g := by
    intro I
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
      ← hg, ← Scheme.IdealSheafData.comap_comp]
  rw [e N, hVSub, ← e, vanishing_ideal_comap_open_subscheme U H T S hS hPreimageSub2]

theorem smooth_subscheme_of_ideal_eq {X S : Scheme.{u}} (f : X ⟶ S) {K K' : X.IdealSheafData}
    (h : K = K') (hSmooth31 : AlgebraicGeometry.Smooth (K'.subschemeι ≫ f)) :
    AlgebraicGeometry.Smooth (K.subschemeι ≫ f) := by
  subst h
  exact hSmooth31

theorem smooth_subscheme_comap_open {X Y S : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (g : Y ⟶ S)
    (hSmooth31 : AlgebraicGeometry.Smooth (I.subschemeι ≫ g)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by
  have : AlgebraicGeometry.Smooth (Limits.pullback.snd f I.subschemeι) := inferInstance
  exact smooth_comap_subscheme_of_smooth_snd f I g hSmooth31 inferInstance

theorem smooth_vanishing_on_cartier_divisor {k : Type u} [Field k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (_hH : SchemeGeometry.IsSmoothEffectiveCartierDivisor (U.ι ≫ p) H)
    (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W))
    (hPreimageSub2 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hT : AlgebraicGeometry.Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ H.subschemeι ≫ U.ι ≫ p) := by
  have hEq := vanishing_ideal_comap_open_subscheme U H T S hS hPreimageSub2
  refine smooth_subscheme_of_ideal_eq (H.subschemeι ≫ U.ι ≫ p) hEq.symm ?_
  have hIndexJ : AlgebraicGeometry.Smooth
      (((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι ≫ U.ι ≫ p) :=
    smooth_subscheme_comap_open U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT
  have : IsIso (Limits.pullback.snd H.subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι) :=
    is_iso_pullback_snd_of_ideal_le H _ (le_comap_vanishing_of_subset_support U H T hPreimageSub2)
  have hsnd : AlgebraicGeometry.Smooth (Limits.pullback.snd H.subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι) := inferInstance
  exact smooth_comap_subscheme_of_smooth_snd H.subschemeι
    ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) (U.ι ≫ p) hIndexJ hsnd

theorem order_vanishing_at_generic_eq_one {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (T : Closeds ↥W)
    (hIrred11 : IsIrreducible (T : Set ↥W))
    (hSmooth31 : AlgebraicGeometry.Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p))
    (hcomp : ∀ C ∈ irreducibleComponents ↥W, ¬ C ⊆ (T : Set ↥W))
    (x : ↥W) (hx : x ∈ (T : Set ↥W)) :
    SchemeGeometry.orderAt (Scheme.IdealSheafData.vanishingIdeal T) x = 1 := by
  have hp' : AlgebraicGeometry.Smooth p := hp
  have hSmoothT : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p) := hSmooth31
  have hSupportT : (Scheme.IdealSheafData.vanishingIdeal T).support = T :=
    support_vanishing_ideal3 T
  have hxSupport : x ∈ (Scheme.IdealSheafData.vanishingIdeal T).support := by
    rw [hSupportT]; exact hx
  obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
    SchemeGeometry.exists_chart_for_smooth_center p
      (Scheme.IdealSheafData.vanishingIdeal T) x hxSupport
  rcases S.eq_empty_or_nonempty with hSEmpty | ⟨j, hj⟩
  · exfalso
    have key : ∀ y : ↥(U.toScheme),
        SchemeGeometry.orderAt (Scheme.IdealSheafData.vanishingIdeal T) (U.ι.base y) = ⊤ := by
      intro y
      have h1 : SchemeGeometry.restrictIdeal2 (Scheme.IdealSheafData.vanishingIdeal T) U
          = c.coordinateIdeal (∅ : Finset (Fin m)) := by rw [hD, hSEmpty]
      have h2 : (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι
          = (⊥ : (SchemeGeometry.affineCoordinateSpace k m).IdealSheafData).comap c.map := by
        rw [← SchemeGeometry.restrict_ideal_eq_comap, h1, SchemeGeometry.EtaleCoordinateChart.coordinate_ideal_eq_comap,
          SchemeGeometry.coordinate_subspace_ideal_empty]
      have h3 : SchemeGeometry.stalkIdeal ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) y
          = SchemeGeometry.stalkIdeal (⊥ : (U.toScheme).IdealSheafData) y := by
        rw [h2, SchemeGeometry.stalk_ideal_comap, SchemeGeometry.stalk_ideal_bot, Ideal.map_bot,
          SchemeGeometry.stalk_ideal_bot]
      have h4 : SchemeGeometry.orderAt ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) y = ⊤ := by
        rw [SchemeGeometry.order_at_eq_of_stalk_eq h3, SchemeGeometry.order_at_bot]
      exact (SchemeGeometry.order_at_comap_open_immersion U.ι
        (Scheme.IdealSheafData.vanishingIdeal T) y).symm.trans h4
    have hUT : (U : Set ↥W) ⊆ (T : Set ↥W) := by
      intro z hz
      have hrange : Set.range U.ι.base = (U : Set ↥W) := by simp
      obtain ⟨y, rfl⟩ : z ∈ Set.range U.ι.base := by rw [hrange]; exact hz
      have hCodimPos : (1 : ℕ∞) ≤ SchemeGeometry.orderAt (Scheme.IdealSheafData.vanishingIdeal T)
          (U.ι.base y) := by
        rw [key y]; exact le_top
      have h7 := (SchemeGeometry.one_le_order_at_iff_mem_support _ _).1 hCodimPos
      rw [hSupportT] at h7
      exact h7
    obtain ⟨C, hC, hxC⟩ := exists_irreducible_component_mem (↥W) x
    refine hcomp C hC ?_
    intro z hzC
    by_contra hMemT10
    obtain ⟨w, hwU, hwT, hwC⟩ := hC.1.2 (U : Set ↥W) ((T : Set ↥W)ᶜ) U.isOpen
      T.2.isOpen_compl ⟨x, hxC, hxU⟩ ⟨z, hzC, hMemT10⟩
    exact hwC (hUT hwT)
  · exact SchemeGeometry.coordinate_ideal_order_eq_one p hU c S j hj
      (Scheme.IdealSheafData.vanishingIdeal T) hD x hxU hxSupport

end SchemeGeometry.IdentityPullback

end
