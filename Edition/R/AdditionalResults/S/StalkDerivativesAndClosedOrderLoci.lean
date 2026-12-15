/- Reading edition
Computes derivative ideals on stalks and uses smoothness in characteristic zero to
establish exact finite order drops and express positive order loci as closed supports.
-/

import Mathlib
import R.AdditionalResults.M.MaximalIdealGeneratorsAndDualDerivations
import R.AdditionalResults.D.DerivativeIdealsOfCommutativeAlgebras
import R.AdditionalResults.D.DerivativeIdealsUnderLocalization
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.O.OrderOfIdealInLocalRing
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.E.EulerDerivationAndIdealOrder

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

noncomputable def stalkBaseRingHom (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x (Opens.mem_top x)).hom.comp (baseRingHom2 k p ⊤)

@[reducible] noncomputable def stalkAlgebra4 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : Algebra k (X.presheaf.stalk x) :=
  (stalkBaseRingHom k p x).toAlgebra

theorem stalk_algebra_map_eq (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    @algebraMap k (X.presheaf.stalk x) _ _ (stalkAlgebra4 k p x) = stalkBaseRingHom k p x :=
  rfl

theorem germ_comp_base_ring_hom (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (baseRingHom2 k p U) = stalkBaseRingHom k p x := by
  have hle : U ≤ (⊤ : X.Opens) := le_top
  have key : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ U x hx
      = X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x) := by
    simp
  have hGermComp : (X.presheaf.germ U x hx).hom.comp (X.presheaf.map (homOfLE hle).op).hom
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom := by
    rw [← CommRingCat.hom_comp, key]
  show (X.presheaf.germ U x hx).hom.comp (baseRingHom2 k p U)
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom.comp (baseRingHom2 k p ⊤)
  rw [← hGermComp, RingHom.comp_assoc, restrict_comp_baseRingHom k p hle]

theorem germ_base_ring_hom_apply (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) (a : k) :
    (X.presheaf.germ U x hx).hom (baseRingHom2 k p U a) = stalkBaseRingHom k p x a :=
  DFunLike.congr_fun (germ_comp_base_ring_hom k p U x hx) a

theorem is_scalar_tower_sections_stalk (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U)
    [Algebra k Γ(X, U)] [Algebra k (X.presheaf.stalk x)] [Algebra Γ(X, U) (X.presheaf.stalk x)]
    (hU : algebraMap k Γ(X, U) = baseRingHom2 k p U)
    (hLocalProperty : algebraMap k (X.presheaf.stalk x) = stalkBaseRingHom k p x)
    (hAlgebraMapEq6 : algebraMap Γ(X, U) (X.presheaf.stalk x) = (X.presheaf.germ U x hx).hom) :
    IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := by
  refine IsScalarTower.of_algebraMap_eq' ?_
  rw [hLocalProperty, hAlgebraMapEq6, hU, germ_comp_base_ring_hom]

theorem stalk_deriv_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) :
    stalkIdeal (derivIdealSheaf k p I) x =
      @derivIdeal k _ _ _ (stalkAlgebra4 k p x) (stalkIdeal I x) := by
  rcases isEmpty_or_nonempty {U : X.affineOpens // x ∈ U.1.1} with hE | ⟨⟨U, hx⟩⟩
  · have h1 : ∀ J : X.IdealSheafData, stalkIdeal J x = ⊥ := fun J =>
      iSup_of_empty (fun U : {U : X.affineOpens // x ∈ U.1.1} =>
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1))
    rw [h1 (derivIdealSheaf k p I), h1 I]
    exact (@derivIdeal_bot k _ _ _ (stalkAlgebra4 k p x)).symm
  · have hU : IsAffineOpen U.1 := U.2
    let exists_poly_relation2 : Algebra k Γ(X, U.1) := sectionsAlgebra4 k p U.1
    let algStalk : Algebra k (X.presheaf.stalk x) := stalkAlgebra4 k p x
    let germAlgebra6 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
      (X.presheaf.germ U.1 x hx).hom.toAlgebra
    have : IsScalarTower k Γ(X, U.1) (X.presheaf.stalk x) :=
      is_scalar_tower_sections_stalk k p U.1 x hx rfl rfl rfl
    have : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
      kaehler_finitePresentation_sections k p U rfl
    have hIsLocU : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    rw [stalk_ideal_eq_germ_map (derivIdealSheaf k p I) x U hx,
      stalk_ideal_eq_germ_map I x U hx, derivIdealSheaf_ideal]
    exact map_deriv_ideal (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (I.ideal U)

theorem stalk_iterated_deriv_ideal_sheaf (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (x : X) :
    stalkIdeal (iteratedDerivIdealSheaf k p r I) x =
      @iteratedDerivIdeal k _ _ _ (stalkAlgebra4 k p x) r (stalkIdeal I x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have h := stalk_deriv_ideal_sheaf k p (iteratedDerivIdealSheaf k p r I) x
      rw [iteratedDerivIdealSheaf_succ, h, ih, iteratedDerivIdeal_succ]

theorem le_order_at_deriv_of_succ_le (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n : ℕ) (h : ((n + 1 : ℕ) : ℕ∞) ≤ orderAt I x) :
    (n : ℕ∞) ≤ orderAt (derivIdealSheaf k p I) x := by
  rw [le_order_at_iff_stalk_le_pow] at h ⊢
  rw [stalk_deriv_ideal_sheaf k p I x]
  have key := @derivIdeal_le_pow_pred k _ _ _ (stalkAlgebra4 k p x)
    (stalkIdeal I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + 1) h
  rwa [Nat.add_sub_cancel] at key

theorem le_order_at_iterated_deriv_of_add_le (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n r : ℕ) (h : ((n + r : ℕ) : ℕ∞) ≤ orderAt I x) :
    (n : ℕ∞) ≤ orderAt (iteratedDerivIdealSheaf k p r I) x := by
  rw [le_order_at_iff_stalk_le_pow] at h ⊢
  rw [stalk_iterated_deriv_ideal_sheaf k p r I x]
  have key := @iteratedDerivIdeal_le_pow_sub k _ _ _ (stalkAlgebra4 k p x)
    (stalkIdeal I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + r) r h
  rwa [Nat.add_sub_cancel] at key

theorem order_locus_subset_iterated_deriv (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (r m : ℕ) :
    orderLocus I m ⊆ orderLocus (iteratedDerivIdealSheaf k p r I) (m - r) := by
  rcases Nat.lt_or_ge m r with h | h
  · rw [show m - r = 0 from Nat.sub_eq_zero_of_le (le_of_lt h), order_locus_zero]
    exact Set.subset_univ _
  · intro x hx
    rw [mem_order_locus_iff] at hx ⊢
    refine le_order_at_iterated_deriv_of_add_le k p I x (m - r) r ?_
    rw [Nat.sub_add_cancel h]
    exact hx

private theorem formally_smooth_of_algebra_map_equiv (k : Type u) [CommRing k] (R : Type u)
    [CommRing R] [Algebra k R] (e : k ≃+* R) (he : ∀ x : k, e x = algebraMap k R x) :
    Algebra.FormallySmooth k R := by
  have : Algebra.FormallySmooth k k := inferInstance
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun x => he x))

theorem formally_smooth_affine_sections (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) [Algebra k Γ(X, U)]
    (h : algebraMap k Γ(X, U) = baseRingHom2 k p U) :
    Algebra.FormallySmooth k Γ(X, U) := by
  have hQ : RingHom.Smooth (p.appLE ⊤ U (le_preimage_top k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (le_preimage_top k p U)
  let algU : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (le_preimage_top k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have : Algebra.FormallySmooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hS.formallySmooth
  let algSpec : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toAlgebra
  have : Algebra.FormallySmooth k Γ(Spec (CommRingCat.of k), ⊤) :=
    formally_smooth_of_algebra_map_equiv k Γ(Spec (CommRingCat.of k), ⊤)
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv (fun _ => rfl)
  have : IsScalarTower k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' (h.trans rfl)
  exact Algebra.FormallySmooth.comp k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U)

private theorem noetherian_affine_sections_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) : IsNoetherianRing Γ(X, U) := by
  have : IsNoetherianRing k := inferInstance
  have hQ : RingHom.Smooth (p.appLE ⊤ U (le_preimage_top k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (le_preimage_top k p U)
  let algU : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (le_preimage_top k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have e : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    isNoetherianRing_of_surjective k (↥Γ(Spec (CommRingCat.of k), ⊤)) e.toRingHom e.surjective
  obtain ⟨n, f, hf, -⟩ := hS.finitePresentation
  exact isNoetherianRing_of_surjective
    (MvPolynomial (Fin n) (↥Γ(Spec (CommRingCat.of k), ⊤))) (↥Γ(X, U)) f.toRingHom hf

theorem noetherian_stalk_of_smooth (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := ⟨fun U => noetherian_affine_sections_of_smooth k p U.1 U.2⟩
  infer_instance

private theorem exists_affine_open_mem2 (X : Scheme.{u}) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U :=
  ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange, X.affineCover.covers x,
    isAffineOpen_opensRange _⟩

theorem formally_smooth_stalk (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    @Algebra.FormallySmooth k _ _ _ (stalkAlgebra4 k p x) := by
  obtain ⟨U, hxU, hU⟩ := exists_affine_open_mem2 X x
  let algU2 : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let algStalk3 : Algebra k (X.presheaf.stalk x) := stalkAlgebra4 k p x
  let algGerm : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have hTowerGerm : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    is_scalar_tower_sections_stalk k p U x hxU rfl rfl rfl
  have hSmoothU : Algebra.FormallySmooth k Γ(X, U) := formally_smooth_affine_sections k p U hU rfl
  have hIsLocGerm : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have hSmoothGerm : Algebra.FormallySmooth Γ(X, U) (X.presheaf.stalk x) :=
    Algebra.FormallySmooth.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp k Γ(X, U) (X.presheaf.stalk x)

private theorem finite_kaehler_of_localization (k A B : Type u) [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B]
    (hfin : Module.Finite A (KaehlerDifferential k A)) :
    Module.Finite B (KaehlerDifferential k B) := by
  have := hfin
  have : IsLocalizedModule M (KaehlerDifferential.map k k A B) := inferInstance
  have hbc : IsBaseChange B (KaehlerDifferential.map k k A B) :=
    IsLocalizedModule.isBaseChange M B (KaehlerDifferential.map k k A B)
  have : Module.Finite B (TensorProduct A B (KaehlerDifferential k A)) := inferInstance
  exact Module.Finite.equiv hbc.equiv

theorem finite_kaehler_stalk (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalkAlgebra4 k p x
    Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let algStalk3 : Algebra k (X.presheaf.stalk x) := stalkAlgebra4 k p x
  show Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x))
  obtain ⟨U, hxU, hUSpec⟩ := exists_affine_open_mem2 X x
  let algU : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let algGerm : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    is_scalar_tower_sections_stalk k p U x hxU rfl rfl rfl
  have : IsLocalization (hUSpec.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hUSpec.isLocalization_stalk ⟨x, hxU⟩
  have : Module.FinitePresentation Γ(X, U) (KaehlerDifferential k Γ(X, U)) :=
    kaehler_finitePresentation_sections k p ⟨U, hUSpec⟩ rfl
  exact finite_kaehler_of_localization k Γ(X, U) (X.presheaf.stalk x)
    (hUSpec.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl inferInstance

private theorem free_kaehler_of_formally_smooth_local (k : Type u) [Field k] (A : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    [Module.Finite A (KaehlerDifferential k A)] :
    Module.Free A (KaehlerDifferential k A) := by
  have _h1 : Module.FinitePresentation A (KaehlerDifferential k A) :=
    Module.finitePresentation_of_finite ..
  have _h2 : Module.Projective A (KaehlerDifferential k A) := inferInstance
  have hFlatKaehler : Module.Flat A (KaehlerDifferential k A) := inferInstance
  exact Module.free_of_flat_of_isLocalRing

theorem free_kaehler_stalk (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalkAlgebra4 k p x
    Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let algStalk : Algebra k (X.presheaf.stalk x) := stalkAlgebra4 k p x
  have hNoetherian9 : IsNoetherianRing (X.presheaf.stalk x) := noetherian_stalk_of_smooth k p x
  have hSmoothStalk : Algebra.FormallySmooth k (X.presheaf.stalk x) := formally_smooth_stalk k p x
  have hFinKaehler : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    finite_kaehler_stalk k p x
  exact free_kaehler_of_formally_smooth_local k (X.presheaf.stalk x)

theorem is_unit_pos_nat_cast_stalk (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : X.presheaf.stalk x) := by
  have hnNe : ((n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : IsUnit ((n : ℕ) : k) := IsUnit.mk0 _ hnNe
  have h := hk.map (stalkBaseRingHom k p x)
  rwa [map_natCast] at h

private theorem formally_smooth_algebraic_field (k : Type u) [Field k] [CharZero k] (L : Type u)
    [Field L] [Algebra k L] (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [Algebra k A₀] [Algebra A₀ L]
    [IsScalarTower k A₀ L] [Algebra.FormallySmooth k A₀] [Algebra.IsAlgebraic A₀ L]
    (hinj : Function.Injective (algebraMap A₀ L)) :
    Algebra.FormallySmooth k L := by
  have hunit : ∀ y : nonZeroDivisors A₀, IsUnit (algebraMap A₀ L y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr (fun hy => ?_)
    have h0 : (y : A₀) = 0 := hinj (by rw [hy, map_zero])
    exact nonZeroDivisors.coe_ne_zero y h0
  let algFrac : Algebra (FractionRing A₀) L := (IsLocalization.lift hunit).toAlgebra
  have hTowerFrac : IsScalarTower k A₀ (FractionRing A₀) := inferInstance
  have hTowerFracL : IsScalarTower A₀ (FractionRing A₀) L :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq hunit a).symm)
  have hTowerKFracL : IsScalarTower k (FractionRing A₀) L := by
    refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
    rw [IsScalarTower.algebraMap_apply k A₀ (FractionRing A₀) c,
      ← IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) L,
      ← IsScalarTower.algebraMap_apply k A₀ L]
  have hSmoothFrac : Algebra.FormallySmooth A₀ (FractionRing A₀) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A₀)
  have hSmoothKFrac : Algebra.FormallySmooth k (FractionRing A₀) :=
    Algebra.FormallySmooth.comp k A₀ (FractionRing A₀)
  have hCharZero6 : CharZero (FractionRing A₀) :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap k (FractionRing A₀)))
  have hAlgebraic12 : Algebra.IsAlgebraic (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    obtain ⟨q, hqMonic, hqa⟩ := (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic A₀ a)
    refine ⟨q.map (algebraMap A₀ (FractionRing A₀)), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff
        (IsFractionRing.injective A₀ (FractionRing A₀))).mpr hqMonic
    · rw [Polynomial.aeval_map_algebraMap]
      exact hqa
  have hSep : Algebra.IsSeparable (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    exact (minpoly.irreducible
      ((Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic (FractionRing A₀) a).isIntegral)).separable
  have hEtaleFrac : Algebra.FormallyEtale (FractionRing A₀) L :=
    Algebra.FormallyEtale.of_isSeparable ..
  have hSmoothFracL : Algebra.FormallySmooth (FractionRing A₀) L := inferInstance
  exact Algebra.FormallySmooth.comp k (FractionRing A₀) L

private theorem formally_smooth_of_trans_basis (k : Type u) [Field k] [CharZero k]
    (L : Type u) [Field L] [Algebra k L] {ι : Type u} {x : ι → L}
    (hx : IsTranscendenceBasis k x) : Algebra.FormallySmooth k L := by
  have hai : AlgebraicIndependent k x := hx.1
  have hSmoothAdjoin : Algebra.FormallySmooth k ↥(Algebra.adjoin k (Set.range x)) :=
    Algebra.FormallySmooth.of_equiv hai.aevalEquiv
  have hAlgAdjoin : Algebra.IsAlgebraic ↥(Algebra.adjoin k (Set.range x)) L := hx.isAlgebraic
  have hDomainAdjoin : IsDomain ↥(Algebra.adjoin k (Set.range x)) := inferInstance
  exact formally_smooth_algebraic_field k L ↥(Algebra.adjoin k (Set.range x))
    (fun a b h => Subtype.ext h)

private theorem formally_smooth_field_char_zero (k : Type u) [Field k] [CharZero k] (L : Type u) [Field L]
    [Algebra k L] : Algebra.FormallySmooth k L := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k L
  exact formally_smooth_of_trans_basis k L hB

theorem formally_smooth_stalk_residue_field (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X)
    [Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x))]
    (_h : algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
      (IsLocalRing.residue (X.presheaf.stalk x)).comp (stalkBaseRingHom k p x)) :
    Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
  formally_smooth_field_char_zero k (IsLocalRing.ResidueField (X.presheaf.stalk x))

theorem order_at_iterated_deriv_eq_sub (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (x : X) {r : ℕ} (hr : orderAt I x = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    orderAt (iteratedDerivIdealSheaf k p j I) x = ((r - j : ℕ) : ℕ∞) := by
  let algStalk : Algebra k (X.presheaf.stalk x) := stalkAlgebra4 k p x
  have hNoetherian9 : IsNoetherianRing (X.presheaf.stalk x) := noetherian_stalk_of_smooth k p x
  have hSmoothStalk : Algebra.FormallySmooth k (X.presheaf.stalk x) := formally_smooth_stalk k p x
  have hFinKaehler : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    finite_kaehler_stalk k p x
  have hFreeKaehler : Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    free_kaehler_stalk k p x
  let algResidue : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (stalkBaseRingHom k p x)).toAlgebra
  have hTowerGerm : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hSmoothResidue : Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    formally_smooth_stalk_residue_field k p x rfl
  obtain ⟨h, y, δ, hSpanTop17, hδ⟩ := exists_generators_dual_derivations k (X.presheaf.stalk x)
  have hI' : idealOrder (stalkIdeal I x) = (r : ℕ∞) := by
    rw [← order_at_eq_stalk_order]; exact hr
  rw [order_at_eq_stalk_order, stalk_iterated_deriv_ideal_sheaf k p j I x]
  exact idealOrder_iteratedDerivIdeal_of_units k y δ hδ hSpanTop17
    (fun n hn => is_unit_pos_nat_cast_stalk k p x hn) hI' hj

private theorem enat_eq_top_or_nat_cast (a : ℕ∞) : a = ⊤ ∨ ∃ n : ℕ, a = (n : ℕ∞) := by
  rcases eq_or_ne a ⊤ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨a.toNat, (ENat.natCast_toNat h).symm⟩

theorem order_locus_iterated_deriv_eq (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    {r m : ℕ} (h : r < m) :
    orderLocus (iteratedDerivIdealSheaf k p r I) (m - r) = orderLocus I m := by
  refine Set.Subset.antisymm ?_ (order_locus_subset_iterated_deriv k p I r m)
  intro x hx
  rw [mem_order_locus_iff] at hx ⊢
  rcases enat_eq_top_or_nat_cast (orderAt I x) with htop | ⟨n, hn⟩
  · rw [htop]
    exact le_top
  · rcases Nat.lt_or_ge n r with hnr | hrn
    · exfalso
      have hOrderZero : orderAt (iteratedDerivIdealSheaf k p n I) x = ((n - n : ℕ) : ℕ∞) :=
        order_at_iterated_deriv_eq_sub k p I x hn le_rfl
      simp only [Nat.sub_self, Nat.cast_zero] at hOrderZero
      have hsplit : r - n + n = r := by omega
      have hDerivComp : iteratedDerivIdealSheaf k p (r - n + n) I =
          iteratedDerivIdealSheaf k p (r - n) (iteratedDerivIdealSheaf k p n I) :=
        iteratedDerivIdealSheaf_add k p (r - n) n I
      rw [hsplit] at hDerivComp
      have hle : iteratedDerivIdealSheaf k p n I ≤ iteratedDerivIdealSheaf k p r I := by
        rw [hDerivComp]
        exact le_iteratedDerivIdealSheaf k p (r - n) (iteratedDerivIdealSheaf k p n I)
      have h1 : orderAt (iteratedDerivIdealSheaf k p r I) x ≤ 0 := by
        have h2 := order_at_antitone hle x
        rwa [hOrderZero] at h2
      have h3 : ((m - r : ℕ) : ℕ∞) ≤ 0 := le_trans hx h1
      have h4 : m - r ≤ 0 := by exact_mod_cast h3
      omega
    · have key : orderAt (iteratedDerivIdealSheaf k p r I) x = ((n - r : ℕ) : ℕ∞) :=
        order_at_iterated_deriv_eq_sub k p I x hn hrn
      rw [key] at hx
      have hmn : m - r ≤ n - r := by exact_mod_cast hx
      have hmn' : m ≤ n := by omega
      rw [hn]
      exact_mod_cast hmn'

theorem support_iterated_deriv_eq_order_locus (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) :
    ((iteratedDerivIdealSheaf k p (m - 1) I).support : Set X) = orderLocus I m := by
  have h1 : m - 1 < m := by omega
  have h2 : m - (m - 1) = 1 := by omega
  have h3 := order_locus_iterated_deriv_eq k p I (r := m - 1) (m := m) h1
  rw [h2] at h3
  rw [← h3]
  ext x
  exact (mem_order_locus_one_iff (iteratedDerivIdealSheaf k p (m - 1) I) x).symm

theorem is_closed_order_locus (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) : IsClosed (orderLocus I m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [order_locus_zero]
    exact isClosed_univ
  · have hm1 : 1 ≤ m := by omega
    rw [← support_iterated_deriv_eq_order_locus           k p I hm1]
    exact (iteratedDerivIdealSheaf          k p (m - 1) I).support.2

private theorem ideal_eq_top_of_empty_support {X : Scheme.{u}} (J : X.IdealSheafData)
    (hIndexJ : (J.support : Set X) = (∅ : Set X)) (U : X.affineOpens) :
    J.ideal U = ⊤ := by
  have hcover : (⨆ f : (J.ideal U : Set Γ(X, U.1)), X.basicOpen (f : Γ(X, U.1))) = U.1 := by
    refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, U.1))) ?_
    rw [SetLike.le_def]
    intro x hxU
    have hxs : x ∉ J.support := by
      intro hc
      have hmem : x ∈ (J.support : Set X) := hc
      rw [hIndexJ] at hmem
      simp at hmem
    have hnle : ¬ stalkIdeal J x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := fun hc =>
      hxs ((mem_support_iff_stalk_le_maximal J x).mpr hc)
    rw [stalk_ideal_eq_germ_map J x U hxU, Ideal.map_le_iff_le_comap,
      SetLike.not_le_iff_exists] at hnle
    obtain ⟨a, ha, haSpec⟩ := hnle
    have hbo : x ∈ X.basicOpen a := by
      refine (X.mem_basicOpen a x hxU).mpr ?_
      by_contra hc
      exact haSpec (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr hc)))
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hbo⟩
  have hSpanTop17 := (IsAffineOpen.iSup_basicOpen_eq_self_iff U.2).mp hcover
  rwa [Ideal.span_eq] at hSpanTop17

theorem iterated_deriv_top_of_empty_locus (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) (h : orderLocus I (m + 1) = (∅ : Set X)) :
    iteratedDerivIdealSheaf k p m I = ⊤ := by
  have hsupp : ((iteratedDerivIdealSheaf k p m I).support : Set X) = (∅ : Set X) := by
    have h2 := support_iterated_deriv_eq_order_locus k p I (m := m + 1) (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at h2
    exact h2.trans h
  refine le_antisymm le_top ?_
  intro U
  rw [ideal_eq_top_of_empty_support (iteratedDerivIdealSheaf k p m I) hsupp U]
  exact le_top

end SchemeGeometry
