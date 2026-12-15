/- Reading edition
Uses the order of the penultimate derivative ideal and independence of differentials to
construct an adapted affine chart coordinate vanishing at a point of exact positive order.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesFromDifferentialsPart2
import R.AdditionalResults.E.EtaleCoordinatesFromDifferentials
import R.AdditionalResults.M.MaximalIdealGeneratorsAndDualDerivations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

open scoped TensorProduct

namespace SchemeGeometry

private theorem presheaf_map_eq_of_parallel4 {X : Scheme.{u}} {A B : X.Opens} (f g : B ⟶ A) :
    X.presheaf.map f.op = X.presheaf.map g.op := by
  rw [Subsingleton.elim f g]

private theorem top_iso_hom_comp_inv {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.hom.hom).comp (U.topIso.inv.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]

private theorem top_iso_inv_comp_hom {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.inv.hom).comp (U.topIso.hom.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]

private theorem open_immersion_app_le_eq_top_iso_inv2 {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    Scheme.Hom.appLE U.ι U ⊤ h = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact presheaf_map_eq_of_parallel4 _ _

private theorem top_iso_hom_comp_app_le {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    (U.topIso.hom.hom).comp ((Scheme.Hom.appLE U.ι U ⊤ h).hom) = RingHom.id _ := by
  rw [open_immersion_app_le_eq_top_iso_inv2]
  exact top_iso_hom_comp_inv U

private theorem det_update_differential_eq_coeff {k : Type*} {S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι S (KaehlerDifferential k S))
    (y : ι → S) (hb : ∀ i, b i = KaehlerDifferential.D k S (y i))
    (i0 : ι) (z : S) (a : ι → S)
    (hz : KaehlerDifferential.D k S z = ∑ i, a i • b i) :
    b.det (fun i => KaehlerDifferential.D k S (Function.update y i0 z i)) = a i0 := by
  have hToMatrixEq : b.toMatrix (fun i => KaehlerDifferential.D k S (Function.update y i0 z i))
      = Matrix.updateCol (1 : Matrix ι ι S) i0 a := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply]
    by_cases hj : j = i0
    · subst hj
      rw [if_pos rfl, Function.update_self, hz]
      simp [Finsupp.single_apply]
    · rw [if_neg hj, Function.update_of_ne hj, ← hb, Matrix.one_apply]
      simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [Module.Basis.det_apply, hToMatrixEq, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

section Auxiliary49

private theorem residue_tensor_ne_zero_of_not_mem_sq {A : Type*} [CommRing A] [IsLocalRing A]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (hNotMemSq4 : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) ≠ 0 := by
  intro h
  apply hNotMemSq4
  have hMaxLeKer : IsLocalRing.maximalIdeal A ≤ LinearMap.ker
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) := by
    intro b hb
    rw [LinearMap.mem_ker]
    ext y
    have hy : ((b • y : ↥(IsLocalRing.maximalIdeal A)) : A) ∈
        IsLocalRing.maximalIdeal A ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hb y.2
    have h0 : (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) (b • y) = 0 :=
      (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) (b • y)).mpr hy
    rw [map_smul] at h0
    show b • (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) y = 0
    exact h0
  have h' : (1 : A ⧸ IsLocalRing.maximalIdeal A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) = 0 := h
  have key := congrArg (TensorProduct.lift
      (Submodule.liftQ (IsLocalRing.maximalIdeal A) _ hMaxLeKer)) h'
  rw [TensorProduct.lift.tmul, map_zero] at key
  have h1 : (Submodule.liftQ (IsLocalRing.maximalIdeal A)
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) hMaxLeKer)
      (1 : A ⧸ IsLocalRing.maximalIdeal A)
      = Ideal.toCotangent (IsLocalRing.maximalIdeal A) := by
    have e1 : (1 : A ⧸ IsLocalRing.maximalIdeal A) = Submodule.Quotient.mk (1 : A) := rfl
    rw [e1, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
  rw [h1] at key
  exact (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) ⟨a, ha⟩).mp key

theorem linear_independent_residue_diff_single
    (k : Type*) (A : Type*) [CommRing k] [CommRing A] [Algebra k A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra.FormallySmooth k A]
    [Module.Free A (KaehlerDifferential k A)] [Module.Finite A (KaehlerDifferential k A)]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (hNotMemSq4 : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
  have key : LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rcases smul_eq_zero.mp hg with hZero | hZero
    · rw [Subsingleton.elim i 0]
      exact hZero
    · exact absurd hZero (residue_tensor_ne_zero_of_not_mem_sq a ha hNotMemSq4)
  exact linearIndependent_deriv_of_maximal k A
    (fun _ : Fin 1 => (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) key

end Auxiliary49

section Geometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

theorem coordinate_ideal_le_iff_coord_mem {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) (J : X.IdealSheafData) :
    c.coordinateIdeal {j} ≤ restrictIdeal2 J U ↔ c.coord2 j ∈ J.ideal ⟨U, hU⟩ := by
  have : IsAffine (↑U : Scheme.{u}) := hU
  have htop : IsAffineOpen (⊤ : (↑U : Scheme.{u}).Opens) := isAffineOpen_top _
  obtain ⟨t, htEq⟩ : ∃ t : Γ((↑U : Scheme.{u}), ⊤), t = (c.map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := ⟨_, rfl⟩
  have hCoordEq : c.coord2 j = U.topIso.hom.hom t := by rw [htEq]; rfl
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, coordinate_subspace_ideal_eq, restrict_ideal_eq_comap,
    Scheme.IdealSheafData.comap_of_ideal_top]
  simp only [Ideal.map_span, Set.image_singleton, Finset.coe_singleton]
  rw [← htEq]
  constructor
  · intro h
    have h2 := h ⟨⊤, htop⟩
    rw [Scheme.IdealSheafData.comap_ideal_eq_map J U.ι ⟨U, hU⟩ ⟨⊤, htop⟩ (by simp),
      Scheme.IdealSheafData.of_ideal_top_ideal_top] at h2
    have ht := h2 (Ideal.mem_span_singleton_self t)
    have hMemMap := Ideal.mem_map_of_mem (U.topIso.hom.hom) ht
    rw [Ideal.map_map, top_iso_hom_comp_app_le U (by simp), Ideal.map_id] at hMemMap
    rw [hCoordEq]
    exact hMemMap
  · intro h V
    rw [Scheme.IdealSheafData.comap_ideal_eq_map J U.ι ⟨U, hU⟩ V (by simp),
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.span_le, Set.singleton_subset_iff]
    have hAppLEEq2 : Scheme.Hom.appLE U.ι U (V : (↑U : Scheme.{u}).Opens) (by simp)
        = U.topIso.inv ≫ (↑U : Scheme.{u}).presheaf.map
          (homOfLE (le_top : (V : (↑U : Scheme.{u}).Opens) ≤ ⊤)).op := by
      rw [← open_immersion_app_le_eq_top_iso_inv2 U (by simp), Scheme.Hom.appLE_map]
    rw [hAppLEEq2, CommRingCat.hom_comp, ← Ideal.map_map]
    refine Ideal.mem_map_of_mem _ ?_
    have e2 : U.topIso.inv.hom (c.coord2 j) = t := by
      rw [hCoordEq]
      exact DFunLike.congr_fun (top_iso_inv_comp_hom U) t
    rw [← e2]
    exact Ideal.mem_map_of_mem _ h

variable [LocallyOfFiniteType p]

def IsAdaptedCoordinate (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) : Prop :=
  c.coordinateIdeal {j} ≤ restrictIdeal2 (penultimateIdeal k p I m) U

theorem is_adapted_coordinate_iff (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) :
    IsAdaptedCoordinate k p I m c j ↔
      c.coordinateIdeal {j} ≤ restrictIdeal2 (penultimateIdeal k p I m) U :=
  Iff.rfl

theorem is_adapted_coordinate_one_iff (I : X.IdealSheafData) {U : X.Opens} {n : ℕ}
    (c : EtaleCoordinateChart p U n) (j : Fin n) :
    IsAdaptedCoordinate k p I 1 c j ↔ c.coordinateIdeal {j} ≤ restrictIdeal2 I U := by
  rw [is_adapted_coordinate_iff, penultimateIdeal_one k p I]

theorem is_adapted_coordinate_iff_coord_mem (I : X.IdealSheafData) (m : ℕ) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (j : Fin n) :
    IsAdaptedCoordinate k p I m c j ↔ c.coord2 j ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩ :=
  coordinate_ideal_le_iff_coord_mem k p hU c j (penultimateIdeal k p I m)

variable [CharZero k] [AlgebraicGeometry.Smooth p]

theorem mem_penultimate_support_of_order_locus (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : x ∈ orderLocus I m) :
    x ∈ (penultimateIdeal k p I m).support := by
  have h := support_iterated_deriv_eq_order_locus k p I hm
  have hx' : x ∈ ((iteratedDerivIdealSheaf k p (m - 1) I).support : Set X) := by
    rw [h]; exact hx
  exact hx'

theorem order_penultimate_eq_one (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) {x : X}
    (hx : orderAt I x = (m : ℕ∞)) :
    orderAt (penultimateIdeal k p I m) x = (1 : ℕ∞) := by
  have h := order_at_iterated_deriv_eq_sub k p I x hx (Nat.sub_le m 1)
  rw [penultimateIdeal_eq_iterate, h, show m - (m - 1) = 1 from by omega, Nat.cast_one]

theorem penultimate_stalk_le_maximal_ideal (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : orderAt I x = (m : ℕ∞)) :
    stalkIdeal (penultimateIdeal k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  have h1 : orderAt (penultimateIdeal k p I m) x = (1 : ℕ∞) :=
    order_penultimate_eq_one k p I hm hx
  have h2 := (le_order_at_iff_stalk_le_pow (penultimateIdeal k p I m) x 1).mp (by rw [Nat.cast_one, h1])
  rw [pow_one] at h2
  exact h2

theorem exists_penultimate_germ_not_mem_sq (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : orderAt I x = (m : ℕ∞)) {U : X.Opens} (hU : IsAffineOpen U)
    (hxU : x ∈ U) :
    ∃ s ∈ (penultimateIdeal k p I m).ideal ⟨U, hU⟩,
      (X.presheaf.germ U x hxU).hom s ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
        (X.presheaf.germ U x hxU).hom s ∉
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
  have h1 : orderAt (penultimateIdeal k p I m) x = (1 : ℕ∞) :=
    order_penultimate_eq_one k p I hm hx
  have hle : stalkIdeal (penultimateIdeal k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) :=
    penultimate_stalk_le_maximal_ideal k p I hm hx
  have hStalkIdealEq : stalkIdeal (penultimateIdeal k p I m) x =
      Ideal.map (X.presheaf.germ U x hxU).hom ((penultimateIdeal k p I m).ideal ⟨U, hU⟩) :=
    stalk_ideal_eq_germ_map _ x ⟨U, hU⟩ hxU
  by_contra hno
  push Not at hno
  have h2 : stalkIdeal (penultimateIdeal k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
    rw [hStalkIdealEq, Ideal.map_le_iff_le_comap]
    intro s hs
    simp only [Ideal.mem_comap]
    exact hno s hs (hle (germ_mem_stalk_ideal _ x ⟨U, hU⟩ hxU hs))
  have h3 := (le_order_at_iff_stalk_le_pow (penultimateIdeal k p I m) x 2).mpr h2
  rw [h1] at h3
  simp at h3

theorem exists_vanishing_adapted_coordinate (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) (x : X)
    (hx : orderAt I x = (m : ℕ∞)) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hxU : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n)
      (j : Fin n),
      IsAdaptedCoordinate k p I m c j ∧
        (X.presheaf.germ U x hxU).hom (c.coord2 j) ∈
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  classical
  obtain ⟨U, n, hxU, hU, ⟨c⟩⟩ := exists_affine_jacobian_chart p x
  obtain ⟨s, hs, hs1, hsSpec⟩ :=
    exists_penultimate_germ_not_mem_sq k p I hm hx hU hxU
  let sectionsAlgebra2 : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.is_scalar_tower
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.algebra_formally_etale hU
  let stalkAlgebra3 : Algebra k ↑(X.presheaf.stalk x) := stalkAlgebra4 k p x
  let stalkAlgebra : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) ↑(X.presheaf.stalk x) :=
    is_scalar_tower_sections_stalk k p U x hxU (algebraMap_sectionAlgebra k p U)
      (stalk_algebra_map_eq k p x) rfl
  have : IsNoetherianRing ↑(X.presheaf.stalk x) := noetherian_stalk_of_smooth k p x
  have : Algebra.FormallySmooth k ↑(X.presheaf.stalk x) := formally_smooth_stalk k p x
  have : Module.Finite ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    finite_kaehler_stalk k p x
  have : Module.Free ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    free_kaehler_stalk k p x
  let residueAlgebra : Algebra k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    ((IsLocalRing.residue ↑(X.presheaf.stalk x)).comp (stalkBaseRingHom k p x)).toAlgebra
  have : IsScalarTower k ↑(X.presheaf.stalk x)
      (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    formally_smooth_stalk_residue_field k p x rfl
  have hli := linear_independent_residue_diff_single k ↑(X.presheaf.stalk x)
    ((X.presheaf.germ U x hxU).hom s) hs1 hsSpec
  have hTensorEq : (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        ((X.presheaf.germ U x hxU).hom s) ≠ 0 := hli.ne_zero 0
  obtain ⟨a, ha⟩ : ∃ a : ULift.{u} (Fin n) → Γ(X, U), ∀ i,
      a i = (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U)).repr
        (KaehlerDifferential.D k Γ(X, U) s) i := ⟨_, fun i => rfl⟩
  have hDiffExpand : KaehlerDifferential.D k Γ(X, U) s
      = ∑ i, a i • (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    have h := (Module.Basis.sum_repr
      (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U))
      (KaehlerDifferential.D k Γ(X, U) s)).symm
    simpa only [← ha] using h
  have hex : ∃ i : ULift.{u} (Fin n), IsUnit ((X.presheaf.germ U x hxU).hom (a i)) := by
    by_contra hcon
    push Not at hcon
    apply hTensorEq
    show (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s) = 0
    have h0 : KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s)
        = ∑ i, (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (a i • (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
      rw [← KaehlerDifferential.map_D k k Γ(X, U) ↑(X.presheaf.stalk x) s, hDiffExpand, map_sum]
    rw [h0, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
        (a i • (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U) i))
        = ((X.presheaf.germ U x hxU).hom (a i)) •
          (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U) i) := by
      rw [map_smul]
      exact (algebraMap_smul (↑(X.presheaf.stalk x)) (a i) _).symm
    rw [h1, ← TensorProduct.smul_tmul]
    have h2 : ((X.presheaf.germ U x hxU).hom (a i)) •
        (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) = 0 := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hcon i))
    rw [h2, TensorProduct.zero_tmul]
  obtain ⟨i0, hunit⟩ := hex
  have hV : IsAffineOpen (X.basicOpen (a i0)) := hU.basicOpen (a i0)
  have hxV : x ∈ X.basicOpen (a i0) :=
    (X.toLocallyRingedSpace.toRingedSpace.mem_basicOpen (a i0) x hxU).mpr hunit
  let basicOpenAlgebra3 : Algebra k Γ(X, X.basicOpen (a i0)) :=
    sectionsAlgebra4 k p (X.basicOpen (a i0))
  let restrictionAlgebra : Algebra Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    is_scalar_tower_basic_open k p U (a i0) (algebraMap_sectionAlgebra k p U)
      (algebraMap_sectionAlgebra k p (X.basicOpen (a i0))) rfl
  have : IsLocalization.Away (a i0) Γ(X, X.basicOpen (a i0)) :=
    hU.isLocalization_basicOpen (a i0)
  have : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (a i0))
  have : Algebra.FormallySmooth k Γ(X, X.basicOpen (a i0)) :=
    formally_smooth_affine_sections k p (X.basicOpen (a i0)) hV
      (algebraMap_sectionAlgebra k p (X.basicOpen (a i0)))
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (ULift.{u} (Fin n)) Γ(X, X.basicOpen (a i0))
      (KaehlerDifferential k Γ(X, X.basicOpen (a i0))),
      e = EtaleCoordinates2.mapDifferentialBasis k (ULift.{u} (Fin n)) Γ(X, U)
        Γ(X, X.basicOpen (a i0))
        (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U)) := ⟨_, rfl⟩
  have heMapEq : ∀ i, e i = (KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen (a i0)))
      (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    intro i
    rw [he]
    exact EtaleCoordinates2.mapDifferentialBasis_apply k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U)) i
  have heEq : ∀ i, e i = KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
    intro i
    rw [he]
    exact EtaleCoordinates2.mapDifferentialBasis_apply_of_exact k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, U))
      (fun i => CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) Γ(X, U) i)
      (fun i => CoordinateDerivations2.differential_basis_apply k (ULift.{u} (Fin n)) Γ(X, U) i) i
  have hz : KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
      = ∑ i, (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) • e i := by
    rw [← KaehlerDifferential.map_D k k Γ(X, U) Γ(X, X.basicOpen (a i0)) s, hDiffExpand, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, heMapEq i, algebraMap_smul]
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, X.basicOpen (a i0)),
      w = Function.update (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) Γ(X, U) i)) i0
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s) := ⟨_, rfl⟩
  have hDetEq : (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i))
      = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i0) := by
    rw [hw]
    exact det_update_differential_eq_coeff e _ heEq i0 _
      (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) hz
  have hDetUnit : IsUnit (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i)) := by
    rw [hDetEq]
    exact IsLocalization.map_units Γ(X, X.basicOpen (a i0))
      (⟨a i0, Submonoid.mem_powers _⟩ : Submonoid.powers (a i0))
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen (a i0)),
      f = (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom := ⟨_, rfl⟩
  have hC : ∀ b : k, f (MvPolynomial.C b) = baseRingHom2 k p (X.basicOpen (a i0)) b := by
    intro b
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.C b) = _
    rw [MvPolynomial.aeval_C, algebraMap_sectionAlgebra]
  have hfX : ∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i := by
    intro i
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
  have hfEtale : f.Etale := by
    subst hf
    let inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)) :=
      (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom.toAlgebra
    have : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) _ _ inst :=
      CoordinateDerivations2.formallyEtale_coords_of_det_isUnit e w hDetUnit
    have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      IsScalarTower.of_algebraMap_eq fun r => (hC r).symm
    have : Algebra.FiniteType k Γ(X, X.basicOpen (a i0)) :=
      finiteType_sections_of_affine k p ⟨X.basicOpen (a i0), hV⟩
        (algebraMap_sectionAlgebra k p (X.basicOpen (a i0)))
    have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k
        (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0))
    have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact (⟨inferInstance, inferInstance⟩ :
      Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)))
  obtain ⟨c', hc'⟩ := exists_chart_of_etale_polynomial_map p hV w f hC hfX hfEtale
  have hwi : w (ULift.up i0.down) = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s := by
    rw [ULift.up_down, hw, Function.update_self]
  refine ⟨X.basicOpen (a i0), hV, hxV, n, c', i0.down, ?_, ?_⟩
  · rw [is_adapted_coordinate_iff_coord_mem k p I m hV c' i0.down, hc' i0.down, hwi]
    have h2 : Ideal.map ((X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom)
        ((penultimateIdeal k p I m).ideal ⟨U, hU⟩)
        = (penultimateIdeal k p I m).ideal ⟨X.basicOpen (a i0), hV⟩ :=
      Scheme.IdealSheafData.map_ideal_basicOpen _ ⟨U, hU⟩ (a i0)
    rw [← h2]
    exact Ideal.mem_map_of_mem _ hs
  · rw [hc' i0.down, hwi]
    have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (X.presheaf.germ_res (homOfLE (X.basicOpen_le (a i0))) x hxV)) s
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    have h4 : (X.presheaf.germ (X.basicOpen (a i0)) x hxV).hom
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
        = (X.presheaf.germ U x hxU).hom s := h3
    rw [h4]
    exact hs1

end Geometry

end SchemeGeometry
