/- Reading edition
Uses affine local equality to prove that derivative ideals commute with field extension
and deduces preservation of order loci and pointwise orders in characteristic zero.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.F.FieldBaseChangeOfNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.D.DerivativeIdealsUnderCoordinateMaps
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem span_eq_top_of_basic_open_cover {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (s : Set Γ(X, U)) (hcov : ∀ x ∈ U, ∃ g ∈ s, x ∈ X.basicOpen g) :
    Ideal.span s = ⊤ := by
  by_contra hNonzero
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hNonzero
  have hmp : m.IsPrime := hm.isPrime
  have hx : hU.fromSpec.base (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈ U := by
    have hr : hU.fromSpec.base (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U))
        ∈ Set.range hU.fromSpec.base := ⟨_, rfl⟩
    rw [hU.range_fromSpec] at hr
    exact hr
  obtain ⟨g, hgs, hg⟩ := hcov _ hx
  have hmem : (⟨m, hmp⟩ : PrimeSpectrum Γ(X, U)) ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen g := hg
  rw [hU.fromSpec_preimage_basicOpen] at hmem
  have hnot : g ∉ m := hmem
  exact hnot (hle (Ideal.subset_span hgs))

private theorem ideal_eq_on_smaller_affine {X : Scheme.{u}} (I J : X.IdealSheafData)
    (V W : X.affineOpens) (h : (W : X.Opens) ≤ (V : X.Opens)) (hIJ : I.ideal V = J.ideal V) :
    I.ideal W = J.ideal W := by
  have e : (W : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (V : X.Opens) := by simpa using h
  have h1 := Scheme.IdealSheafData.comap_ideal_eq_map I (𝟙 X) V W e
  have h2 := Scheme.IdealSheafData.comap_ideal_eq_map J (𝟙 X) V W e
  rw [Scheme.IdealSheafData.comap_id] at h1 h2
  rw [h1, h2, hIJ]

private theorem exists_pow_mul_mem_of_basic_open2 {X : Scheme.{u}} (U : X.affineOpens)
    (g : Γ(X, U.1)) (sectionIdeal : Ideal Γ(X, U.1)) (s : Γ(X, U.1))
    (hs : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom sectionIdeal) :
    ∃ n : ℕ, g ^ n * s ∈ sectionIdeal := by
  let algBasicOpen : Algebra Γ(X, U.1) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
  have hloc : IsLocalization.Away g Γ(X, X.basicOpen g) := U.2.isLocalization_basicOpen g
  have hmem : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) s ∈
      Ideal.map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen g)) sectionIdeal := hs
  obtain ⟨⟨⟨y, hy⟩, mm⟩, hyMap⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers g)
      (S := Γ(X, X.basicOpen g))).mp hmem
  have hMapEq : algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) (s * (mm : Γ(X, U.1)))
      = algebraMap Γ(X, U.1) Γ(X, X.basicOpen g) y := by
    rw [map_mul]
    exact hyMap
  obtain ⟨cc, hcc⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers g) Γ(X, X.basicOpen g)).mp hMapEq
  obtain ⟨n₁, hn₁⟩ := (Submonoid.mem_powers_iff (cc : Γ(X, U.1)) g).mp cc.2
  obtain ⟨n₂, hn₂⟩ := (Submonoid.mem_powers_iff (mm : Γ(X, U.1)) g).mp mm.2
  refine ⟨n₁ + n₂, ?_⟩
  have hrw : g ^ (n₁ + n₂) * s = (cc : Γ(X, U.1)) * (s * (mm : Γ(X, U.1))) := by
    rw [pow_add, hn₁, hn₂]; ring
  rw [hrw, hcc]
  exact Ideal.mul_mem_left _ _ hy

private theorem ideal_le_of_affine_local_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V)
    (U : X.affineOpens) : I.ideal U ≤ J.ideal U := by
  intro s hs
  have hSpanTop : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} = ⊤ := by
    refine span_eq_top_of_basic_open_cover U.2 _ ?_
    intro x hx
    obtain ⟨V, hxV, hIJ⟩ := h x
    obtain ⟨g, hgV, hxg⟩ := U.2.exists_basicOpen_le (⟨x, hxV⟩ : ↥(V : X.Opens)) hx
    have hBasicOpenIdealEq : I.ideal (X.affineBasicOpen g) = J.ideal (X.affineBasicOpen g) :=
      ideal_eq_on_smaller_affine I J V (X.affineBasicOpen g) hgV hIJ
    have hres : (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom s ∈
        Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (J.ideal U) := by
      rw [J.map_ideal_basicOpen U g, ← hBasicOpenIdealEq, ← I.map_ideal_basicOpen U g]
      exact Ideal.mem_map_of_mem _ hs
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_basic_open2 U g (J.ideal U) s hres
    exact ⟨g, ⟨n, hn⟩, hxg⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal Γ(X, U.1), ∀ a : Γ(X, U.1), a ∈ K ↔ a * s ∈ J.ideal U := by
    refine ⟨Submodule.comap (LinearMap.toSpanSingleton Γ(X, U.1) Γ(X, U.1) s) (J.ideal U),
      fun a => ?_⟩
    simp [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hsub : Ideal.span {g : Γ(X, U.1) | ∃ n : ℕ, g ^ n * s ∈ J.ideal U} ≤ K.radical := by
    refine Ideal.span_le.mpr ?_
    rintro g ⟨n, hn⟩
    exact Ideal.mem_radical_iff.mpr ⟨n, (hK _).mpr hn⟩
  have htop : K.radical = ⊤ := by
    rw [eq_top_iff, ← hSpanTop]
    exact hsub
  have h1 : (1 : Γ(X, U.1)) ∈ K.radical := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h1
  have hOneMemK : (1 : Γ(X, U.1)) ∈ K := by simpa using hn
  simpa using (hK 1).mp hOneMemK

private theorem ideal_sheaf_eq_of_affine_local_eq {X : Scheme.{u}} (I J : X.IdealSheafData)
    (h : ∀ x : ↥X, ∃ V : X.affineOpens, x ∈ (V : X.Opens) ∧ I.ideal V = J.ideal V) : I = J := by
  have h1 : ∀ U : X.affineOpens, I.ideal U ≤ J.ideal U := fun U =>
    ideal_le_of_affine_local_eq I J h U
  have h2 : ∀ U : X.affineOpens, J.ideal U ≤ I.ideal U := by
    refine fun U => ideal_le_of_affine_local_eq J I (fun x => ?_) U
    obtain ⟨V, hV, hIJ⟩ := h x
    exact ⟨V, hV, hIJ.symm⟩
  exact le_antisymm h1 h2

private theorem base_ring_hom_comp_spec_map (k L : Type u) [Field k] [Field L]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of L))
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (W : Y.Opens) :
    baseRingHom2 k (q ≫ Spec.map φ) W = (baseRingHom2 L q W).comp φ.hom := by
  have h1 : (q ≫ Spec.map φ).appLE ⊤ W (le_preimage_top k (q ≫ Spec.map φ) W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (le_preimage_top L q W)).op := rfl
  have h2 : (Spec.map φ).appTop ≫ q.appLE ⊤ W (le_preimage_top L q W)
      = ((Spec.map φ).appTop ≫ q.appTop) ≫
          Y.presheaf.map (homOfLE (le_preimage_top L q W)).op :=
    (Category.assoc _ _ _).symm
  have happ : (q ≫ Spec.map φ).appLE ⊤ W (le_preimage_top k (q ≫ Spec.map φ) W)
      = (Spec.map φ).appTop ≫ q.appLE ⊤ W (le_preimage_top L q W) := h1.trans h2.symm
  have key : (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (q ≫ Spec.map φ).appLE ⊤ W (le_preimage_top k (q ≫ Spec.map φ) W)
      = φ ≫ ((Scheme.ΓSpecIso (CommRingCat.of L)).inv ≫
          q.appLE ⊤ W (le_preimage_top L q W)) := by
    rw [happ, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality φ, Category.assoc]
  ext a
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom key) a

private theorem deriv_ideal_base_change_local_eq {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    {q : Y ⟶ Spec (CommRingCat.of L)} [AlgebraicGeometry.Smooth q] {f : Y ⟶ X}
    {φ : CommRingCat.of k ⟶ CommRingCat.of L} (hsq : IsPullback q f (Spec.map φ) p)
    (I : X.IdealSheafData) (y : ↥Y) :
    ∃ V : Y.affineOpens, y ∈ (V : Y.Opens) ∧
      (derivIdealSheaf L q (I.comap f)).ideal V
        = ((derivIdealSheaf k p I).comap f).ideal V := by
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_jacobian_chart p (f.base y)
  obtain ⟨V, hVU, c', hVAffine, hyV, hCoord⟩ :=
    exists_affine_chart_of_pullback hsq c y hxU
  refine ⟨⟨V, hVAffine⟩, hyV, ?_⟩
  have decEqFin : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  let fieldAlgebra : Algebra k L := φ.hom.toAlgebra
  let algK : Algebra k Γ(X, U) := sectionsAlgebra4 k p U
  let polyAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let algY : Algebra L Γ(Y, V) := sectionsAlgebra4 L q V
  let algPolyL : Algebra (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.algebra
  let baseAlgebraY : Algebra k Γ(Y, V) := ((baseRingHom2 L q V).comp φ.hom).toAlgebra
  have hTowerK : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.is_scalar_tower
  have hTowerL : IsScalarTower L (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) := c'.is_scalar_tower
  have hFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.algebra_formally_etale hU
  have hFormallyEtaleY : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) L) Γ(Y, V) :=
    c'.algebra_formally_etale hVAffine
  have hScalarTower2 : IsScalarTower k L Γ(Y, V) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAppAlgebraMap : ∀ a : k, (f.appLE U V hVU).hom (algebraMap k Γ(X, U) a)
      = algebraMap k Γ(Y, V) a := by
    intro a
    show (f.appLE U V hVU).hom (baseRingHom2 k p U a)
      = baseRingHom2 L q V (φ.hom a)
    rw [app_le_base_ring_hom_apply k p f U V hVU a, ← hsq.w,
      base_ring_hom_comp_spec_map k L q φ V]
    rfl
  let ψ : Γ(X, U) →ₐ[k] Γ(Y, V) := AlgHom.mk (f.appLE U V hVU).hom hAppAlgebraMap
  have hψ : ∀ i : ULift.{u} (Fin m),
      ψ (CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) Γ(X, U) i)
        = CoordinateDerivations2.coord2 L (ULift.{u} (Fin m)) Γ(Y, V) i := by
    rintro ⟨j⟩
    have h1 : CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) = c.coord2 j :=
      c.algebra_coord_eq_chart_coord j
    have h2 : CoordinateDerivations2.coord2 L (ULift.{u} (Fin m)) Γ(Y, V) (ULift.up j) = c'.coord2 j :=
      c'.algebra_coord_eq_chart_coord j
    rw [h1, h2]
    show (f.appLE U V hVU).hom (c.coord2 j) = c'.coord2 j
    exact (hCoord j).symm
  have key := CoordinateChange.map_deriv_ideal k L (ULift.{u} (Fin m)) Γ(X, U) Γ(Y, V) ψ hψ
      (I.ideal ⟨U, hU⟩)
  have hComapIdeal : (I.comap f).ideal ⟨V, hVAffine⟩
      = Ideal.map (f.appLE U V hVU).hom (I.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_map I f ⟨U, hU⟩ ⟨V, hVAffine⟩ hVU
  have hDerivedComapIdeal : ((derivIdealSheaf k p I).comap f).ideal ⟨V, hVAffine⟩
      = Ideal.map (f.appLE U V hVU).hom ((derivIdealSheaf k p I).ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_map (derivIdealSheaf k p I) f ⟨U, hU⟩
      ⟨V, hVAffine⟩ hVU
  rw [derivIdealSheaf_ideal, hComapIdeal, hDerivedComapIdeal, derivIdealSheaf_ideal]
  exact key.symm

theorem deriv_ideal_field_base_change {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (I : X.IdealSheafData) :
    derivIdealSheaf L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) =
      (derivIdealSheaf k p I).comap (pullback.fst p (Spec.map φ)) :=
  ideal_sheaf_eq_of_affine_local_eq _ _ fun y =>
    deriv_ideal_base_change_local_eq (field_base_change_is_pullback p φ) I y

theorem iterated_deriv_field_base_change {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (r : ℕ) (I : X.IdealSheafData) :
    iteratedDerivIdealSheaf L (pullback.snd p (Spec.map φ)) r
        (I.comap (pullback.fst p (Spec.map φ))) =
      (iteratedDerivIdealSheaf k p r I).comap (pullback.fst p (Spec.map φ)) := by
  induction r with
  | zero => rfl
  | succ n ih =>
      rw [iteratedDerivIdealSheaf_succ, iteratedDerivIdealSheaf_succ, ih,
        deriv_ideal_field_base_change p φ (iteratedDerivIdealSheaf k p n I)]

theorem penultimate_ideal_field_base_change {k L : Type u} [Field k] [Field L]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of L) (m : ℕ) (I : X.IdealSheafData) :
    penultimateIdeal L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) m =
      (penultimateIdeal k p I m).comap (pullback.fst p (Spec.map φ)) := by
  rw [penultimateIdeal_eq_iterate, penultimateIdeal_eq_iterate, iterated_deriv_field_base_change]

theorem order_locus_field_base_change {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (m : ℕ) :
    orderLocus (I.comap (pullback.fst p (Spec.map φ))) m =
      (pullback.fst p (Spec.map φ)).base ⁻¹' orderLocus I m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [order_locus_zero, order_locus_zero, Set.preimage_univ]
  · rw [← support_iterated_deriv_eq_order_locus L (pullback.snd p (Spec.map φ))
        (I.comap (pullback.fst p (Spec.map φ))) hm,
      ← support_iterated_deriv_eq_order_locus k p I hm,
      iterated_deriv_field_base_change p φ (m - 1) I]
    ext y
    simp

theorem order_at_field_base_change {k L : Type u} [Field k] [Field L] [CharZero k]
    [CharZero L] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (φ : CommRingCat.of k ⟶ CommRingCat.of L)
    (I : X.IdealSheafData) (y : ↥(pullback p (Spec.map φ))) :
    orderAt (I.comap (pullback.fst p (Spec.map φ))) y =
      orderAt I ((pullback.fst p (Spec.map φ)).base y) := by
  refine ENat.eq_of_forall_natCast_le_iff ?_
  intro n
  have h := order_locus_field_base_change p φ I n
  have hy := Set.ext_iff.mp h y
  simpa [mem_order_locus_iff, Set.mem_preimage] using hy

end SchemeGeometry
