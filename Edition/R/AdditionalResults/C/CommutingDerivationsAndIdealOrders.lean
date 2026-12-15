/- Reading edition
Constructs commuting derivations dual to local generators and establishes product, power,
and scaled order locus formulas on smooth schemes over fields of characteristic zero.
-/

import Mathlib
import R.AdditionalResults.L.LocalCoordinatesFromKaehlerDifferentials
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesFromDifferentialsPart2
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.E.EtaleCoordinateDerivationsAndExtension
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.L.LocalOrderViaCoordinateDerivations
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

namespace CoordinateDerivations2

theorem etale_coordinate_derivations_commute (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (T : Type*) [CommRing T] [Algebra k T] [Algebra (MvPolynomial ι k) T]
    [IsScalarTower k (MvPolynomial ι k) T] [Algebra.FormallyEtale (MvPolynomial ι k) T]
    (i j : ι) (a : T) :
    partialDerivation2 k ι T i (partialDerivation2 k ι T j a)
      = partialDerivation2 k ι T j (partialDerivation2 k ι T i a) := by
  have hBracketZero : ⁅partialDerivation2 k ι T i, partialDerivation2 k ι T j⁆ = (0 : Derivation k T T) := by
    refine derivation_ext_on_coords k ι T T _ _ ?_
    intro l
    rw [Derivation.commutator_apply]
    simp only [partial_derivation_coord]
    split_ifs <;> simp
  have h2 : ⁅partialDerivation2 k ι T i, partialDerivation2 k ι T j⁆ a = 0 := by
    rw [hBracketZero]; simp
  rw [Derivation.commutator_apply] at h2
  linear_combination h2

end CoordinateDerivations2

private theorem exists_commuting_dual_derivations (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (A : Type*) [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    (e : Module.Basis ι A (KaehlerDifferential k A)) (w : ι → A)
    (hDetEq22 : IsUnit (e.det fun i : ι => KaehlerDifferential.D k A (w i))) :
    ∃ D : ι → Derivation k A A,
      (∀ i j : ι, D i (w j) = if i = j then 1 else 0) ∧
      (∀ i j : ι, ∀ a : A, D i (D j a) = D j (D i a)) := by
  let _ : Algebra (MvPolynomial ι k) A :=
    (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] A).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [RingHom.algebraMap_toAlgebra]
      simp [MvPolynomial.algebraMap_eq]
  have : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    CoordinateDerivations2.formallyEtale_coords_of_det_isUnit e w hDetEq22
  have hCoordEq : ∀ i : ι, CoordinateDerivations2.coord2 k ι A i = w i := by
    intro i
    rw [CoordinateDerivations2.coord_def, RingHom.algebraMap_toAlgebra]
    simp
  refine ⟨fun i => CoordinateDerivations2.partialDerivation2 k ι A i, ?_, ?_⟩
  · intro i j
    rw [← hCoordEq j]
    exact CoordinateDerivations2.partial_derivation_coord k ι A i j
  · intro i j a
    exact CoordinateDerivations2.etale_coordinate_derivations_commute k ι A i j a

theorem exists_generators_commuting_duals (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)] :
    ∃ (h : ℕ) (x : Fin h → A) (D : Fin h → Derivation k A A),
      Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A ∧
      (∀ i j : Fin h, D i (x j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin h, ∀ a : A, D i (D j a) = D j (D i a)) := by
  obtain ⟨g, w, J, hgq, -, hSpanTop17, -, hCoordSpec, -⟩ :=
    CoordinateDerivations2.exists_local_coords_det_unit k ι S q A
  let _ : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have halg : (algebraMap (MvPolynomial ι k) A)
      = (algebraMap S A).comp (algebraMap (MvPolynomial ι k) S) := rfl
  have : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun z => by rw [halg]; rfl
  have : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S,
        ← IsScalarTower.algebraMap_apply k S A]
  have : Algebra.FormallyEtale S A := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have : Algebra.FormallySmooth k A := Algebra.FormallySmooth.comp k (MvPolynomial ι k) A
  obtain ⟨e, he⟩ : ∃ e : Module.Basis ι A (KaehlerDifferential k A),
      IsUnit (e.det fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) := by
    refine ⟨CoordinateDerivations2.differentialBasis k ι A, ?_⟩
    rw [← CoordinateDerivations2.algebraMap_differential_det k ι S A w, ← hCoordSpec]
    exact IsLocalization.map_units (M := q.primeCompl) A ⟨g, hgq⟩
  obtain ⟨D, hD, hCommute36⟩ :=
    exists_commuting_dual_derivations k ι A e (fun i => algebraMap S A (w i)) he
  obtain ⟨h, idxMap, hix, hrange⟩ :
      ∃ (h : ℕ) (idxMap : Fin h → ι), Function.Injective idxMap ∧ Set.range idxMap = (↑J : Set ι) := by
    refine ⟨J.card, fun i => ((J.equivFin.symm i : {a : ι // a ∈ J}) : ι), ?_, ?_⟩
    · intro a b hab
      exact J.equivFin.symm.injective (Subtype.ext hab)
    · ext l
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact (J.equivFin.symm i).2
      · intro hl
        exact ⟨J.equivFin ⟨l, hl⟩, by simp⟩
  have hImageEqRange : (algebraMap S A) '' (w '' (↑J : Set ι))
      = Set.range fun i => algebraMap S A (w (idxMap i)) := by
    rw [← hrange]
    ext a
    constructor
    · rintro ⟨b, ⟨l, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨w (idxMap i), ⟨idxMap i, ⟨i, rfl⟩, rfl⟩, rfl⟩
  refine ⟨h, fun i => algebraMap S A (w (idxMap i)), fun i => D (idxMap i), ?_, ?_, ?_⟩
  · rw [← hSpanTop17, Ideal.map_span, hImageEqRange]
  · intro i j
    rw [hD]
    simp only [show (idxMap i = idxMap j) ↔ (i = j) from ⟨fun hc => hix hc, fun hc => by rw [hc]⟩]
  · intro i j a
    exact hCommute36 (idxMap i) (idxMap j) a

theorem smooth_stalk_local_parameters (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := stalkAlgebra4 k p x
    ∃ (h : ℕ) (y : Fin h → X.presheaf.stalk x)
      (D : Fin h → Derivation k (X.presheaf.stalk x) (X.presheaf.stalk x)),
      Ideal.span (Set.range y) = IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (∀ i j : Fin h, D i (y j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin h, ∀ a : X.presheaf.stalk x, D i (D j a) = D j (D i a)) := by
  let _ := stalkAlgebra4 k p x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_jacobian_chart p x
  let _ := sectionsAlgebra4 k p U
  let _ := c.algebra
  let _ : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  have := c.algebra_formally_etale hU
  have := c.is_scalar_tower
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    is_scalar_tower_sections_stalk k p U x hxU (algebraMap_sectionAlgebra k p U)
      (stalk_algebra_map_eq k p x) rfl
  have : IsLocalization ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal).primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have := noetherian_stalk_of_smooth k p x
  let _ : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (stalkBaseRingHom k p x)).toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsLocalRing.ResidueField.algebraMap_eq]
      rfl
  have := formally_smooth_stalk_residue_field k p x rfl
  exact exists_generators_commuting_duals k (ULift.{u} (Fin m)) Γ(X, U)
    ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal) (X.presheaf.stalk x)

theorem order_at_mul (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I J : X.IdealSheafData) (x : X) :
    orderAt (I * J) x = orderAt I x + orderAt J x := by
  let _ := stalkAlgebra4 k p x
  have := noetherian_stalk_of_smooth k p x
  obtain ⟨h, y, D, hSpanTop17, hD, hCommute36⟩ := smooth_stalk_local_parameters k p x
  simp only [order_at_eq_stalk_order, stalk_ideal_mul]
  exact ideal_order_mul y D hSpanTop17 hD hCommute36 (fun n hn => is_unit_pos_nat_cast_stalk k p x hn)
    (stalkIdeal I x) (stalkIdeal J x)

theorem order_at_pow (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (c : ℕ) (x : X) :
    orderAt (I ^ c) x = (c : ℕ∞) * orderAt I x := by
  let _ := stalkAlgebra4 k p x
  have := noetherian_stalk_of_smooth k p x
  obtain ⟨h, y, D, hSpanTop17, hD, hCommute36⟩ := smooth_stalk_local_parameters k p x
  simp only [order_at_eq_stalk_order, stalk_ideal_pow]
  exact ideal_order_pow y D hSpanTop17 hD hCommute36 (fun n hn => is_unit_pos_nat_cast_stalk k p x hn)
    (stalkIdeal I x) c

theorem enat_nat_mul_le_mul_iff {c : ℕ} (hc : 1 ≤ c) (m : ℕ) (a : ℕ∞) :
    (c : ℕ∞) * (m : ℕ∞) ≤ (c : ℕ∞) * a ↔ (m : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
    have hc0 : (c : ℕ∞) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    have htop : (c : ℕ∞) * ⊤ = ⊤ := by simp [hc0]
    simp [htop]
  | coe n =>
    constructor
    · intro hle
      have h' : c * m ≤ c * n := by exact_mod_cast hle
      have h'' : m ≤ n := Nat.le_of_mul_le_mul_left h' (by omega)
      exact_mod_cast h''
    · intro hle
      have h' : m ≤ n := by exact_mod_cast hle
      have h'' : c * m ≤ c * n := Nat.mul_le_mul (le_refl c) h'
      exact_mod_cast h''

theorem order_locus_pow_mul (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    orderLocus (I ^ c) (c * m) = orderLocus I m := by
  ext x
  rw [mem_order_locus_iff, mem_order_locus_iff, order_at_pow k p I c x, Nat.cast_mul]
  exact enat_nat_mul_le_mul_iff hc m (orderAt I x)

end SchemeGeometry
