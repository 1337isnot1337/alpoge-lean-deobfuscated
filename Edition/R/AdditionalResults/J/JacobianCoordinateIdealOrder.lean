/- Reading edition
Shows that a vanishing chart coordinate has germ outside the squared maximal ideal and
deduces that nonempty coordinate ideals have order one on their support.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinateHyperplaneReducedness
import R.AdditionalResults.J.JacobianCoordinatesToRegularParameters
import R.AdditionalResults.E.EtalePolynomialLocalRegularity
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.R.RegularLocalRingsAndParameterProducts

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

private theorem enat_le_one_of_not_two_le {a : ℕ∞} (h : ¬ ((2 : ℕ) : ℕ∞) ≤ a) : a ≤ 1 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact absurd le_top h
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have hm : ¬ (2 ≤ m) := fun hh => h (by exact_mod_cast hh)
    have hm1 : m ≤ 1 := by omega
    exact_mod_cast hm1

theorem coord_germ_not_mem_maximal_ideal_sq {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (j : Fin n) (y : X) (hy : y ∈ V)
    (hmem : c.coord2 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (X.presheaf.germ V y hy).hom (c.coord2 j) ∉
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
  classical
  let algInst : Algebra (affineCoordinateRing k n) Γ(X, V) := c.algebra
  have hEtale : Algebra.Etale (affineCoordinateRing k n) Γ(X, V) :=
    EtaleCoordinateChart.algebra_etale c hV
  let stalkAlg : Algebra Γ(X, V) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have hloc : IsLocalization (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (X.presheaf.stalk y) := hV.isLocalization_stalk ⟨y, hy⟩
  have hreg : IsRegularLocalRing (X.presheaf.stalk y) :=
    regular_local_etale_localization k n Γ(X, V)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y)
  have hCoordEq : ∀ i : Fin n, coordinateImage k n Γ(X, V) i = c.coord2 i := fun i =>
    EtaleCoordinateChart.polynomial_map_X c i
  have hCoordMem : ∀ i ∈ ({j} : Finset (Fin n)),
      coordinateImage k n Γ(X, V) i ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, hCoordEq j]
    exact hmem
  have hCoordMapMem : ∀ i ∈ ({j} : Finset (Fin n)),
      algebraMap Γ(X, V) (X.presheaf.stalk y) (coordinateImage k n Γ(X, V) i)
        ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, hCoordEq j]
    exact (germ_mem_maximal_ideal_iff_mem_prime_ideal hV y hy (c.coord2 j)).mpr hmem
  have hli := coordinates_cotangent_lin_indep k n Γ(X, V)
    (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y) ({j} : Finset (Fin n)) hCoordMem hCoordMapMem
  have hnot := IsRegularLocalRing.not_mem_square_of_cotangent_indep
    (fun i : {x : Fin n // x ∈ ({j} : Finset (Fin n))} =>
      algebraMap Γ(X, V) (X.presheaf.stalk y) (coordinateImage k n Γ(X, V) (i : Fin n)))
    (fun i => hCoordMapMem (i : Fin n) i.2) hli ⟨j, Finset.mem_singleton_self j⟩
  intro hcon
  have h2 : algebraMap Γ(X, V) (X.presheaf.stalk y) (coordinateImage k n Γ(X, V) j)
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
    rw [hCoordEq j]
    exact hcon
  exact hnot h2

private theorem order_le_one_of_mem_coord_set {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : EtaleCoordinateChart p V n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) (D : X.IdealSheafData)
    (hD : restrictIdeal2 D V = c.coordinateIdeal S) (y : X) (hy : y ∈ V) :
    orderAt D y ≤ 1 := by
  classical
  by_cases hYSupp : y ∈ D.support
  · have hGermMem : (X.presheaf.germ V y hy).hom (c.coord2 j) ∈ stalkIdeal D y := by
      refine germ_mem_stalk_ideal D y ⟨V, hV⟩ hy ?_
      rw [EtaleCoordinateChart.ideal_eq_span_coords c hV D S hD]
      exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have hmax : stalkIdeal D y ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
      (mem_support_iff_stalk_le_maximal D y).mp hYSupp
    have hmem : c.coord2 j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
      (germ_mem_maximal_ideal_iff_mem_prime_ideal hV y hy (c.coord2 j)).mp (hmax hGermMem)
    refine enat_le_one_of_not_two_le ?_
    intro h2
    rw [le_order_at_iff_stalk_le_pow] at h2
    exact coord_germ_not_mem_maximal_ideal_sq p hV c j y hy hmem (h2 hGermMem)
  · rw [(order_at_eq_zero_iff D y).mpr hYSupp]
    exact zero_le_one

theorem singleton_coord_order_le_one {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrictIdeal2 D V = c.coordinateIdeal {j}) (y : X) (hy : y ∈ V) :
    orderAt D y ≤ 1 :=
  order_le_one_of_mem_coord_set p hV c {j} j (Finset.mem_singleton_self j) D hD y hy

theorem singleton_coord_order_eq_one {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : EtaleCoordinateChart p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : restrictIdeal2 D V = c.coordinateIdeal {j}) (y : X) (hy : y ∈ V) (hYSupp : y ∈ D.support) :
    orderAt D y = 1 :=
  le_antisymm (order_le_one_of_mem_coord_set p hV c {j} j (Finset.mem_singleton_self j) D hD y hy)
    ((one_le_order_at_iff_mem_support D y).mpr hYSupp)

theorem coordinate_ideal_order_le_one {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : EtaleCoordinateChart p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : restrictIdeal2 D V = c.coordinateIdeal S)
    (y : X) (hy : y ∈ V) :
    orderAt D y ≤ 1 :=
  order_le_one_of_mem_coord_set p hV c S j hj D hD y hy

theorem coordinate_ideal_order_eq_one {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : EtaleCoordinateChart p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : restrictIdeal2 D V = c.coordinateIdeal S)
    (y : X) (hy : y ∈ V) (hYSupp : y ∈ D.support) :
    orderAt D y = 1 :=
  le_antisymm (order_le_one_of_mem_coord_set p hV c S j hj D hD y hy)
    ((one_le_order_at_iff_mem_support D y).mpr hYSupp)

end SchemeGeometry
