/- Reading edition
Defines locally adapted hypersurfaces, proves they contain the positive multiplicity order
locus, and establishes scheme-theoretic containment of smooth centers supported there in
characteristic zero.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

section AuxiliaryLemmas17

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  [LocallyOfFiniteType p]

def IsAdaptedHypersurface (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
    ((Disjoint (orderLocus A m) (U : Set ↥X) ∧ restrictIdeal2 H U = ⊤) ∨
      (∃ (n : ℕ) (c : EtaleCoordinateChart p U n) (j : Fin n),
        restrictIdeal2 H U = c.coordinateIdeal {j} ∧ IsAdaptedCoordinate k p A m c j))

theorem is_adapted_hypersurface_iff (A : X.IdealSheafData) (m : ℕ) (H : X.IdealSheafData) :
    IsAdaptedHypersurface k p A m H ↔
      ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
        ((Disjoint (orderLocus A m) (U : Set ↥X) ∧ restrictIdeal2 H U = ⊤) ∨
          (∃ (n : ℕ) (c : EtaleCoordinateChart p U n) (j : Fin n),
            restrictIdeal2 H U = c.coordinateIdeal {j} ∧ IsAdaptedCoordinate k p A m c j)) :=
  Iff.rfl

end AuxiliaryLemmas17

section Conjectures

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
  {p : X ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType p] [AlgebraicGeometry.Smooth p]

theorem IsAdaptedHypersurface.order_locus_subset_support {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (h : IsAdaptedHypersurface k p A m H) (hm : 1 ≤ m) :
    orderLocus A m ⊆ (H.support : Set ↥X) := by
  intro x hx
  obtain ⟨U, hU, hxU, hCase⟩ := h x
  rcases hCase with ⟨hdisj, -⟩ | ⟨n, c, j, hH, hPenultEq⟩
  · exact absurd hxU (Set.disjoint_left.mp hdisj hx)
  · have hmem : c.coord2 j ∈ (penultimateIdeal k p A m).ideal ⟨U, hU⟩ :=
      (is_adapted_coordinate_iff_coord_mem k p A m hU c j).mp hPenultEq
    have hSpan :
        H.ideal ⟨U, hU⟩ = Ideal.span (c.coord2 '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
      c.ideal_eq_span_coords hU H {j} hH
    have hle : H.ideal ⟨U, hU⟩ ≤ (penultimateIdeal k p A m).ideal ⟨U, hU⟩ := by
      rw [hSpan, Finset.coe_singleton, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    have hst : stalkIdeal H x ≤ stalkIdeal (penultimateIdeal k p A m) x := by
      rw [stalk_ideal_eq_germ_map H x ⟨U, hU⟩ hxU,
        stalk_ideal_eq_germ_map (penultimateIdeal k p A m) x ⟨U, hU⟩ hxU]
      exact Ideal.map_mono hle
    have hx' : x ∈ (penultimateIdeal k p A m).support :=
      mem_penultimate_support_of_order_locus k p A hm hx
    rw [mem_support_iff_stalk_le_maximal] at hx'
    have hfin : x ∈ H.support := by
      rw [mem_support_iff_stalk_le_maximal]
      exact hst.trans hx'
    exact hfin

end Conjectures

section Center

theorem adapted_hypersurface_le_smooth_center (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (Z A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hZSmooth : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hSupportSubset7 : (Z.support : Set ↥P) ⊆ orderLocus A μ)
    (hH : IsAdaptedHypersurface k p A μ H) :
    H ≤ Z := by
  have hsupp : Z.support ≤ H.support := fun x hx =>
    (hSupportSubset7.trans (hH.order_locus_subset_support hμ)) hx
  have h3 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z.support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal).mp hsupp
  rwa [vanishing_ideal_support_of_smooth p Z hZSmooth] at h3

end Center

end SchemeGeometry
