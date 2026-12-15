/- Reading edition
Extends smooth local equations to étale coordinates and transfers charts from nested opens
to show that the kernel locally defines a coordinate subspace.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.L.LocallyCoordinateClosedEmbeddings
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothPullbackOfNormalCrossings
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.A.AffineSpaceSmoothnessAndEmptyBoundary

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def initialCoordinates (c d : ℕ) : Finset (Fin (c + d)) :=
  (Finset.univ : Finset (Fin c)).image (Fin.castAdd d)

theorem initialCoordinates_eq_image (c d : ℕ) :
    initialCoordinates c d = (Finset.univ : Finset (Fin c)).image (Fin.castAdd d) := rfl

theorem card_initialCoordinates (c d : ℕ) : (initialCoordinates c d).card = c := by
  have hinj : Function.Injective (Fin.castAdd d : Fin c → Fin (c + d)) := by
    intro a b hab
    have hCastEq : ((Fin.castAdd d a : Fin (c + d)) : ℕ) = ((Fin.castAdd d b : Fin (c + d)) : ℕ) :=
      congrArg (fun z : Fin (c + d) => (z : ℕ)) hab
    exact Fin.ext hCastEq
  rw [initialCoordinates_eq_image, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

private theorem mem_open_image_of_mem {X' : Scheme.{u}} (U : X'.Opens)
    (V : U.toScheme.Opens) (y : X') (hy : y ∈ U) (h : (⟨y, hy⟩ : ↥U) ∈ V) :
    y ∈ U.ι ''ᵁ V := by
  exact ⟨⟨y, hy⟩, h, rfl⟩

private theorem range_nested_open_inclusions {X' : Scheme.{u}} (U : X'.Opens) (V : U.toScheme.Opens) :
    Set.range ((V.ι ≫ U.ι).base) = (↑(U.ι ''ᵁ V) : Set ↥X') := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, w.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

private def affineSpaceTopChart (k : Type u) [Field k] (c : ℕ) :
    EtaleCoordinateChart (affineSpaceProjection2 k c) (⊤ : (affineCoordinateSpace k c).Opens) c where
  map := (⊤ : (affineCoordinateSpace k c).Opens).ι
  map_comp2 := rfl
  etale2 := inferInstance

private theorem affineSpaceTopChart_map (k : Type u) [Field k] (c : ℕ) :
    (affineSpaceTopChart k c).map = (⊤ : (affineCoordinateSpace k c).Opens).ι := rfl

private theorem restrict_origin_eq_coordinateIdeal (k : Type u) [Field k] (c : ℕ) :
    restrictIdeal2 (coordinateSubspaceIdeal k c (Finset.univ : Finset (Fin c)))
      (⊤ : (affineCoordinateSpace k c).Opens) = (affineSpaceTopChart k c).coordinateIdeal Finset.univ := by
  rw [restrict_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, affineSpaceTopChart_map]

theorem exists_chart_on_open_image {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (U : X'.Opens) (V : U.toScheme.Opens) (n : ℕ)
    (ch : EtaleCoordinateChart (U.ι ≫ p) V n) (D : X'.IdealSheafData) (S : Finset (Fin n))
    (h : restrictIdeal2 (restrictIdeal2 D U) V = ch.coordinateIdeal S) :
    ∃ ch' : EtaleCoordinateChart p (U.ι ''ᵁ V) n, restrictIdeal2 D (U.ι ''ᵁ V) = ch'.coordinateIdeal S := by
  have hr : Set.range ((U.ι ''ᵁ V).ι).base = Set.range ((V.ι ≫ U.ι).base) := by
    rw [Scheme.Opens.range_ι, ← range_nested_open_inclusions]
  let φ : (U.ι ''ᵁ V).toScheme ≅ V.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((U.ι ''ᵁ V).ι) (V.ι ≫ U.ι) hr
  have hfac : φ.hom ≫ (V.ι ≫ U.ι) = (U.ι ''ᵁ V).ι :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  have hcs : (φ.hom ≫ ch.map) ≫ affineSpaceProjection2 k n = (U.ι ''ᵁ V).ι ≫ p := by
    calc (φ.hom ≫ ch.map) ≫ affineSpaceProjection2 k n
        = φ.hom ≫ (ch.map ≫ affineSpaceProjection2 k n) := Category.assoc _ _ _
      _ = φ.hom ≫ (V.ι ≫ (U.ι ≫ p)) := by rw [ch.map_comp2]
      _ = (φ.hom ≫ (V.ι ≫ U.ι)) ≫ p := by simp only [Category.assoc]
      _ = (U.ι ''ᵁ V).ι ≫ p := by rw [hfac]
  have : AlgebraicGeometry.Etale ch.map := ch.etale2
  have hComapEq : (D.comap U.ι).comap V.ι = (coordinateSubspaceIdeal k n S).comap ch.map := by
    rw [← restrict_ideal_eq_comap, ← restrict_ideal_eq_comap, h, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  refine ⟨⟨φ.hom ≫ ch.map, hcs, inferInstance⟩, ?_⟩
  rw [restrict_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  calc D.comap (U.ι ''ᵁ V).ι
      = ((D.comap U.ι).comap V.ι).comap φ.hom := by
        rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    _ = ((coordinateSubspaceIdeal k n S).comap ch.map).comap φ.hom := by rw [hComapEq]
    _ = (coordinateSubspaceIdeal k n S).comap (φ.hom ≫ ch.map) := by
        rw [Scheme.IdealSheafData.comap_comp]

theorem exists_chart_with_initial_coordinates
    {X X' : Scheme.{u}} {k : Type u} [Field k] (p : X' ⟶ Spec (CommRingCat.of k))
    (τ : X ⟶ X') (c : ℕ) (U : X'.Opens) (q : U.toScheme ⟶ affineCoordinateSpace k c)
    [AlgebraicGeometry.Smooth q] (hq : q ≫ affineSpaceProjection2 k c = U.ι ≫ p)
    (hKerEq16 : restrictIdeal2 τ.ker U =
      (coordinateSubspaceIdeal k c (Finset.univ : Finset (Fin c))).comap q)
    (x : X) (hx : τ.base x ∈ U) :
    ∃ (V : U.toScheme.Opens) (_ : IsAffineOpen V) (_ : (⟨τ.base x, hx⟩ : ↥U) ∈ V) (d : ℕ)
      (ch : EtaleCoordinateChart (U.ι ≫ p) V (c + d)),
      restrictIdeal2 (restrictIdeal2 τ.ker U) V = ch.coordinateIdeal (initialCoordinates c d) := by
  have : AlgebraicGeometry.Smooth (affineSpaceProjection2 k c) := affine_space_projection_smooth ..
  obtain ⟨V, hVU, d, ch, hAffine4, hyV, hChSpec2⟩ :=
    exists_smooth_chart_extension (affineSpaceProjection2 k c) q (affineSpaceTopChart k c)
      (⟨τ.base x, hx⟩ : ↥U) (by trivial)
  have hFullCoordIdeal : (coordinateSubspaceIdeal k c (Finset.univ : Finset (Fin c))).ideal
      ⟨⊤, isAffineOpen_top (affineCoordinateSpace k c)⟩
      = Ideal.span ((affineSpaceTopChart k c).coord2 ''
          ((Finset.univ : Finset (Fin c)) : Set (Fin c))) :=
    EtaleCoordinateChart.ideal_eq_span_coords (affineSpaceTopChart k c) (isAffineOpen_top (affineCoordinateSpace k c))
      (coordinateSubspaceIdeal k c (Finset.univ : Finset (Fin c))) Finset.univ
      (restrict_origin_eq_coordinateIdeal k c)
  have hIdealSpan : (restrictIdeal2 τ.ker U).ideal ⟨V, hAffine4⟩
      = Ideal.span (ch.coord2 ''
          ((initialCoordinates c d : Finset (Fin (c + d))) : Set (Fin (c + d)))) := by
    rw [hKerEq16,
      Scheme.IdealSheafData.comap_ideal_eq_map
        (coordinateSubspaceIdeal k c (Finset.univ : Finset (Fin c))) q
        ⟨⊤, isAffineOpen_top (affineCoordinateSpace k c)⟩ ⟨V, hAffine4⟩ hVU,
      hFullCoordIdeal, Ideal.map_span]
    congr 1
    rw [Set.image_image, initialCoordinates_eq_image, Finset.coe_image, Set.image_image]
    exact Set.image_congr (fun j _ => (hChSpec2 j).symm)
  have hcs : ch.map ≫ affineSpaceProjection2 k (c + d) = V.ι ≫ (U.ι ≫ p) := by
    rw [ch.map_comp2, hq]
  refine ⟨V, hAffine4, hyV, d, ⟨ch.map, hcs, ch.etale2⟩, ?_⟩
  exact restrict_ideal_eq_of_span_coordinates hAffine4 _ _ (initialCoordinates c d) hIdealSpan

theorem locally_coordinate_of_smooth_equations {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (τ : X ⟶ X') (c : ℕ)
    (h : ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (q : U.toScheme ⟶ affineCoordinateSpace k c),
      AlgebraicGeometry.Smooth q ∧ q ≫ affineSpaceProjection2 k c = U.ι ≫ p ∧
        restrictIdeal2 τ.ker U =
          (coordinateSubspaceIdeal k c (Finset.univ : Finset (Fin c))).comap q) :
    IsLocallyCoordinateSubspace p τ c := by
  intro x
  obtain ⟨U, hxU, q, hq2, hqc, hKerEq16⟩ := h x
  have := hq2
  obtain ⟨V, hAffine4, hxV, d, ch, hch⟩ :=
    exists_chart_with_initial_coordinates p τ c U q hqc hKerEq16 x hxU
  obtain ⟨ch', hChSpec⟩ :=
    exists_chart_on_open_image p U V (c + d) ch τ.ker (initialCoordinates c d) hch
  exact ⟨U.ι ''ᵁ V, mem_open_image_of_mem U V (τ.base x) hxU hxV, c + d, ch',
    initialCoordinates c d, card_initialCoordinates c d, hChSpec⟩

end SchemeGeometry

end
