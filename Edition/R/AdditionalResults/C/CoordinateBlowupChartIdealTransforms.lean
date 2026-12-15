/- Reading edition
Defines the affine coordinate map for a blowup chart and computes pullbacks of coordinate
hyperplane and center ideals in compatible Jacobian charts.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemeGeometry

theorem coordinate_subspace_ideal_empty (k : Type u) [Field k] (m : ℕ) :
    coordinateSubspaceIdeal k m (∅ : Finset (Fin m)) = ⊥ := by
  rw [coordinate_subspace_ideal_eq]
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
  ext U
  simp [Ideal.map_bot]

theorem coordinate_subspace_ideal_singleton (k : Type u) [Field k] (m : ℕ) (j : Fin m) :
    coordinateSubspaceIdeal k m {j} =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)}) := by
  have h : ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
      (({j} : Finset (Fin m)) : Set (Fin m))) =
      {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)} := by
    rw [Finset.coe_singleton, Set.image_singleton]
  rw [coordinate_subspace_ideal_eq, h]

def coordinateBlowupChartMap (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    affineCoordinateSpace k m ⟶ affineCoordinateSpace k m :=
  AffineSpace.homOfVector (affineSpaceProjection2 k m)
    (fun i : ULift.{u} (Fin m) =>
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i)

@[simp]
theorem blowup_chart_map_comp_projection (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m) :
    coordinateBlowupChartMap k m S s ≫ affineSpaceProjection2 k m = affineSpaceProjection2 k m := by
  apply AffineSpace.homOfVector_over

@[simp]
theorem blowup_chart_map_coord (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (i : ULift.{u} (Fin m)) :
    (coordinateBlowupChartMap k m S s).appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
      if i.down ∈ S ∧ i.down ≠ s then
        AffineSpace.coord (Spec (CommRingCat.of k)) i *
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)
      else AffineSpace.coord (Spec (CommRingCat.of k)) i := by
  exact AffineSpace.homOfVector_appTop_coord ..

theorem blowup_chart_map_coord_mem_ne (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (coordinateBlowupChartMap k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) *
        AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : (ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s := ⟨hj, hjs⟩
  rw [blowup_chart_map_coord k m S s (ULift.up j : ULift.{u} (Fin m)), if_pos hc]

theorem blowup_chart_map_coord_pivot (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) :
    (coordinateBlowupChartMap k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
  have hc : ¬ ((ULift.up s : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up s : ULift.{u} (Fin m)).down ≠ s) := by
    rintro ⟨-, h⟩
    exact h rfl
  rw [blowup_chart_map_coord k m S s (ULift.up s : ULift.{u} (Fin m)), if_neg hc]

theorem blowup_chart_map_coord_not_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (coordinateBlowupChartMap k m S s).appTop.hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) =
      AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j) := by
  have hc : ¬ ((ULift.up j : ULift.{u} (Fin m)).down ∈ S ∧
      (ULift.up j : ULift.{u} (Fin m)).down ≠ s) := fun h => hj h.1
  rw [blowup_chart_map_coord k m S s (ULift.up j : ULift.{u} (Fin m)), if_neg hc]

theorem comap_coordinate_ideal_mem_ne (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (coordinateSubspaceIdeal k m {j}).comap (coordinateBlowupChartMap k m S s) =
      coordinateSubspaceIdeal k m {j} * coordinateSubspaceIdeal k m {s} := by
  rw [coordinate_subspace_ideal_singleton, coordinate_subspace_ideal_singleton,
    Scheme.IdealSheafData.comap_of_ideal_top,
    ← Scheme.IdealSheafData.of_ideal_top_mul, Ideal.map_span, Set.image_singleton,
    blowup_chart_map_coord_mem_ne k m S s j hj hjs,
    Ideal.span_singleton_mul_span_singleton]

theorem comap_coordinate_ideal_pivot (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) :
    (coordinateSubspaceIdeal k m {s}).comap (coordinateBlowupChartMap k m S s) = coordinateSubspaceIdeal k m {s} := by
  rw [coordinate_subspace_ideal_singleton, Scheme.IdealSheafData.comap_of_ideal_top,
    Ideal.map_span, Set.image_singleton, blowup_chart_map_coord_pivot k m S s]

theorem comap_coordinate_ideal_not_mem (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (j : Fin m) (hj : j ∉ S) :
    (coordinateSubspaceIdeal k m {j}).comap (coordinateBlowupChartMap k m S s) = coordinateSubspaceIdeal k m {j} := by
  rw [coordinate_subspace_ideal_singleton, Scheme.IdealSheafData.comap_of_ideal_top,
    Ideal.map_span, Set.image_singleton, blowup_chart_map_coord_not_mem k m S s j hj]

theorem comap_coordinate_center_ideal (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (s : Fin m) (hs : s ∈ S) :
    (coordinateSubspaceIdeal k m S).comap (coordinateBlowupChartMap k m S s) = coordinateSubspaceIdeal k m {s} := by
  have key : Ideal.map ((coordinateBlowupChartMap k m S s).appTop.hom)
      (Ideal.span
        ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
          (S : Set (Fin m)))) =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)} := by
    rw [Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro y ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      have hiS : i ∈ S := Finset.mem_coe.mp hi
      show (coordinateBlowupChartMap k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ∈
          Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)}
      by_cases h : i = s
      · have h2 : (coordinateBlowupChartMap k m S s).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s) := by
          rw [h]
          exact blowup_chart_map_coord_pivot k m S s
        rw [h2]
        exact Ideal.mem_span_singleton_self _
      · rw [blowup_chart_map_coord_mem_ne k m S s i hiS h]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have hmem : (coordinateBlowupChartMap k m S s).appTop.hom
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) ∈
          ((coordinateBlowupChartMap k m S s).appTop.hom ''
            ((fun i : Fin m => AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) ''
              (S : Set (Fin m)))) :=
        Set.mem_image_of_mem _ (Set.mem_image_of_mem _ (Finset.mem_coe.mpr hs))
      rw [blowup_chart_map_coord_pivot k m S s] at hmem
      exact Ideal.subset_span hmem
  rw [coordinate_subspace_ideal_eq, Scheme.IdealSheafData.comap_of_ideal_top, key,
    coordinate_subspace_ideal_singleton]

theorem chart_coordinate_ideal_comap {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ coordinateBlowupChartMap k m S s = g ≫ c.map) (T : Finset (Fin m)) :
    (c.coordinateIdeal T).comap g =
      ((coordinateSubspaceIdeal k m T).comap (coordinateBlowupChartMap k m S s)).comap c₁.map := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp, ← hg,
    Scheme.IdealSheafData.comap_comp]

theorem chart_comap_coordinate_ideal_mem_ne {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ coordinateBlowupChartMap k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s) :
    (c.coordinateIdeal {j}).comap g = c₁.coordinateIdeal {j} * c₁.coordinateIdeal {s} := by
  rw [chart_coordinate_ideal_comap c c₁ g hg {j},
    comap_coordinate_ideal_mem_ne k m S s j hj hjs,
    Scheme.IdealSheafData.comap_mul]
  rfl

theorem chart_comap_coordinate_ideal_pivot {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ coordinateBlowupChartMap k m S s = g ≫ c.map) :
    (c.coordinateIdeal {s}).comap g = c₁.coordinateIdeal {s} := by
  rw [chart_coordinate_ideal_comap c c₁ g hg {s},
    comap_coordinate_ideal_pivot k m S s]
  rfl

theorem chart_comap_coordinate_ideal_not_mem {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ coordinateBlowupChartMap k m S s = g ≫ c.map)
    (j : Fin m) (hj : j ∉ S) :
    (c.coordinateIdeal {j}).comap g = c₁.coordinateIdeal {j} := by
  rw [chart_coordinate_ideal_comap c c₁ g hg {j},
    comap_coordinate_ideal_not_mem k m S s j hj]
  rfl

theorem chart_comap_coordinate_center_ideal {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {p₁ : X₁ ⟶ Spec (CommRingCat.of k)}
    {U : X.Opens} {V : X₁.Opens} {m : ℕ} {S : Finset (Fin m)} {s : Fin m}
    (c : EtaleCoordinateChart p U m) (c₁ : EtaleCoordinateChart p₁ V m)
    (g : V.toScheme ⟶ U.toScheme)
    (hg : c₁.map ≫ coordinateBlowupChartMap k m S s = g ≫ c.map) (hs : s ∈ S) :
    (c.coordinateIdeal S).comap g = c₁.coordinateIdeal {s} := by
  rw [chart_coordinate_ideal_comap c c₁ g hg S,
    comap_coordinate_center_ideal k m S s hs]
  rfl

end SchemeGeometry

end
