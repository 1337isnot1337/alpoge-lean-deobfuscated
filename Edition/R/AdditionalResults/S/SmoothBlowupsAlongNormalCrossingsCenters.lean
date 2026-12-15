/- Reading edition
Uses local Jacobian charts to show that blowing up a normal crossings center preserves
ambient smoothness and gives a smooth effective Cartier exceptional divisor.
-/

import Mathlib
import R.AdditionalResults.B.BlowupIsomorphismOffCenter
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.A.AffineSpaceSmoothnessAndEmptyBoundary
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

namespace SchemeGeometry

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {Z : X.IdealSheafData}
  {E : List X.IdealSheafData}

theorem exceptional_has_normal_crossings (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) :
    CenterHasNormalCrossings (π ≫ p) (exceptionalIdeal π Z) [] := by
  rw [center_has_normal_crossings_iff]
  intro x hx
  rw [exceptional_ideal_eq_comap] at hx
  have hy : π.base x ∈ Z.support := by
    simp only [Scheme.IdealSheafData.support_comap] at hx
    exact hx
  obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := hDataZ.exists_adapted_coordinates hy
  have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
  obtain ⟨s, hs, hxs⟩ := exists_mem_coordinate_blowup_chart π c S hπ hZU x hxU
  refine ⟨(coordinateBlowupChart π c S hπ hZU s hs).domain, hxs, m,
    (coordinateBlowupChart π c S hπ hZU s hs).chart2, fun _ => none, {s}, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro i hi
    exact absurd hi (Nat.not_lt_zero i)
  · exact CoordinateBlowupChart.restrict_exceptional_eq_coord_ideal
      (coordinateBlowupChart π c S hπ hZU s hs) Z hs hZU

theorem exceptional_smooth_cartier (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) :
    IsSmoothEffectiveCartierDivisor (π ≫ p) (exceptionalIdeal π Z) := by
  have hsmooth : Smooth ((exceptionalIdeal π Z).subschemeι ≫ (π ≫ p)) :=
    smooth_of_center_normal_crossings (exceptionalIdeal π Z) []
      (exceptional_has_normal_crossings hDataZ hπ)
  have hExcProp : isEffectiveCartierIdeal (exceptionalIdeal π Z) := by
    rw [exceptional_ideal_eq_comap]
    exact hπ.1
  exact (smooth_effective_cartier_divisor_iff (π ≫ p) (exceptionalIdeal π Z)).mpr ⟨hExcProp, hsmooth⟩

private theorem smooth_of_jacobian_chart {Y : Scheme.{u}} {K : Type u}
    [Field K] {q : Y ⟶ Spec (CommRingCat.of K)} {V : Y.Opens} {n : ℕ} (c : EtaleCoordinateChart q V n) :
    Smooth (V.ι ≫ q) := by
  have := c.etale2
  have hSmooth31 : Smooth c.map := inferInstance
  have hsa : Smooth (affineSpaceProjection2 K n) := affine_space_projection_smooth K n
  rw [← c.map_comp2]
  infer_instance

theorem smooth_blowup_of_normal_crossings [Smooth p] (hDataZ : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) :
    Smooth (π ≫ p) := by
  have key : ∀ x : ↥X₁, ∃ V : X₁.Opens, x ∈ V ∧ Smooth (V.ι ≫ (π ≫ p)) := by
    intro x
    by_cases hxs : π.base x ∈ Z.support
    · obtain ⟨U, hyU, m, c, a, S, -, -, -, hZU⟩ := hDataZ.exists_adapted_coordinates hxs
      have hxU : x ∈ (TopologicalSpace.Opens.map π.base).obj U := hyU
      obtain ⟨s, hs, hxB⟩ := exists_mem_coordinate_blowup_chart π c S hπ hZU x hxU
      exact ⟨(coordinateBlowupChart π c S hπ hZU s hs).domain, hxB,
        smooth_of_jacobian_chart (coordinateBlowupChart π c S hπ hZU s hs).chart2⟩
    · refine ⟨π ⁻¹ᵁ Z.support.compl, hxs, ?_⟩
      have : IsIso (AlgebraicGeometry.morphismRestrict π Z.support.compl) :=
        blowup_iso_off_center X X₁ π Z hπ
      have h1 : (π ⁻¹ᵁ Z.support.compl).ι ≫ (π ≫ p) =
          AlgebraicGeometry.morphismRestrict π Z.support.compl ≫
            (Scheme.Opens.ι Z.support.compl ≫ p) := by
        rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
      rw [h1]
      infer_instance
  choose U hU hSmooth31 using key
  have hSupTop : iSup U = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hU x⟩
  exact smooth_of_open_cover (π ≫ p) U hSupTop hSmooth31

theorem exceptional_smooth_cartier_empty
    (hDataZ : CenterHasNormalCrossings p Z ([] : List X.IdealSheafData)) (hπ : isBlowup π Z) :
    IsSmoothEffectiveCartierDivisor (π ≫ p) (exceptionalIdeal π Z) :=
  exceptional_smooth_cartier hDataZ hπ

theorem smooth_blowup_of_empty_boundary [Smooth p]
    (hDataZ : CenterHasNormalCrossings p Z ([] : List X.IdealSheafData)) (hπ : isBlowup π Z) :
    Smooth (π ≫ p) :=
  smooth_blowup_of_normal_crossings hDataZ hπ

end SchemeGeometry
