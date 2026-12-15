/- Reading edition
Proves smoothness for products of disjoint smooth effective Cartier divisors and pullbacks
away from blowup centers, and factors strict transforms of products with a disjoint
factor.
-/

import Mathlib
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCartierDivisorCoordinateCharts
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem restrict_ideal_mul {X : Scheme.{u}} (I J : X.IdealSheafData) (U : X.Opens) :
    restrictIdeal2 (I * J) U = restrictIdeal2 I U * restrictIdeal2 J U :=
  Scheme.IdealSheafData.comap_mul I J U.ι

private theorem comap_chart_map_comp {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U) :
    (π.resLE U V hV ≫ c.map) ≫ affineSpaceProjection2 k m = V.ι ≫ (π ≫ p) := by
  have h1 : π.resLE U V hV ≫ U.ι = V.ι ≫ π := by simp
  rw [Category.assoc, c.map_comp2, ← Category.assoc, h1, Category.assoc]

private theorem comap_chart_map_etale {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    AlgebraicGeometry.Etale (π.resLE U V hV ≫ c.map) := by
  have := he
  have := c.etale2
  infer_instance

def EtaleCoordinateChart.pullbackEtale2 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) : EtaleCoordinateChart (π ≫ p) V m where
  map := π.resLE U V hV ≫ c.map
  map_comp2 := comap_chart_map_comp p π c V hV
  etale2 := comap_chart_map_etale p π c V hV he

theorem EtaleCoordinateChart.comap_map2 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) :
    (EtaleCoordinateChart.pullbackEtale2 p π c V hV he).map = π.resLE U V hV ≫ c.map := rfl

theorem EtaleCoordinateChart.comap_coordinate_ideal {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X' ⟶ X) {U : X.Opens} {m : ℕ}
    (c : EtaleCoordinateChart p U m) (V : X'.Opens) (hV : V ≤ π ⁻¹ᵁ U)
    (he : AlgebraicGeometry.Etale (π.resLE U V hV)) (S : Finset (Fin m)) :
    (EtaleCoordinateChart.pullbackEtale2 p π c V hV he).coordinateIdeal S =
      (c.coordinateIdeal S).comap (π.resLE U V hV) := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.comap_map2,
    Scheme.IdealSheafData.comap_comp]

theorem smooth_cartier_mul_of_disjoint {X : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (A B : X.IdealSheafData) (hA : IsSmoothEffectiveCartierDivisor p A) (hB : IsSmoothEffectiveCartierDivisor p B)
    (hAB : Disjoint (A.support : Set X) (B.support : Set X)) :
    IsSmoothEffectiveCartierDivisor p (A * B) := by
  refine smooth_cartier_of_local_coordinate (p := p) (A * B) ?_
  intro x
  by_cases hxA : x ∈ A.support
  · have hxB : x ∉ B.support := fun h => Set.disjoint_left.mp hAB hxA h
    obtain ⟨U, m, c, j, hxU, hAU⟩ :=
      exists_chart_smooth_cartier_divisor p A hA x hxA
    refine ⟨U ⊓ B.support.compl, ⟨hxU, hxB⟩, m, c.restrict2 inf_le_left, Or.inr ⟨j, ?_⟩⟩
    have hBNeTop : restrictIdeal2 B (U ⊓ B.support.compl) = ⊤ := by
      refine (restrict_ideal_eq_top_iff ..).mpr ?_
      intro y hy
      exact hy.2
    have hc := restrict_coordinate_ideal_of_le (U := U) (V := U ⊓ B.support.compl)
      inf_le_left c A {j} hAU
    rw [restrict_ideal_mul, hBNeTop, Scheme.IdealSheafData.mul_top, hc]
  · by_cases hxB : x ∈ B.support
    · obtain ⟨U, m, c, j, hxU, hLocal54⟩ :=
        exists_chart_smooth_cartier_divisor p B hB x hxB
      refine ⟨U ⊓ A.support.compl, ⟨hxU, hxA⟩, m, c.restrict2 inf_le_left, Or.inr ⟨j, ?_⟩⟩
      have hRestrictTop2 : restrictIdeal2 A (U ⊓ A.support.compl) = ⊤ := by
        refine (restrict_ideal_eq_top_iff ..).mpr ?_
        intro y hy
        exact hy.2
      have hc := restrict_coordinate_ideal_of_le (U := U) (V := U ⊓ A.support.compl)
        inf_le_left c B {j} hLocal54
      rw [restrict_ideal_mul, hRestrictTop2, Scheme.IdealSheafData.top_mul, hc]
    · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
        exists_affine_jacobian_chart_inside p x (A.support.compl ⊓ B.support.compl) ⟨hxA, hxB⟩
      refine ⟨U, hxU, m, c, Or.inl ?_⟩
      have hTopA : restrictIdeal2 A (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (restrict_ideal_eq_top_iff ..).mpr ?_
        intro y hy
        exact hy.1
      have hTopB : restrictIdeal2 B (A.support.compl ⊓ B.support.compl) = ⊤ := by
        refine (restrict_ideal_eq_top_iff ..).mpr ?_
        intro y hy
        exact hy.2
      have hRestrictTop2 : restrictIdeal2 A U = ⊤ := restrict_ideal_top_of_le A hUW hTopA
      have hBNeTop : restrictIdeal2 B U = ⊤ := restrict_ideal_top_of_le B hUW hTopB
      rw [restrict_ideal_mul, hRestrictTop2, hBNeTop, Scheme.IdealSheafData.mul_top]

private theorem restrict_comap_top_of_avoids_support {X X' : Scheme.{u}} (π : X' ⟶ X)
    (B : X.IdealSheafData) (V : X'.Opens) (hV : ∀ y : X', y ∈ V → π.base y ∉ B.support) :
    restrictIdeal2 (B.comap π) V = ⊤ := by
  have hcc : B.comap (V.ι ≫ π) = (B.comap π).comap V.ι := by
    rw [Scheme.IdealSheafData.comap_comp]
  have htop : B.comap (V.ι ≫ π) = ⊤ := by
    refine comap_eq_top_of_avoids_support (V.ι ≫ π) B ?_
    intro y
    have hy : V.ι.base y ∈ Set.range V.ι.base := Set.mem_range_self y
    rw [Scheme.Opens.range_ι] at hy
    have h2 : π.base (V.ι.base y) ∉ B.support := hV _ hy
    simpa using h2
  rw [restrict_ideal_eq_comap, ← hcc]
  exact htop

theorem smooth_cartier_comap_of_disjoint {X X' : Scheme.{u}} {k : Type u} [Field k]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X' ⟶ X) [AlgebraicGeometry.Smooth (π ≫ p)] (Z B : X.IdealSheafData)
    (hπ : isBlowup π Z) (hB : IsSmoothEffectiveCartierDivisor p B)
    (hDisjoint26 : Disjoint (Z.support : Set X) (B.support : Set X)) :
    IsSmoothEffectiveCartierDivisor (π ≫ p) (B.comap π) := by
  refine smooth_cartier_of_local_coordinate (B.comap π) ?_
  intro x'
  by_cases hx : π.base x' ∈ B.support
  · obtain ⟨U, m, c, j, hxU, hLocal54⟩ :=
      exists_chart_smooth_cartier_divisor p B hB (π.base x') hx
    have hxNotMemSupp : π.base x' ∉ Z.support := fun hxMemSupp => (Set.disjoint_left.mp hDisjoint26 hxMemSupp) hx
    have hInfLeU : (U ⊓ Z.support.compl : X.Opens) ≤ U := inf_le_left
    have hNotMemSupp2 : ∀ y : X, y ∈ (U ⊓ Z.support.compl : X.Opens) → y ∉ Z.support :=
      fun y hy => hy.2
    have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl : X.Opens)) :=
      blowup_restrict_iso_off_center hπ (U ⊓ Z.support.compl : X.Opens) hNotMemSupp2
    have hResLeIso : IsIso (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := by
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      exact hiso
    have he : AlgebraicGeometry.Etale (π.resLE (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl) := inferInstance
    have hxV : x' ∈ (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) := ⟨hxU, hxNotMemSupp⟩
    refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens), hxV, m,
      EtaleCoordinateChart.pullbackEtale2 p π (c.restrict2 hInfLeU)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl he, Or.inr ⟨j, ?_⟩⟩
    rw [EtaleCoordinateChart.comap_coordinate_ideal,
      restrict_ideal_comap π B (U ⊓ Z.support.compl : X.Opens)
        (π ⁻¹ᵁ (U ⊓ Z.support.compl : X.Opens)) le_rfl,
      restrict_coordinate_ideal_of_le hInfLeU c B {j} hLocal54]
  · obtain ⟨U, m, hxU, hUW, -, ⟨c⟩⟩ :=
      exists_affine_jacobian_chart_inside (π ≫ p) x' (π ⁻¹ᵁ B.support.compl) hx
    refine ⟨U, hxU, m, c, Or.inl ?_⟩
    refine restrict_comap_top_of_avoids_support π B U ?_
    intro y hy
    have hy' : y ∈ π ⁻¹ᵁ B.support.compl := hUW hy
    exact hy'

theorem strict_transform_mul_of_disjoint {X X' : Scheme.{u}} [IsLocallyNoetherian X']
    (π : X' ⟶ X) (Z A B : X.IdealSheafData)
    (hDisjoint25 : Disjoint (B.support : Set X) (Z.support : Set X)) :
    strictTransformIdeal π Z (A * B) = strictTransformIdeal π Z A * B.comap π := by
  have hQuasiCompactMul : QuasiCompact (offCenterInclusion π Z (A * B)) :=
    SchemeGeometry.quasi_compact_off_center_inclusion π Z (A * B)
  have hQuasiCompactA : QuasiCompact (offCenterInclusion π Z A) :=
    SchemeGeometry.quasi_compact_off_center_inclusion π Z A
  refine ext_of_local_restrict_eq _ _ ?_
  intro x
  by_cases hx : π.base x ∈ Z.support
  · have hxB : π.base x ∉ B.support := fun hB => (Set.disjoint_left.mp hDisjoint25 hB) hx
    refine ⟨π ⁻¹ᵁ B.support.compl, ?_, ?_⟩
    · exact hxB
    · have hNotMem68 : ∀ y : X', y ∈ π ⁻¹ᵁ B.support.compl → π.base y ∉ B.support := by
        intro y hy
        exact hy
      have hBNeTop : restrictIdeal2 (B.comap π) (π ⁻¹ᵁ B.support.compl) = ⊤ :=
        restrict_comap_top_of_avoids_support π B _ hNotMem68
      have hComapTop3 : B.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) = ⊤ := by
        rw [Scheme.IdealSheafData.comap_comp]
        exact hBNeTop
      have hD : (A * B).comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π)
          = A.comap ((π ⁻¹ᵁ B.support.compl).ι ≫ π) := by
        rw [Scheme.IdealSheafData.comap_mul, hComapTop3, Scheme.IdealSheafData.mul_top]
      rw [restrict_ideal_mul, hBNeTop, Scheme.IdealSheafData.mul_top,
        restrict_strict_transform π Z (A * B) (π ⁻¹ᵁ B.support.compl),
        restrict_strict_transform π Z A (π ⁻¹ᵁ B.support.compl)]
      exact strict_transform_congr _ _ Z (A * B) Z A rfl hD
  · refine ⟨π ⁻¹ᵁ Z.support.compl, ?_, ?_⟩
    · exact hx
    · have hNotMem68 : ∀ y : X', y ∈ π ⁻¹ᵁ Z.support.compl → π.base y ∉ Z.support := by
        intro y hy
        exact hy
      rw [strict_restrict_eq_comap_off_center π Z (A * B) _ hNotMem68,
        Scheme.IdealSheafData.comap_mul, restrict_ideal_mul, restrict_ideal_mul,
        strict_restrict_eq_comap_off_center π Z A _ hNotMem68]

end SchemeGeometry

end
