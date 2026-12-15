/- Reading edition
Uses restriction and saturation of coordinate ideals to compute strict transforms on
blowup charts, where the distinguished coordinate divisor disappears and the others remain
coordinate divisors.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem restricted_chart_map_comp {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) :
    (V.ι ≫ c.map) ≫ affineSpaceProjection2 k m = V.ι ≫ (U.ι ≫ p) := by
  rw [Category.assoc, c.map_comp2]

private theorem etale_restricted_chart_map {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) :
    AlgebraicGeometry.Etale (V.ι ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.etale2
  infer_instance

def EtaleCoordinateChart.restrict5 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) : EtaleCoordinateChart (U.ι ≫ p) V m where
  map := V.ι ≫ c.map
  map_comp2 := restricted_chart_map_comp c V
  etale2 := etale_restricted_chart_map c V

@[simp]
theorem EtaleCoordinateChart.restrict_map2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) :
    (c.restrict5 V).map = V.ι ≫ c.map := rfl

theorem EtaleCoordinateChart.restrict_coordinate_ideal2 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (V : U.toScheme.Opens) (T : Finset (Fin m)) :
    restrictIdeal2 (c.coordinateIdeal T) V = (c.restrict5 V).coordinateIdeal T := by
  simp only [restrict_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.restrict_map2,
    Scheme.IdealSheafData.comap_comp]

theorem EtaleCoordinateChart.coordinate_ideal_eq_span_on_affine {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (T : Finset (Fin m)) :
    (c.coordinateIdeal T).ideal ⟨V, hV⟩ = Ideal.span ((c.restrict5 V).coord2 '' ↑T) := by
  exact EtaleCoordinateChart.ideal_eq_span_coords (c.restrict5 V) hV (c.coordinateIdeal T) T
    (c.restrict_coordinate_ideal2 V T)

theorem EtaleCoordinateChart.singleton_ideal_eq_span_on_affine {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (i : Fin m) :
    (c.coordinateIdeal {i}).ideal ⟨V, hV⟩ = Ideal.span {(c.restrict5 V).coord2 i} := by
  rw [c.coordinate_ideal_eq_span_on_affine hV {i}, Finset.coe_singleton, Set.image_singleton]

theorem EtaleCoordinateChart.saturate_coordinate_product {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (offSupportInclusion (c.coordinateIdeal {s})
      (c.coordinateIdeal {j} * c.coordinateIdeal {s}))] :
    saturatedIdeal (c.coordinateIdeal {s}) (c.coordinateIdeal {j} * c.coordinateIdeal {s}) = c.coordinateIdeal {j} := by
  have key : ∀ V : U.toScheme.affineOpens,
      (saturatedIdeal (c.coordinateIdeal {s}) (c.coordinateIdeal {j} * c.coordinateIdeal {s})).ideal V =
        (c.coordinateIdeal {j}).ideal V := by
    intro V
    have ht : (c.coordinateIdeal {s}).ideal V = Ideal.span {(c.restrict5 V.1).coord2 s} :=
      c.singleton_ideal_eq_span_on_affine V.2 s
    have hu : (c.coordinateIdeal {j}).ideal V = Ideal.span {(c.restrict5 V.1).coord2 j} :=
      c.singleton_ideal_eq_span_on_affine V.2 j
    have hIdealMulEq : (c.coordinateIdeal {j} * c.coordinateIdeal {s}).ideal V =
        Ideal.span {(c.restrict5 V.1).coord2 s} * (c.coordinateIdeal {j}).ideal V := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ht]
      exact mul_comm _ _
    have hCoordMulMem : ∀ g : Γ(U.toScheme, V.1),
        (c.restrict5 V.1).coord2 s * g ∈ (c.coordinateIdeal {j}).ideal V →
          g ∈ (c.coordinateIdeal {j}).ideal V := by
      intro g hg
      rw [hu] at hg ⊢
      exact mem_span_coord_of_other_mul_mem V.2 (c.restrict5 V.1) hjs g hg
    exact saturated_ideal_eq_of_factor _ _ V _ ht _ hIdealMulEq hCoordMulMem
  exact Scheme.IdealSheafData.ext (funext key)

theorem EtaleCoordinateChart.saturate_coordinate_self {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (s : Fin m)
    [QuasiCompact (offSupportInclusion (c.coordinateIdeal {s}) (c.coordinateIdeal {s}))] :
    saturatedIdeal (c.coordinateIdeal {s}) (c.coordinateIdeal {s}) = ⊤ := by
  have key : ∀ V : U.toScheme.affineOpens,
      (saturatedIdeal (c.coordinateIdeal {s}) (c.coordinateIdeal {s})).ideal V = ⊤ := by
    intro V
    have ht : (c.coordinateIdeal {s}).ideal V = Ideal.span {(c.restrict5 V.1).coord2 s} :=
      c.singleton_ideal_eq_span_on_affine V.2 s
    exact saturated_ideal_eq_top_of_pow_le (c.coordinateIdeal {s}) (c.coordinateIdeal {s}) V
      ((c.restrict5 V.1).coord2 s) ht 1 (by simp [ht])
  ext V
  simp [key V, Scheme.IdealSheafData.ideal_top, Pi.top_apply]

private theorem mem_coord_span_of_pow_mul_mem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (hU : IsAffineOpen U) (c : EtaleCoordinateChart p U m) {j s : Fin m} (hjs : j ≠ s) :
    ∀ (n : ℕ) (x : ↑(X.presheaf.obj (op U))),
      c.coord2 s ^ n * x ∈ Ideal.span {c.coord2 j} → x ∈ Ideal.span {c.coord2 j} := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simpa using hx
  | succ n ih =>
      intro x hx
      refine mem_span_coord_of_other_mul_mem hU c hjs x (ih (c.coord2 s * x) ?_)
      have h : c.coord2 s ^ n * (c.coord2 s * x) = c.coord2 s ^ (n + 1) * x := by ring
      rw [h]
      exact hx

theorem EtaleCoordinateChart.saturate_distinct_coordinate {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (offSupportInclusion (c.coordinateIdeal {s}) (c.coordinateIdeal {j}))] :
    saturatedIdeal (c.coordinateIdeal {s}) (c.coordinateIdeal {j}) = c.coordinateIdeal {j} := by
  ext V f
  have hVs : (c.coordinateIdeal {s}).ideal V = Ideal.span {(c.restrict5 V.1).coord2 s} :=
    c.singleton_ideal_eq_span_on_affine V.2 s
  have hIdealSpan : (c.coordinateIdeal {j}).ideal V = Ideal.span {(c.restrict5 V.1).coord2 j} :=
    c.singleton_ideal_eq_span_on_affine V.2 j
  rw [mem_saturated_ideal_iff (c.coordinateIdeal {s}) (c.coordinateIdeal {j}) V
      ((c.restrict5 V.1).coord2 s) hVs f, hIdealSpan]
  constructor
  · rintro ⟨n, hn⟩
    exact mem_coord_span_of_pow_mul_mem V.2 (c.restrict5 V.1) hjs n f hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

namespace CoordinateBlowupChart

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleCoordinateChart p U m} {S : Finset (Fin m)} {s : Fin m}

theorem strict_transform_of_mem_ne_pivot (B : CoordinateBlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : restrictIdeal2 D U = c.coordinateIdeal {j}) :
    restrictIdeal2 (strictTransformIdeal π Z D) B.domain = B.chart2.coordinateIdeal {j} := by
  have hQuasiCompact5 : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (offCenterInclusion π Z D))
  have hE : restrictIdeal2 (Z.comap π) B.domain = B.chart2.coordinateIdeal {s} := by
    have h := B.restrict_exceptional_eq_coord_ideal Z hs hDataZ
    rwa [exceptional_ideal_eq_comap] at h
  have hRestrictEq13 : restrictIdeal2 (D.comap π) B.domain =
      B.chart2.coordinateIdeal {j} * B.chart2.coordinateIdeal {s} :=
    B.restrict_comap_coord_ideal_mem_center D j hj hjs hD
  have hq := quasiCompact_restrict_off_support (Z.comap π) (D.comap π) B.domain
  rw [hE, hRestrictEq13] at hq
  have := hq
  rw [strict_transform_eq_saturated, restrict_saturated_ideal (Z.comap π) (D.comap π) B.domain,
    hE, hRestrictEq13]
  exact B.chart2.saturate_coordinate_product j s hjs

theorem strict_transform_of_pivot (B : CoordinateBlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (hD : restrictIdeal2 D U = c.coordinateIdeal {s}) :
    restrictIdeal2 (strictTransformIdeal π Z D) B.domain = ⊤ := by
  have hQuasiCompact5 : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (offCenterInclusion π Z D))
  have hE : restrictIdeal2 (Z.comap π) B.domain = B.chart2.coordinateIdeal {s} := by
    have h := B.restrict_exceptional_eq_coord_ideal Z hs hDataZ
    rwa [exceptional_ideal_eq_comap] at h
  have hRestrictEq13 : restrictIdeal2 (D.comap π) B.domain = B.chart2.coordinateIdeal {s} :=
    B.restrict_comap_coord_ideal_self D hD
  have hq := quasiCompact_restrict_off_support (Z.comap π) (D.comap π) B.domain
  rw [hE, hRestrictEq13] at hq
  have := hq
  rw [strict_transform_eq_saturated, restrict_saturated_ideal (Z.comap π) (D.comap π) B.domain,
    hE, hRestrictEq13]
  exact B.chart2.saturate_coordinate_self s

theorem strict_transform_of_not_mem_center (B : CoordinateBlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (j : Fin m) (hj : j ∉ S)
    (hD : restrictIdeal2 D U = c.coordinateIdeal {j}) :
    restrictIdeal2 (strictTransformIdeal π Z D) B.domain = B.chart2.coordinateIdeal {j} := by
  have hQuasiCompact5 : QuasiCompact (offSupportInclusion (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (offCenterInclusion π Z D))
  have hjs : j ≠ s := by
    rintro rfl
    exact hj hs
  have hE : restrictIdeal2 (Z.comap π) B.domain = B.chart2.coordinateIdeal {s} := by
    have h := B.restrict_exceptional_eq_coord_ideal Z hs hDataZ
    rwa [exceptional_ideal_eq_comap] at h
  have hRestrictEq13 : restrictIdeal2 (D.comap π) B.domain = B.chart2.coordinateIdeal {j} :=
    B.restrict_comap_coord_ideal_not_mem D j hj hD
  have hq := quasiCompact_restrict_off_support (Z.comap π) (D.comap π) B.domain
  rw [hE, hRestrictEq13] at hq
  have := hq
  rw [strict_transform_eq_saturated, restrict_saturated_ideal (Z.comap π) (D.comap π) B.domain,
    hE, hRestrictEq13]
  exact B.chart2.saturate_distinct_coordinate j s hjs

theorem strict_transform_coordinate_ideal (B : CoordinateBlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (hs : s ∈ S) (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (j : Fin m) (hD : restrictIdeal2 D U = c.coordinateIdeal {j}) :
    restrictIdeal2 (strictTransformIdeal π Z D) B.domain =
      if j = s then ⊤ else B.chart2.coordinateIdeal {j} := by
  by_cases hj : j = s
  · rw [if_pos hj]
    have hD' : restrictIdeal2 D U = c.coordinateIdeal {s} := by rw [hD, hj]
    exact B.strict_transform_of_pivot Z D hs hDataZ hD'
  · rw [if_neg hj]
    by_cases hjMem12 : j ∈ S
    · exact B.strict_transform_of_mem_ne_pivot Z D hs hDataZ j hjMem12 hj hD
    · exact B.strict_transform_of_not_mem_center Z D hs hDataZ j hjMem12 hD

theorem strict_transform_of_restrict_top (B : CoordinateBlowupChart π c S s)
    (Z D : X.IdealSheafData) (hD : restrictIdeal2 D U = ⊤) :
    restrictIdeal2 (strictTransformIdeal π Z D) B.domain = ⊤ := by
  have h1 : restrictIdeal2 (D.comap π) B.domain = ⊤ := B.restrict_comap_top D hD
  have h2 : D.comap π ≤ strictTransformIdeal π Z D := comap_le_strict_transform_ideal π Z D
  have h3 : restrictIdeal2 (D.comap π) B.domain ≤
      restrictIdeal2 (strictTransformIdeal π Z D) B.domain := by
    rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap]
    exact Scheme.IdealSheafData.comap_mono (Scheme.Opens.ι B.domain) h2
  rw [h1] at h3
  exact le_antisymm le_top h3

end CoordinateBlowupChart

end SchemeGeometry

end
