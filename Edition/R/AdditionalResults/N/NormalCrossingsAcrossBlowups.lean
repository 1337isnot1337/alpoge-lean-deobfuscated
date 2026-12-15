/- Reading edition
Combines local arguments over and away from a normal crossings center to show that strict
transforms together with the exceptional ideal form a simple normal crossings boundary.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.C.CoordinateDivisorStrictTransforms
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem center_comap_eq_top_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    Z.comap (V.ι ≫ π) = ⊤ := by
  refine comap_eq_top_of_avoids_support _ Z fun x => ?_
  show π.base x.1 ∉ Z.support
  exact hV x.2

private theorem restrict_comap_eq_comap_restrict {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (D : X.IdealSheafData) (W : X.Opens) :
    restrictIdeal2 (D.comap π) (π ⁻¹ᵁ W) = (restrictIdeal2 D W).comap (π ∣_ W) := by
  rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

private theorem transformed_boundary_length {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length = E.length + 1 := by
  simp

private theorem transformed_boundary_get_lt {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (i : ℕ) (hi : i < E.length)
    {h : i < (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length} :
    (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z])[i]'h
      = strictTransformIdeal π Z (E[i]'hi) := by
  rw [List.getElem_append_left (by simpa using hi)]
  simp

private theorem transformed_boundary_get_last {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData)
    {h : E.length < (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length} :
    (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z])[E.length]'h
      = exceptionalIdeal π Z := by
  rw [List.getElem_append_right (by simp)]
  simp

theorem blowup_restrict_iso_off_center {X X₁ : Scheme.{u}} {π : X₁ ⟶ X}
    {Z : X.IdealSheafData} (hπ : isBlowup π Z) (W : X.Opens)
    (hW : ∀ x : X, x ∈ W → x ∉ Z.support) :
    IsIso (π ∣_ W) := by
  have h1 := hπ.restrict2 W
  have h2 : Z.comap (Scheme.Opens.ι W) = ⊤ := by
    refine comap_eq_top_of_avoids_support _ Z fun x => ?_
    show x.1 ∉ Z.support
    exact hW x.1 x.2
  rw [h2] at h1
  exact h1.isIso_of_top

theorem strict_restrict_eq_comap_of_le {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    restrictIdeal2 (strictTransformIdeal π Z D) V = restrictIdeal2 (D.comap π) V := by
  have := quasiCompact_off_center_restrict π Z D V
  have hZComapTop : Z.comap (V.ι ≫ π) = ⊤ := center_comap_eq_top_off_center π Z V hV
  rw [restrict_strict_transform π Z D V, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp]
  refine Scheme.IdealSheafData.ext ?_
  funext W
  exact strict_transform_eq_of_isUnit (V.ι ≫ π) Z D W 1 (by simp [hZComapTop]) isUnit_one

theorem strict_restrict_eq_comap_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (offCenterInclusion π Z D)]
    (V : X₁.Opens) (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    restrictIdeal2 (strictTransformIdeal π Z D) V = restrictIdeal2 (D.comap π) V := by
  refine strict_restrict_eq_comap_of_le π Z D V ?_
  intro x hx
  exact hV x hx

theorem exceptional_restrict_eq_top_of_le {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens) (hV : V ≤ π ⁻¹ᵁ Z.support.compl) :
    restrictIdeal2 (exceptionalIdeal π Z) V = ⊤ := by
  rw [restrict_ideal_eq_comap, exceptional_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp]
  exact center_comap_eq_top_off_center π Z V hV

theorem exceptional_restrict_top_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (V : X₁.Opens)
    (hV : ∀ x : X₁, x ∈ V → π.base x ∉ Z.support) :
    restrictIdeal2 (exceptionalIdeal π Z) V = ⊤ := by
  refine exceptional_restrict_eq_top_of_le π Z V ?_
  intro x hx
  exact hV x hx

theorem normal_crossings_at_over_center {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : isBlowup π Z)
    (hNormalCrossings4 : CenterHasNormalCrossings p Z E) (x₁ : X₁) (hx₁ : π.base x₁ ∈ Z.support) :
    HasNormalCrossingsAt (π ≫ p) (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]) x₁ := by
  classical
  have hTransformQC : ∀ D : X.IdealSheafData, QuasiCompact (offCenterInclusion π Z D) :=
    fun D => quasi_compact_off_center_inclusion2 π Z D
  unfold CenterHasNormalCrossings at hNormalCrossings4
  obtain ⟨U, hxU, m, c, a, S, hCenterSpec2, hChartSpec10, hIdealSpec5, hZU⟩ := hNormalCrossings4 _ hx₁
  have hxMemPreimage : x₁ ∈ π ⁻¹ᵁ U := hxU
  obtain ⟨s, hs, hxMemChart⟩ := exists_mem_coordinate_blowup_chart π c S hπ hZU x₁ hxMemPreimage
  set B := coordinateBlowupChart π c S hπ hZU s hs with hBDef
  have hlen : (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length = E.length + 1 :=
    transformed_boundary_length π Z E
  unfold HasNormalCrossingsAt
  refine ⟨B.domain, hxMemChart, m, B.chart2,
    fun i => if i = E.length then some s else if a i = some s then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htNe6
    have haSome : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have haEqSome : (if j = E.length then some s else if a j = some s then none else a j) = some t :=
      htNe6
    rw [hlen] at hi hj
    by_cases hiLt4 : i = E.length
    · by_cases hIndexLt7 : j = E.length
      · rw [hiLt4, hIndexLt7]
      · exfalso
        rw [if_pos hiLt4] at haSome
        rw [if_neg hIndexLt7] at haEqSome
        have hSomeEq3 : s = t := Option.some.inj haSome
        by_cases haj : a j = some s
        · rw [if_pos haj] at haEqSome
          simp at haEqSome
        · rw [if_neg haj] at haEqSome
          exact haj (by rw [haEqSome, ← hSomeEq3])
    · by_cases hIndexLt7 : j = E.length
      · exfalso
        rw [if_pos hIndexLt7] at haEqSome
        rw [if_neg hiLt4] at haSome
        have hSomeEq3 : s = t := Option.some.inj haEqSome
        by_cases hai : a i = some s
        · rw [if_pos hai] at haSome
          simp at haSome
        · rw [if_neg hai] at haSome
          exact hai (by rw [haSome, ← hSomeEq3])
      · rw [if_neg hiLt4] at haSome
        rw [if_neg hIndexLt7] at haEqSome
        by_cases hai : a i = some s
        · rw [if_pos hai] at haSome
          simp at haSome
        · rw [if_neg hai] at haSome
          by_cases haj : a j = some s
          · rw [if_pos haj] at haEqSome
            simp at haEqSome
          · rw [if_neg haj] at haEqSome
            exact hCenterSpec2 i (by omega) j (by omega) t haSome haEqSome
  · intro i h hnone
    have hNone3 : (if i = E.length then some s else if a i = some s then none else a i) = none :=
      hnone
    have hiLtSucc : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases hiLt4 : i = E.length
    · rw [if_pos hiLt4] at hNone3
      simp at hNone3
    · have hi : i < E.length := by omega
      rw [transformed_boundary_get_lt π Z E             i hi]
      rw [if_neg hiLt4] at hNone3
      by_cases hai : a i = some s
      · have hD := hIdealSpec5 i hi s hai
        have hres := CoordinateBlowupChart.strict_transform_coordinate_ideal B Z (E[i]'hi) hs hZU s hD
        simpa using hres
      · rw [if_neg hai] at hNone3
        exact CoordinateBlowupChart.strict_transform_of_restrict_top       B Z (E[i]'hi) (hChartSpec10 i hi hNone3)
  · intro i h t hti
    have haSome : (if i = E.length then some s else if a i = some s then none else a i) = some t :=
      hti
    have hiLtSucc : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases hiLt4 : i = E.length
    · subst hiLt4
      rw [transformed_boundary_get_last π Z E]
      have hSomeEq3 : s = t := by simpa using haSome
      rw [← hSomeEq3]
      exact CoordinateBlowupChart.restrict_exceptional_eq_coord_ideal B Z hs hZU
    · have hi : i < E.length := by omega
      rw [transformed_boundary_get_lt π Z E             i hi]
      rw [if_neg hiLt4] at haSome
      by_cases hai : a i = some s
      · rw [if_pos hai] at haSome
        simp at haSome
      · rw [if_neg hai] at haSome
        have hD := hIdealSpec5 i hi t haSome
        have hSomeEq3 : t ≠ s := by
          intro hh
          exact hai (by rw [haSome, hh])
        rw [CoordinateBlowupChart.strict_transform_coordinate_ideal         B Z (E[i]'hi) hs hZU t hD,
          if_neg hSomeEq3]

theorem normal_crossings_at_off_center {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : isBlowup π Z)
    (hE : IsSimpleNormalCrossings p E) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    HasNormalCrossingsAt (π ≫ p) (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]) x₁ := by
  classical
  have hTransformQC : ∀ D : X.IdealSheafData, QuasiCompact (offCenterInclusion π Z D) :=
    fun D => quasi_compact_off_center_inclusion2 π Z D
  rw [simple_normal_crossings_iff] at hE
  obtain ⟨hEData3, hEpos⟩ := hE
  have hpos := hEpos (π.base x₁)
  unfold HasNormalCrossingsAt at hpos
  obtain ⟨U, hxU, m, c, a, hCenterSpec2, hChartSpec10, hIdealSpec5⟩ := hpos
  have hWU : U ⊓ Z.support.compl ≤ U := inf_le_left
  have hiso : IsIso (π ∣_ (U ⊓ Z.support.compl)) :=
    blowup_restrict_iso_off_center hπ (U ⊓ Z.support.compl) (fun x hx => hx.2)
  have hxW : π.base x₁ ∈ U ⊓ Z.support.compl := ⟨hxU, hx₁⟩
  have hPreimageLe : (π ⁻¹ᵁ (U ⊓ Z.support.compl)) ≤ π ⁻¹ᵁ Z.support.compl := fun x hx => hx.2
  have hcs : ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.restrict2 hWU).map) ≫ affineSpaceProjection2 k m
      = (π ⁻¹ᵁ (U ⊓ Z.support.compl)).ι ≫ (π ≫ p) := by
    rw [Category.assoc, (c.restrict2 hWU).map_comp2, ← Category.assoc, morphismRestrict_ι,
      Category.assoc]
  have het : Etale ((π ∣_ (U ⊓ Z.support.compl)) ≫ (c.restrict2 hWU).map) := by
    have : IsIso (π ∣_ (U ⊓ Z.support.compl)) := hiso
    have : Etale (c.restrict2 hWU).map := (c.restrict2 hWU).etale2
    infer_instance
  have hlen : (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]).length = E.length + 1 :=
    transformed_boundary_length π Z E
  unfold HasNormalCrossingsAt
  refine ⟨π ⁻¹ᵁ (U ⊓ Z.support.compl), hxW, m,
    ⟨(π ∣_ (U ⊓ Z.support.compl)) ≫ (c.restrict2 hWU).map, hcs, het⟩,
    fun i => if i = E.length then none else a i, ?_, ?_, ?_⟩
  · intro i hi j hj t hti htNe6
    have haSome : (if i = E.length then none else a i) = some t := hti
    have haEqSome : (if j = E.length then none else a j) = some t := htNe6
    rw [hlen] at hi hj
    have hiLt4 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at haSome
      simp at haSome
    have hIndexLt7 : j ≠ E.length := by
      intro hh
      rw [if_pos hh] at haEqSome
      simp at haEqSome
    rw [if_neg hiLt4] at haSome
    rw [if_neg hIndexLt7] at haEqSome
    exact hCenterSpec2 i (by omega) j (by omega) t haSome haEqSome
  · intro i h hnone
    have hiLtSucc : i < E.length + 1 := by rw [hlen] at h; exact h
    by_cases hiLt4 : i = E.length
    · subst hiLt4
      rw [transformed_boundary_get_last π Z E]
      exact exceptional_restrict_eq_top_of_le π Z _ hPreimageLe
    · have hi : i < E.length := by omega
      have hNone3 : (if i = E.length then none else a i) = none := hnone
      rw [if_neg hiLt4] at hNone3
      rw [transformed_boundary_get_lt π Z E             i hi,
        strict_restrict_eq_comap_of_le                     π Z (E[i]'hi) _ hPreimageLe,
        restrict_comap_eq_comap_restrict                     π (E[i]'hi) (U ⊓ Z.support.compl),
        restrict_ideal_top_of_le (E[i]'hi)           hWU (hChartSpec10 i hi hNone3)]
      exact Scheme.IdealSheafData.comap_top _
  · intro i h t hti
    have haSome : (if i = E.length then none else a i) = some t := hti
    have hiLtSucc : i < E.length + 1 := by rw [hlen] at h; exact h
    have hiLt4 : i ≠ E.length := by
      intro hh
      rw [if_pos hh] at haSome
      simp at haSome
    have hi : i < E.length := by omega
    rw [if_neg hiLt4] at haSome
    rw [transformed_boundary_get_lt π Z E i hi,
      strict_restrict_eq_comap_of_le π Z (E[i]'hi) _ hPreimageLe,
      restrict_comap_eq_comap_restrict π (E[i]'hi) (U ⊓ Z.support.compl),
      restrict_coordinate_ideal_of_le hWU c (E[i]'hi) {t} (hIdealSpec5 i hi t haSome)]
    simp only [EtaleCoordinateChart.coordinate_ideal_eq_comap]
    exact (Scheme.IdealSheafData.comap_comp ..).symm

theorem simple_normal_crossings_blowup {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (hπ : isBlowup π Z) (hE : IsSimpleNormalCrossings p E)
    (hNormalCrossings4 : CenterHasNormalCrossings p Z E) :
    IsSimpleNormalCrossings (π ≫ p) (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]) := by
  classical
  have hat : ∀ x₁ : X₁,
      HasNormalCrossingsAt (π ≫ p) (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z]) x₁ := by
    intro x₁
    by_cases hx : π.base x₁ ∈ Z.support
    · exact normal_crossings_at_over_center p π Z E hπ hNormalCrossings4 x₁ hx
    · exact normal_crossings_at_off_center p π Z E hπ hE x₁ hx
  rw [simple_normal_crossings_iff]
  refine ⟨?_, hat⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine smooth_cartier_of_local_coordinate _ fun x₁ => ?_
  have hx := hat x₁
  unfold HasNormalCrossingsAt at hx
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hx
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none => exact Or.inl (h2 i hi hai)
  | some t => exact Or.inr ⟨t, h3 i hi t hai⟩

theorem simple_normal_crossings_blowup_cons {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    [NoetherianSpace X₁] (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (H : X.IdealSheafData) (E : List X.IdealSheafData) (hπ : isBlowup π Z)
    (hE : IsSimpleNormalCrossings p (H :: E)) (hNormalCrossings4 : CenterHasNormalCrossings p Z (H :: E)) :
    IsSimpleNormalCrossings (π ≫ p)
      (strictTransformIdeal π Z H :: (E.map (strictTransformIdeal π Z) ++ [exceptionalIdeal π Z])) :=
  simple_normal_crossings_blowup p π Z (H :: E) hπ hE hNormalCrossings4

end SchemeGeometry

end
