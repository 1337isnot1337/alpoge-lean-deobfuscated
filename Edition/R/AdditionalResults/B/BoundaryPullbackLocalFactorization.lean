/- Reading edition
Factors each boundary ideal locally after blowup into its strict transform and an
exceptional factor whose exponent records local containment of the center.
-/

import Mathlib
import R.AdditionalResults.C.CartierSupportAvoidsComponents
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.C.CoordinateDivisorStrictTransforms
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.S.StrictTransformRestrictedToCenter
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.ClosedImmersionCoordinateCovers
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem mem_restrict_ideal_support_iff {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∈ (restrictIdeal2 K V).support ↔ V.ι v ∈ K.support := by
  rw [restrict_ideal_eq_comap]
  have h : (↑(K.comap V.ι).support : Set ↥V.toScheme) = ⇑V.ι ⁻¹' (↑K.support : Set ↥Y) :=
    support_comap_eq_preimage V.ι K
  exact Set.ext_iff.mp h v

theorem not_mem_restrict_ideal_support_iff {Y : Scheme.{u}} (K : Y.IdealSheafData) (V : Y.Opens)
    (v : ↥V.toScheme) :
    v ∉ (restrictIdeal2 K V).support ↔ V.ι v ∉ K.support :=
  not_congr (mem_restrict_ideal_support_iff K V v)

theorem local_factorization_off_center {X X₁ : Scheme.{u}}
    [IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (x₁ : ↥X₁)
    (hx₁ : π x₁ ∉ Z.support) :
    ∃ V : X₁.Opens, x₁ ∈ V ∧
      restrictIdeal2 (D.comap π) V =
        restrictIdeal2 (strictTransformIdeal π Z D) V * restrictIdeal2 (exceptionalIdeal π Z) V ^ 1 := by
  refine ⟨π ⁻¹ᵁ Z.support.compl, hx₁, ?_⟩
  rw [strict_restrict_eq_comap_of_le π Z D _ le_rfl,
    exceptional_restrict_eq_top_of_le π Z _ le_rfl, pow_one,
    Scheme.IdealSheafData.mul_top]

theorem center_subset_divisor_of_coord_mem {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (Z D : X.IdealSheafData) (S : Finset (Fin m)) (j : Fin m) (hj : j ∈ S)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (hD : restrictIdeal2 D U = c.coordinateIdeal {j}) :
    (↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X) := by
  have hle : restrictIdeal2 D U ≤ restrictIdeal2 Z U := by
    rw [hD, hDataZ]
    exact c.coordinate_ideal_mono (Finset.singleton_subset_iff.mpr hj)
  intro x hx
  obtain ⟨v, hV2⟩ : ∃ v : ↥U.toScheme, U.ι v = x := ⟨⟨x, hx.2⟩, rfl⟩
  have h1 : v ∈ (restrictIdeal2 Z U).support := by
    rw [mem_restrict_ideal_support_iff, hV2]
    exact hx.1
  have h2 : v ∈ (restrictIdeal2 D U).support := Scheme.IdealSheafData.support_antitone hle h1
  rw [mem_restrict_ideal_support_iff, hV2] at h2
  exact h2

theorem center_not_subset_of_coord_not_mem {X : Scheme.{u}} {k : Type u}
    [Field k] [NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {m : ℕ} (c : EtaleCoordinateChart p U m) (Z D : X.IdealSheafData)
    (S : Finset (Fin m)) (j : Fin m) (hj : j ∉ S)
    (hDataZ : restrictIdeal2 Z U = c.coordinateIdeal S)
    (hD : restrictIdeal2 D U = c.coordinateIdeal {j})
    (x : ↥X) (hxU : x ∈ U) (hxSupport3 : x ∈ Z.support) :
    ¬ ((↑Z.support : Set ↥X) ∩ (U : Set ↥X) ⊆ (↑D.support : Set ↥X)) := by
  intro hsub
  obtain ⟨i, hi⟩ := exists_complement_index m S hj
  have hD' : restrictIdeal2 D U = c.coordinateIdeal {complementIndex2 m S i} := by
    rw [hi]; exact hD
  have hG : restrictIdeal2 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)
      = (c.coordinateSubschemeChart hU Z S hDataZ).coordinateIdeal {i} :=
    c.restrict_remaining_coordinate_ideal hU Z S hDataZ i D hD'
  have hRestrict : isEffectiveCartierIdeal (restrictIdeal2 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)) := by
    refine effective_cartier_of_local_coordinate
      (p := (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p)) _ ?_
    intro y
    refine ⟨⊤, trivial, m - S.card, (c.coordinateSubschemeChart hU Z S hDataZ).restrict5 ⊤,
      Or.inr ⟨i, ?_⟩⟩
    rw [hG]
    exact (c.coordinateSubschemeChart hU Z S hDataZ).restrict_coordinate_ideal2 ⊤ {i}
  have hForall : ∀ y : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme,
      y ∈ (restrictIdeal2 (D.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).support := by
    intro y
    rw [mem_restrict_ideal_support_iff]
    have hyU : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (U : Set ↥X) := y.2
    have hSupport : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑Z.support : Set ↥X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι Z]
      exact Set.mem_range_self _
    have hmem : Z.subschemeι ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈ (↑D.support : Set ↥X) :=
      hsub ⟨hSupport, hyU⟩
    have h2 : ((Z.subschemeι ⁻¹ᵁ U).ι y) ∈
        (↑(D.comap Z.subschemeι).support : Set ↥Z.subscheme) := by
      rw [support_comap_eq_preimage Z.subschemeι D]
      exact hmem
    exact h2
  obtain ⟨z, hz⟩ : ∃ z : ↥Z.subscheme, Z.subschemeι z = x := by
    have hxr : x ∈ Set.range (⇑Z.subschemeι) := by
      rw [Scheme.IdealSheafData.range_subschemeι Z]
      exact hxSupport3
    exact hxr
  have hZMem : z ∈ Z.subschemeι ⁻¹ᵁ U := by
    show Z.subschemeι z ∈ U
    rw [hz]
    exact hxU
  obtain ⟨y₀, -⟩ : ∃ y₀ : ↥(Z.subschemeι ⁻¹ᵁ U).toScheme, (Z.subschemeι ⁻¹ᵁ U).ι y₀ = z :=
    ⟨⟨z, hZMem⟩, rfl⟩
  exact hRestrict.component_not_subset_support
    (irreducibleComponent_mem_irreducibleComponents y₀) (fun w _ => hForall w)

theorem boundary_pullback_local_factorization : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ Z : T.scheme.IdealSheafData,
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structureMap2) →
      CenterHasNormalCrossings T.structureMap2 Z T.boundary →
      ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), isBlowup π Z →
      ∀ D ∈ T.boundary, ∀ x' : ↥X',
        ∃ (U' : X'.Opens) (ε : ℕ), x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
          (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
            ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆ (↑D.support : Set ↥T.scheme)) ∧
          (D.comap π).comap U'.ι =
            (strictTransformIdeal π Z D).comap U'.ι * ((exceptionalIdeal π Z).comap U'.ι) ^ ε := by
  intro T hV Z hZ4 hZ X' π hπ D hD x'
  have : AlgebraicGeometry.IsNoetherian T.scheme := hV.is_noetherian
  have : NoetherianSpace ↥T.scheme := inferInstance
  have : AlgebraicGeometry.IsNoetherian X' := noetherian_of_blowup hπ
  have : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  by_cases hx : π x' ∈ Z.support
  · obtain ⟨U, hxU, m, c, a, S, hS, hnone, hsome, hZU⟩ := hZ.exists_adapted_coordinates hx
    obtain ⟨i, hi, hAi⟩ := List.mem_iff_getElem.mp hD
    have hx'U : x' ∈ π ⁻¹ᵁ U := hxU
    obtain ⟨s, hs, B, hxDomain⟩ :
        ∃ (s : Fin m) (_ : s ∈ S) (B : CoordinateBlowupChart π c S s), x' ∈ B.domain := by
      obtain ⟨s, hs, hmem⟩ := exists_mem_coordinate_blowup_chart π c S hπ hZU x' hx'U
      exact ⟨s, hs, _, hmem⟩
    cases hai : a i with
    | none =>
      have hTop : restrictIdeal2 D U = ⊤ := by
        have h1 := hnone i hi hai
        rwa [hAi] at h1
      refine ⟨B.domain, 0, hxDomain, Or.inl rfl, ?_, ?_⟩
      · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
        obtain ⟨V, hxV, hVSpec4⟩ := hV'
        exact absurd (hVSpec4 ⟨hx, hxV⟩)
          (not_mem_support_of_restrict_ideal_eq_top D U _ hxU hTop)
      · show restrictIdeal2 (D.comap π) B.domain =
          restrictIdeal2 (strictTransformIdeal π Z D) B.domain *
            restrictIdeal2 (exceptionalIdeal π Z) B.domain ^ 0
        rw [B.restrict_comap_top D hTop, B.strict_transform_of_restrict_top Z D hTop,
          pow_zero, mul_one]
    | some t =>
      have hRestrictEq : restrictIdeal2 D U = c.coordinateIdeal {t} := by
        have h1 := hsome i hi t hai
        rwa [hAi] at h1
      by_cases htS : t ∈ S
      · by_cases hSomeEq3 : t = s
        · rw [hSomeEq3] at hRestrictEq
          have hLocalSupport2 : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              center_subset_divisor_of_coord_mem T.structureMap2 c Z D S s hs hZU hRestrictEq⟩
          refine ⟨B.domain, 1, hxDomain, Or.inr rfl, ⟨fun _ => hLocalSupport2, fun _ => rfl⟩, ?_⟩
          show restrictIdeal2 (D.comap π) B.domain =
            restrictIdeal2 (strictTransformIdeal π Z D) B.domain *
              restrictIdeal2 (exceptionalIdeal π Z) B.domain ^ 1
          rw [B.restrict_comap_coord_ideal_self D hRestrictEq,
            B.strict_transform_of_pivot Z D hs hZU hRestrictEq,
            B.restrict_exceptional_eq_coord_ideal Z hs hZU, pow_one,
            Scheme.IdealSheafData.top_mul]
        · have hLocalSupport2 : ∃ V : T.scheme.Opens, π x' ∈ V ∧
              ((↑Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)) ⊆
                (↑D.support : Set ↥T.scheme) :=
            ⟨U, hxU,
              center_subset_divisor_of_coord_mem T.structureMap2 c Z D S t htS hZU hRestrictEq⟩
          refine ⟨B.domain, 1, hxDomain, Or.inr rfl, ⟨fun _ => hLocalSupport2, fun _ => rfl⟩, ?_⟩
          show restrictIdeal2 (D.comap π) B.domain =
            restrictIdeal2 (strictTransformIdeal π Z D) B.domain *
              restrictIdeal2 (exceptionalIdeal π Z) B.domain ^ 1
          rw [B.restrict_comap_coord_ideal_mem_center D t htS hSomeEq3 hRestrictEq,
            B.strict_transform_of_mem_ne_pivot Z D hs hZU t htS hSomeEq3 hRestrictEq,
            B.restrict_exceptional_eq_coord_ideal Z hs hZU, pow_one]
      · refine ⟨B.domain, 0, hxDomain, Or.inl rfl, ?_, ?_⟩
        · refine ⟨fun h0 => absurd h0 (by omega), fun hV' => ?_⟩
          exfalso
          obtain ⟨V, hxV, hVSpec4⟩ := hV'
          obtain ⟨W, hxW, hWLe⟩ :
              ∃ W : T.scheme.affineOpens, π x' ∈ W.1 ∧ W.1 ≤ U ⊓ V := by
            apply Scheme.exists_affineOpen_mem_le
            exact (⟨hxU, hxV⟩ : π x' ∈ U ⊓ V)
          have hWU : W.1 ≤ U := hWLe.trans inf_le_left
          have hWV : W.1 ≤ V := hWLe.trans inf_le_right
          have hZW := restrict_coordinate_ideal_of_le hWU c Z S hZU
          have hRestr := restrict_coordinate_ideal_of_le hWU c D {t} hRestrictEq
          refine center_not_subset_of_coord_not_mem T.structureMap2 W.2
            (c.restrict2 hWU) Z D S t htS hZW hRestr (π x') hxW hx ?_
          intro w hw
          exact hVSpec4 ⟨hw.1, SetLike.coe_subset_coe.mpr hWV hw.2⟩
        · show restrictIdeal2 (D.comap π) B.domain =
            restrictIdeal2 (strictTransformIdeal π Z D) B.domain *
              restrictIdeal2 (exceptionalIdeal π Z) B.domain ^ 0
          rw [B.restrict_comap_coord_ideal_not_mem D t htS hRestrictEq,
            B.strict_transform_of_not_mem_center Z D hs hZU t htS hRestrictEq, pow_zero, mul_one]
  · obtain ⟨V, hxV, hV3⟩ := local_factorization_off_center π Z D x' hx
    refine ⟨V, 1, hxV, Or.inr rfl, ?_, hV3⟩
    refine ⟨fun _ => ⟨Z.support.compl, hx, ?_⟩, fun _ => rfl⟩
    intro y hy
    exact absurd hy.1 hy.2

end SchemeGeometry

end
