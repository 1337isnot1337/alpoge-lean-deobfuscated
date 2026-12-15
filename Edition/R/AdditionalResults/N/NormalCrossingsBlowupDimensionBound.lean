/- Reading edition
Combines stalk dimension estimates on Jacobian charts with invariance away from the center
to bound the dimension of a normal crossings blowup.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CoordinateBlowupChartCovers
import R.AdditionalResults.B.BlowupRestrictionToClosedSubschemes
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.K.KrullDimensionOfEtaleCharts
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

theorem stalk_dim_eq_of_open_immersion {Y W : Scheme.{u}} (g : Y ⟶ W)
    [AlgebraicGeometry.IsOpenImmersion g] (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) = ringKrullDim (W.presheaf.stalk (g.base y)) := by
  have : IsIso (g.stalkMap y) := inferInstance
  have e : (W.presheaf.stalk (g.base y)) ≅ (Y.presheaf.stalk y) := asIso (g.stalkMap y)
  exact (ringKrullDim_eq_of_ringEquiv e.commRingCatIsoToRingEquiv).symm

theorem stalk_noetherian_of_open_immersion {Y W : Scheme.{u}} (g : Y ⟶ W)
    [AlgebraicGeometry.IsOpenImmersion g] (y : Y)
    [IsNoetherianRing (W.presheaf.stalk (g.base y))] :
    IsNoetherianRing (Y.presheaf.stalk y) := by
  have hiso : IsIso (g.stalkMap y) := inferInstance
  exact isNoetherianRing_of_ringEquiv _
    (CategoryTheory.asIso (g.stalkMap y)).commRingCatIsoToRingEquiv

theorem stalk_dim_le_chart_dimension {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian Y]
    {U : Y.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (y : Y) (hy : y ∈ U) :
    ringKrullDim (Y.presheaf.stalk y) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have := c.etale2
  have hbase : U.ι.base (⟨y, hy⟩ : ↥U) = y := rfl
  have h0 : IsNoetherianRing (Y.presheaf.stalk (U.ι.base (⟨y, hy⟩ : ↥U))) := by
    rw [hbase]
    exact inferInstance
  have h1 : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨y, hy⟩ : ↥U)) :=
    stalk_noetherian_of_open_immersion U.ι (⟨y, hy⟩ : ↥U)
  have h2 := etale_affineSpace_stalk_krullDim_le c.map (⟨y, hy⟩ : ↥U)
  have h3 := stalk_dim_eq_of_open_immersion U.ι (⟨y, hy⟩ : ↥U)
  rw [hbase] at h3
  rw [← h3]
  exact h2

theorem chart_dimension_le_krull_dim {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (hU : (U : Set X).Nonempty) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X := by
  have : AlgebraicGeometry.Etale c.map := c.etale2
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨x0, hx0⟩ := hU
  obtain ⟨V, hVAffine, hxv, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := U.toScheme) (x := ⟨x0, hx0⟩) (U := ⊤) trivial
  obtain ⟨y, hy⟩ := affineOpen_exists_closed_point V hVAffine ⟨_, hxv⟩
  have he1 : AlgebraicGeometry.Etale (Scheme.Opens.ι V) := inferInstance
  have hEtaleComp : AlgebraicGeometry.Etale (V.ι ≫ c.map) := inferInstance
  have : IsNoetherianRing (X.presheaf.stalk ((V.ι ≫ U.ι).base y)) := inferInstance
  have : IsNoetherianRing (V.toScheme.presheaf.stalk y) :=
    stalk_noetherian_of_open_immersion (V.ι ≫ U.ι) y
  calc ((m : ℕ∞) : WithBot ℕ∞)
      = ringKrullDim (V.toScheme.presheaf.stalk y) :=
        (etale_affineSpace_closedPoint_stalk_dim (V.ι ≫ c.map) y hy).symm
    _ = ringKrullDim (X.presheaf.stalk ((V.ι ≫ U.ι).base y)) :=
        stalk_dim_eq_of_open_immersion (V.ι ≫ U.ι) y
    _ ≤ topologicalKrullDim ↥X :=
        stalk_krullDim_le_topKrullDim X ((V.ι ≫ U.ι).base y)

theorem blowup_stalk_dim_eq_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z : X.IdealSheafData) (hπ : isBlowup π Z) (x₁ : X₁) (hx₁ : π.base x₁ ∉ Z.support) :
    ringKrullDim (X₁.presheaf.stalk x₁) = ringKrullDim (X.presheaf.stalk (π.base x₁)) := by
  obtain ⟨W, hWCompl⟩ : ∃ W : X.Opens, (W : Set X) = (Z.support : Set X)ᶜ :=
    ⟨⟨(Z.support : Set X)ᶜ, Z.support.2.isOpen_compl⟩, rfl⟩
  have hW : ∀ x : X, x ∈ W → x ∉ Z.support := by
    intro x hxm
    have h2 : x ∈ (W : Set X) := hxm
    rw [hWCompl] at h2
    exact h2
  have hxW : π.base x₁ ∈ W := by
    have h2 : π.base x₁ ∈ (Z.support : Set X)ᶜ := hx₁
    rw [← hWCompl] at h2
    exact h2
  have hx : x₁ ∈ π ⁻¹ᵁ W := hxW
  have hiso : IsIso (π ∣_ W) := blowup_restrict_iso_off_center hπ W hW
  have hOpenImm : AlgebraicGeometry.IsOpenImmersion (π ∣_ W) := inferInstance
  have e1 := stalk_dim_eq_of_open_immersion (Scheme.Opens.ι (π ⁻¹ᵁ W))
    (⟨x₁, hx⟩ : ↥(π ⁻¹ᵁ W))
  have e2 := stalk_dim_eq_of_open_immersion ((π ∣_ W) ≫ Scheme.Opens.ι W)
    (⟨x₁, hx⟩ : ↥(π ⁻¹ᵁ W))
  rw [morphismRestrict_ι] at e2
  exact e1.symm.trans e2

theorem blowup_krull_dim_le {k : Type u} [Field k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hNormalCrossings4 : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) :
    topologicalKrullDim ↥X₁ ≤ topologicalKrullDim ↥X := by
  have hLocNoeth : AlgebraicGeometry.IsLocallyNoetherian X :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian p
  have hNoetherian4 : AlgebraicGeometry.IsLocallyNoetherian X₁ :=
    locally_noetherian_of_blowup π Z hπ
  refine topKrullDim_le_of_stalks X₁ _ ?_
  intro x₁
  by_cases hx : π.base x₁ ∈ Z.support
  · obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := hNormalCrossings4.exists_adapted_coordinates hx
    have hxU : x₁ ∈ π ⁻¹ᵁ U := hU
    obtain ⟨s, hs, hmem⟩ := exists_mem_coordinate_blowup_chart π c S hπ h4 x₁ hxU
    have hle := stalk_dim_le_chart_dimension (π ≫ p)
      (coordinateBlowupChart π c S hπ h4 s hs).chart2 x₁ hmem
    refine hle.trans ?_
    exact chart_dimension_le_krull_dim p c ⟨π.base x₁, hU⟩
  · rw [blowup_stalk_dim_eq_off_center π Z hπ x₁ hx]
    exact stalk_krullDim_le_topKrullDim X (π.base x₁)

private theorem krull_dim_to_nat_le_of_finite {a b : WithBot ℕ∞} (hab : a ≤ b) (hb : b < ⊤) :
    krullDimToNat a ≤ krullDimToNat b := by
  revert hab hb
  induction a using WithBot.recBotCoe with
  | bot =>
      intro _ _
      rw [krullDimToNat_bot]
      exact Nat.zero_le _
  | coe x =>
      induction b using WithBot.recBotCoe with
      | bot =>
          intro hab _
          exact absurd (le_bot_iff.mp hab) (by simp)
      | coe y =>
          intro hab hb
          have hy : y ≠ ⊤ := fun h => hb.ne (by simp [h])
          obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hy
          have hxy : x ≤ ((n : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hab
          have hx : x ≠ ⊤ := by
            intro h
            rw [h, top_le_iff] at hxy
            exact absurd hxy (by simp)
          obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hx
          have hmn : m ≤ n := by exact_mod_cast hxy
          rw [krullDimToNat_coe, krullDimToNat_coe]
          have h1 : ((m : ℕ) : ℕ∞).toNat = m := by simp
          have h2 : ((n : ℕ) : ℕ∞).toNat = n := by simp
          omega

theorem blowup_scheme_dim_nat_le {k : Type u} [Field k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (E : List X.IdealSheafData)
    (hNormalCrossings4 : CenterHasNormalCrossings p Z E) (hπ : isBlowup π Z) :
    schemeDimNat X₁ ≤ schemeDimNat X := by
  have h1 : topologicalKrullDim ↥X₁ ≤ topologicalKrullDim ↥X :=
    blowup_krull_dim_le p π Z E hNormalCrossings4 hπ
  have h2 : topologicalKrullDim ↥X < ⊤ :=
    scheme_dim_lt_top_of_finiteType p inferInstance inferInstance
  simp only [schemeDimNat_eq]
  exact krull_dim_to_nat_le_of_finite h1 h2

end SchemeGeometry
