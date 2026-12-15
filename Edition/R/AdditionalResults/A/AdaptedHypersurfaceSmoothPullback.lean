/- Reading edition
Shows that adapted hypersurfaces are smooth effective Cartier divisors and derives their
smooth pullback property from preservation of such divisors.
-/

import Mathlib
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothCartierDivisorCoordinateCharts
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.M.MarkedBlowupBoundaryPropagation
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def SmoothCartierDivisorPullback : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P Y : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (D : P.IdealSheafData), IsSmoothEffectiveCartierDivisor p D → IsSmoothEffectiveCartierDivisor (g ≫ p) (D.comap g)

private theorem restrict_comap_eq_comap_restrict3 {P Y : Scheme.{u}} (g : Y ⟶ P)
    (I : P.IdealSheafData) {U : P.Opens} {V : Y.Opens} {f : V.toScheme ⟶ U.toScheme}
    (hf : f ≫ U.ι = V.ι ≫ g) :
    restrictIdeal2 (I.comap g) V = (restrictIdeal2 I U).comap f := by
  rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, hf]

private theorem restrict_comap_mono_of_preimage {P Y : Scheme.{u}} (g : Y ⟶ P)
    {I J : P.IdealSheafData} {U : P.Opens}
    (hle : restrictIdeal2 I U ≤ restrictIdeal2 J U) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    restrictIdeal2 (I.comap g) V ≤ restrictIdeal2 (J.comap g) V := by
  have hf : (Y.homOfLE hV ≫ (g ∣_ U)) ≫ U.ι = V.ι ≫ g := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, Scheme.homOfLE_ι]
  rw [restrict_comap_eq_comap_restrict3 g I hf,
    restrict_comap_eq_comap_restrict3 g J hf]
  exact Scheme.IdealSheafData.comap_mono _ hle

theorem IsAdaptedHypersurface.is_smooth_effective_cartier_divisor {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : IsAdaptedHypersurface k p A μ H) :
    IsSmoothEffectiveCartierDivisor p H := by
  refine smooth_cartier_of_local_coordinate H ?_
  intro x
  obtain ⟨U, hU, hxU, hLocalCases⟩ := h x
  rcases hLocalCases with ⟨-, htop⟩ | ⟨n, c, j, hLocalEq8, -⟩
  · obtain ⟨U', m, hUAffine, hxMem, -, ⟨c'⟩⟩ := exists_affine_jacobian_chart_inside p x U hxU
    exact ⟨U', hUAffine, m, c', Or.inl (restrict_ideal_top_of_le H hxMem htop)⟩
  · exact ⟨U, hxU, n, c, Or.inr ⟨j, hLocalEq8⟩⟩

theorem IsAdaptedHypersurface.smooth_pullback_of_local_coordinates {k : Type u} [Field k] [CharZero k]
    {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)] {A : P.IdealSheafData} {μ : ℕ}
    {H : P.IdealSheafData} (h : IsAdaptedHypersurface k p A μ H) (hμ : 1 ≤ μ)
    (hChartExists3 : ∀ y : Y, y ∈ (H.comap g).support →
      ∃ (V : Y.Opens) (n : ℕ) (c : EtaleCoordinateChart (g ≫ p) V n) (j : Fin n),
        y ∈ V ∧ restrictIdeal2 (H.comap g) V = c.coordinateIdeal {j}) :
    IsAdaptedHypersurface k (g ≫ p) (A.comap g) μ (H.comap g) := by
  intro y
  by_cases hy : y ∈ (H.comap g).support
  · obtain ⟨V, n, c, j, hyV, hDSpec⟩ := hChartExists3 y hy
    have hx : g.base y ∈ H.support := (Scheme.IdealSheafData.mem_support_comap_iff ..).mp hy
    obtain ⟨U, hU, hxU, hLocalCases⟩ := h (g.base y)
    have hle : restrictIdeal2 H U ≤ restrictIdeal2 (penultimateIdeal k p A μ) U := by
      rcases hLocalCases with ⟨-, htop⟩ | ⟨n₀, c₀, j₀, hLocalEq8, hPenultEq⟩
      · exact absurd hx (not_mem_support_of_restrict_top2 H U htop _ hxU)
      · rw [hLocalEq8]
        exact hPenultEq
    have hyMem : y ∈ (V ⊓ g ⁻¹ᵁ U : Y.Opens) := ⟨hyV, hxU⟩
    obtain ⟨V', hAffine, hyMemChart, hVPrimeLe⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens hyMem
    have hVSub : V' ≤ V := le_trans hVPrimeLe inf_le_left
    have hOmegaSub : V' ≤ g ⁻¹ᵁ U := le_trans hVPrimeLe inf_le_right
    have heq : restrictIdeal2 (H.comap g) V' = (c.restrict2 hVSub).coordinateIdeal {j} :=
      restrict_coordinate_ideal_of_le hVSub c (H.comap g) {j} hDSpec
    refine ⟨V', hAffine, hyMemChart, Or.inr ⟨n, c.restrict2 hVSub, j, heq, ?_⟩⟩
    have hgoal : (c.restrict2 hVSub).coordinateIdeal {j} ≤
        restrictIdeal2 (penultimateIdeal k (g ≫ p) (A.comap g) μ) V' := by
      rw [← heq, penultimate_ideal_smooth_pullback k p g A μ]
      exact restrict_comap_mono_of_preimage g hle V' hOmegaSub
    exact hgoal
  · have hOpenCompl : IsOpen (((H.comap g).support : Set ↥Y)ᶜ) :=
      (H.comap g).support.2.isOpen_compl
    obtain ⟨V, hVAffine, hyV, hVW⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
        (show y ∈ (⟨((H.comap g).support : Set ↥Y)ᶜ, hOpenCompl⟩ : Y.Opens) from hy)
    refine ⟨V, hVAffine, hyV, Or.inl ⟨?_, ?_⟩⟩
    · rw [Set.disjoint_left]
      intro z hz hzV
      have hz2 := hz
      rw [order_locus_comap_smooth k p g A μ] at hz2
      have hz3 : g.base z ∈ H.support := h.order_locus_subset_support hμ hz2
      have hzMem : z ∈ (H.comap g).support := (Scheme.IdealSheafData.mem_support_comap_iff ..).mpr hz3
      exact (hVW hzV) hzMem
    · refine (SchemeGeometry.restrict_ideal_eq_top_iff _ _).mpr ?_
      intro z hzV
      exact hVW hzV

theorem IsAdaptedHypersurface.smooth_pullback_of_cartier_pullback {k : Type u} [Field k]
    [CharZero k] {P Y : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p] (g : Y ⟶ P)
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    {A : P.IdealSheafData} {μ : ℕ} {H : P.IdealSheafData}
    (hIdx8 : SmoothCartierDivisorPullback.{u})
    (hH : IsSmoothEffectiveCartierDivisor p H)
    (h : IsAdaptedHypersurface k p A μ H) (hμ : 1 ≤ μ) :
    IsAdaptedHypersurface k (g ≫ p) (A.comap g) μ (H.comap g) := by
  refine IsAdaptedHypersurface.smooth_pullback_of_local_coordinates g h hμ ?_
  intro y hy
  obtain ⟨V, m, c, j, hyV, heq⟩ :=
    exists_chart_smooth_cartier_divisor (g ≫ p) (H.comap g)
      (hIdx8 k P Y p g H hH) y hy
  exact ⟨V, m, c, j, hyV, heq⟩

theorem coordinate_pullback_of_cartier
    (hIdx8 : SmoothCartierDivisorPullback.{u}) : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u} := by
  intro k hk hkSpec P p hpSpec hfp Y g hsg hfg A μ hμ H hH
  exact IsAdaptedHypersurface.smooth_pullback_of_cartier_pullback g hIdx8
    (IsAdaptedHypersurface.is_smooth_effective_cartier_divisor hH) hH hμ

end SchemeGeometry

end
