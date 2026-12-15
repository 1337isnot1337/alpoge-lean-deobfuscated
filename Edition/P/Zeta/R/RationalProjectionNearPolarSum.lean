/- Reading edition
Produces a rational point of explicit height bound that is δ-close to its fixed-set
projection and lies within a controlled distance of a polar sum approximated by two
rational points.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization
public import P.ZeroEstimates.E.EquivariantRoundedAverages
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.B.BoxMidpointGramIdentities

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit

theorem exists_rat_projection_near_polar_sum (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {y z y1 zPrime2 : w.W.M.F} {R₁ R₂ B₁ B₂ ε₁ ε₂ δ : ℝ}
    (hy : w.IsRat y R₁ B₁) (hz : w.IsRat z R₂ B₂) (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hN : InFixedPolar (y1 ⊞₂ zPrime2))
    (hd₁ : dist y y1 ≤ ε₁) (hd₂ : dist z zPrime2 ≤ ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ u : w.W.M.F, w.IsRat u (w.supportedSet * (R₁ + R₂ + 1))
        (B₁ + B₂ + 2 * w.supportedSet * (R₁ + R₂ + 1) * Real.log (2 * (R₁ + R₂ + 1) / δ)) ∧
      norm2 (fixedProj u) ≤ δ ∧ dist u (y1 ⊞₂ zPrime2) ≤ 4 * (w.supportedSet + 1) * (ε₁ + ε₂ + 5 * δ) := by
  classical
  have hm := ZeroEstimates.Field.Discretization.mass_eq_one w.toExt
  have hRadiusSumNonneg : 0 ≤ R₁ + R₂ := by linarith
  set R : ℝ := R₁ + R₂ with hRDef
  have hRPos : 0 < R := by linarith
  have hq : 0 ≤ 4 * δ / R := by positivity
  have hc0 : 0 ≤ 1 - 4 * δ / R := by
    rw [sub_nonneg, div_le_one hRPos]; linarith
  set c : ℝ≥0 := ⟨1 - 4 * δ / R, hc0⟩ with hcEq
  have hCoeC : (c : ℝ) = 1 - 4 * δ / R := rfl
  have hc1 : (c : ℝ) ≤ 1 := by rw [hCoeC]; linarith
  have hcR : (c : ℝ) * R₁ + c * R₂ = R - 4 * δ := by
    rw [← mul_add, hCoeC, ← hRDef]; field_simp
  have hB₁ : 0 ≤ B₁ := (ZeroEstimates.Field.Ext.height_nonneg30 w.toExt hy.fin).trans hy.ht
  have hB₂ : 0 ≤ B₂ := (ZeroEstimates.Field.Ext.height_nonneg30 w.toExt hz.fin).trans hz.ht
  have habs : |(c : ℝ) - ((1 : ℝ≥0) : ℝ)| = 4 * δ / R := by
    rw [hCoeC, NNReal.coe_one, show 1 - 4 * δ / R - 1 = -(4 * δ / R) by ring, abs_neg, abs_of_nonneg hq]
  have hdy : dist (c • y) y ≤ 4 * δ / R * R₁ := by
    have e := MetricCone.dist_scale c 1 y
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist y 0 ≤ R₁ := (hy.range.norm_le_of_boundedBy hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hDistSmulZ : dist (c • z) z ≤ 4 * δ / R * R₂ := by
    have e := MetricCone.dist_scale c 1 z
    rw [one_smul] at e
    rw [e, habs]
    have hn : dist z 0 ≤ R₂ := (hz.range.norm_le_of_boundedBy hm).1
    exact mul_le_mul_of_nonneg_left hn hq
  have hsum : 4 * δ / R * R₁ + 4 * δ / R * R₂ = 4 * δ := by
    rw [← mul_add, ← hRDef]; field_simp
  have hy₁ := hy.smul c
  have hz₁ := hz.smul c
  have hCRoneLeRone : (c : ℝ) * R₁ ≤ R₁ := mul_le_of_le_one_left (by linarith) hc1
  have hCRtwoLeRtwo : (c : ℝ) * R₂ ≤ R₂ := mul_le_of_le_one_left (by linarith) hc1
  have hS1 : (c : ℝ) * R₁ + 2 * δ ≤ R + 1 := by linarith
  have hS2 : (c : ℝ) * R₂ + 2 * δ ≤ R + 1 := by linarith
  obtain ⟨y', z', f, h1, h2, h3, h4, h5, -⟩ :=
    ZeroEstimates.Field.LocalExpansionData.exists_approximants_reduction_bounds w.toLocalExpansionData w.growthBound4.box hy₁ hz₁ hδ hS1 hS2
  set x : w.W.M.F := y' ⊞₂ z' with hxDef
  have hYPrimeMomentBound : |y'.mean2| ≤ 2 * δ := by
    have e := AuxiliaryTheory.Filtration2.abs_degree_sub_le_dist hm y' (c • y)
    rw [AuxiliaryTheory.Filtration2.degree_smul, hy.mean, mul_zero, sub_zero] at e
    exact e.trans h1
  have hZPrimeMomentBound : |z'.mean2| ≤ 2 * δ := by
    have e := AuxiliaryTheory.Filtration2.abs_degree_sub_le_dist hm z' (c • z)
    rw [AuxiliaryTheory.Filtration2.degree_smul, hz.mean, mul_zero, sub_zero] at e
    exact e.trans h2
  have hXMomentBound : |x.mean2| ≤ 4 * δ := by
    rw [hxDef, AuxiliaryTheory.Filtration2.degree_box]
    exact (abs_add_le _ _).trans (by linarith)
  have hu := ZeroEstimates.Field.Ext.IsRat.center2 h3 h4
  have hScaledBSumLe : (c : ℝ) * B₁ + c * B₂ ≤ B₁ + B₂ := by
    have := mul_le_of_le_one_left hB₁ hc1
    have := mul_le_of_le_one_left hB₂ hc1
    linarith
  have hu' : w.IsRat x.center2 (R + 1) (B₁ + B₂ + w.supportedSet * (R + 1) * Real.log (2 * (R + 1) / δ)) :=
    hu.mono (by linarith) (h5.trans (by linarith))
  have hDistCenter : dist x.center2 x ≤ 4 * δ := by
    have e := AuxiliaryTheory.Filtration2.dist_sq_eq_truncation_add_degree hm x.center2 x
    rw [AuxiliaryTheory.Filtration2.truncation_idempotent hm, dist_self, AuxiliaryTheory.Filtration2.degree_truncation hm] at e
    have hsq : dist x.center2 x ^ 2 ≤ (4 * δ) ^ 2 := by
      rw [e]
      have := abs_le.mp hXMomentBound
      nlinarith
    nlinarith [dist_nonneg (x := x.center2) (y := x)]
  have hdx : dist x (y1 ⊞₂ zPrime2) ≤ ε₁ + ε₂ + 8 * δ := by
    have hb := AuxiliaryTheory.MetricCone.MetricCone2.dist_box_eq_of_compatible y' z' y1 zPrime2
    have t1 := dist_triangle y' (c • y) y1
    have t2 := dist_triangle (c • y) y y1
    have hTriangleViaSmulZ := dist_triangle z' (c • z) zPrime2
    have hTriangleViaZ := dist_triangle (c • z) z zPrime2
    linarith
  have hε' : dist x.center2 (y1 ⊞₂ zPrime2) ≤ ε₁ + ε₂ + 12 * δ :=
    (dist_triangle _ x _).trans (by linarith)
  obtain ⟨u, hUSpec, hud, hUBound⟩ :=
    ZeroEstimates.Field.Quantitative2.RoundedAverage.exists_rat_small_fixed_proj w hN ⟨x.center2, hu', hε'⟩ (by linarith) hδ (by linarith)
  refine ⟨u, hUSpec.mono le_rfl (le_of_eq (by ring)), hUBound, hud.trans ?_⟩
  have hOneLeCardBoundSucc : (1 : ℝ) ≤ w.supportedSet + 1 := by linarith [w.growthBound4.hundred]
  have hε₁ : 0 ≤ ε₁ := (dist_nonneg).trans hd₁
  have hε₂ : 0 ≤ ε₂ := (dist_nonneg).trans hd₂
  have k := mul_le_mul_of_nonneg_right hOneLeCardBoundSucc (show 0 ≤ 3 * ε₁ + 3 * ε₂ + 8 * δ by linarith)
  nlinarith

end OutputSplit

end ZetaTheory
