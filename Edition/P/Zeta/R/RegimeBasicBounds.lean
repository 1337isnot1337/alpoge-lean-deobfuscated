/- Reading edition
Records basic consequences of the regime hypotheses for good primes, including positivity
of scaled heights, window admissibility, degree bounds below p, and a scaled error bound.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.P.PrimeAdmissibilityBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile.RegimeBounds

open ZeroEstimates AuxiliaryTheory ZetaTheory.SieveParams

theorem exists_exponent_prime_uniform_bounds : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      2 ≤ h * Real.exp (k₀ * η) ∧ 3 * scaledHeight2 h ≤ ((P : ℕ) : ℝ) * (h * Real.exp (k₀ * η)) ∧
        (∀ μ ∈ shellInterval h η k₀, μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ)) ∧ segmentDegree β r < (P : ℕ) ∧
        (((((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n)) ≤
          PrimePowerApproximation.lowDigitSum sc 1 := by
  obtain ⟨c, hc⟩ := ZetaTheory.SieveParams.RampTable.exists_prime_admissibility_bounds
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc hN hR P hP
  obtain ⟨hr, ha, h2, hConeMeasurable, productConfig, -, hSumLe⟩ := hc hN hR P hP
  have hh : 0 < h := hN.h_pos
  have hPNonneg : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hCountPos : 0 < shiftedLevelCount β r := by
    have := hN.one_le_r
    unfold shiftedLevelCount
    omega
  have hρ : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by exact_mod_cast hCountPos
  have hAuxPos : 0 < scaledHeight2 h := by
    unfold scaledHeight2
    positivity
  refine ⟨h2, ?_, ?_, hr, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 hPNonneg]
  · intro μ hμ
    exact hConeMeasurable μ hμ.1 (by linarith [hμ.2, mul_le_mul_of_nonneg_left productConfig hh.le])
  · have ht : ((segmentScale h β r : ℝ≥0) : ℝ) = scaledHeight2 h * shiftedLevelCount β r := by
      unfold segmentScale
      exact Real.coe_toNNReal _ (by positivity)
    have hcoe : (((((3 : ℕ) : ℝ≥0) * segmentScale h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (scaledHeight2 h * shiftedLevelCount β r))⁻¹ := by
      rw [NNReal.coe_inv, NNReal.coe_mul, ht]
      push_cast
      ring
    rw [hcoe]
    have hs : 0 ≤ √(LayerDecomposition.logPrimeErrorBound (P : ℕ) (segmentDegree β r) sc.n) := Real.sqrt_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card (GridParameters Φ β r) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < 3 * (scaledHeight2 h * shiftedLevelCount β r) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [mul_nonneg hcard hs]

end ZetaTheory.SieveParams.averagedWeightProfile.RegimeBounds
