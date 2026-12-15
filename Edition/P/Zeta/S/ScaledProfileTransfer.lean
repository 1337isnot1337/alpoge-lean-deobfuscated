/- Reading edition
Proves that scaling profiles by κ yields a transfer state whose output is the scaled input
and whose valuation domination error becomes κδ plus a small correction.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.ScalingSharedIntervalExpansions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IntegralDifferentialLift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem scaled_profile_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (κ : ℝ≥0),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → κ * R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → κ * D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → 1 ≤ Fintype.card σ → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ κ → κ ≤ 100 → (∀ α j k, κ * P α j k ≤ 1) →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (scaleWeights2 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + deltaR) (κ * o + deltaR)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  obtain ⟨c, hc⟩ := ZetaTheory.WeightedStepFiberCompatibility.scale_transfer
  refine ⟨c, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR κ hT he hSup hP hInput hz hCoordinateHeight hcard hr hR hCardCast
    hD hq hlo hUBound11 hCardPos6 hU h1 hConstLeHundredPow hPrime17 s
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hBase3
  have hS : (100 : ℝ) ≤ S := hr.hHundredLe7
  have hOneLeKappa : (1 : ℝ) ≤ κ := by exact_mod_cast h1
  have hKappaLeHundred : (κ : ℝ) ≤ 100 := by exact_mod_cast hConstLeHundredPow
  have hR' : R ≤ S₁ / 2 := by
    rcases le_or_gt 0 R with h0 | h0
    · nlinarith
    · linarith
  have hD' : D ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with h0 | h0
    · nlinarith
    · have : (0 : ℝ) ≤ S / 10 ^ 10 := by positivity
      linarith
  have hScaledP : ∀ α, (scaleWeights2 κ P α).withinBounds m k₀ k₁ := by
    intro α
    obtain ⟨hFirst, h2', hTLe, hFourth⟩ := hP α
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k a b hab
      show κ * P α b k ≤ κ * P α a k
      exact mul_le_mul_of_nonneg_left (hFirst k hab) (by positivity)
    · intro j k
      exact hPrime17 α j k
    · intro j k hj
      show κ * P α j k = 0
      rw [hTLe j k hj, mul_zero]
    · intro j k hNe
      refine hFourth j k fun h0 => hNe ?_
      show κ * P α j k = 0
      rw [h0, mul_zero]
  have hKappaLeSOne : (κ : ℝ) ≤ S₁ := by linarith
  have hKappaLeT : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hPowHundredth : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have hle := Real.rpow_le_rpow (by positivity) hT.1 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    rw [hPowHundredth] at hle
    have hHundredOneLeTenPow : (101 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  exact hc κ hT he hSup hP hInput hz hCoordinateHeight hcard hr hR' hCardCast hD' hq hlo hUBound11 hU hScaledP hKappaLeSOne hKappaLeT hCardPos6 s

end ZetaTheory.SieveParams.IntegralDifferentialLift
