/- Reading edition
Given the band approximant hypothesis and stage data for a family indexed by a base set
times a layer range, produces constants and the transferred approximant with explicit
radius, error and modulus bounds.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.StageDataYieldsSetupAndTransfer
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

theorem exists_layered_stage_transfer (hH : BandApproximantExists) : ∃ (threshold3 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ₀ × Fin (r + 1) → WeightSystem)
      (D R o ν e U δ δ₁ Condition const2 em : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → sc.n = n → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    Θ ^ 25 ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → N' * D ≤ h * sc.T / 2 → (m : ℝ) ≤ n → 0 < η → η ≤ 1 / 10000 →
    (∀ α, (a α).withinBounds m 0 (topScaleIndex η)) → (∀ α, (b α).withinBounds r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    c * Real.log (h * sc.T) ≤ n → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    Real.exp (-(k₀ * η)) ≤ Θ → ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq → (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃ → eq * Real.log 2 ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → Condition = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T →
    0 ≤ e → e ≤ 1 / 2 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ const2 → const2 ≤ sc.T ^ (1 / 100 : ℝ) →
    SplitProfileComparisonData w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ Condition const2
      em →
    Nonempty (ProfileComparisonData w sc h η ((σ₀ × Fin (r + 1)) × Fin N') (2 ^ eq₂) q₃ (fun α => profileExcess (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, WeightSystem.wt (cappedProfile (a α) (1 / 2)) η m 0 (topScaleIndex η)) * (eq * Real.log 2)) +
        C * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * e + PrimePowerApproximation.lowDigitSum sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + PrimePowerApproximation.lowDigitSum sc 9)
      (δ₁ + PrimePowerApproximation.lowDigitSum sc 9) Condition (C * N' * (const2 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨threshold3, C, hC, hc⟩ := exists_stage_transfer_approximant hH
  refine ⟨threshold3, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc'⟩ := hc ce hce
  refine ⟨c, ?_⟩
  intro Θ B x w sc h η n m r σ₀ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ Condition const2 em
    hPairZeroOne hNondeg9 hLt03 hCoeffMem23 hLogXBound3 hLevel06 hConstBound5 hPowZeroLtThree hRpowNineTenthsLe hPowerLowerBound hTopLeftEqOne h12 h13 hErrorBound16 hPowLe2 hSixteenLe hNumericalBound hFinrankLarge hPow19 hSPowBound2
    h21 hPowTwentyTwo h23 hTwentyFour hPow25 hPow26 hPow27 hPowLePow hOneLeTPow10 hPowLe39 h31 h32 hPowUpper4 hThreeLtFour hCoeffLe5 hPowMono3 hMPowLower hThreeEight s
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) =
      Fintype.card ((σ₀ × Fin (r + 1)) × Fin N') := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hcard]
  exact hc' Θ B x w sc h η n m r (σ₀ × Fin (r + 1)) N' eq eq₂ q₃ k₀ a b D R o ν e U δ δ₁ Condition const2 em
    ⟨hPairZeroOne, hNondeg9, hLt03, hCoeffMem23, hLogXBound3, hLevel06, hConstBound5, hPowZeroLtThree, hRpowNineTenthsLe, hPowerLowerBound, hTopLeftEqOne, h12, h13, hErrorBound16, hPowLe2, hSixteenLe, hNumericalBound, hFinrankLarge, hPow19, hSPowBound2, h21, hPowTwentyTwo,
      ⟨(h23.some, 0)⟩, hTwentyFour, hPow25, hPow26, hPow27, hPowLePow, hOneLeTPow10, hPowLe39, h31, h32, hPowUpper4, hThreeLtFour, hCoeffLe5, hPowMono3, hMPowLower, hThreeEight⟩ s

end ZetaTheory.DefectVanishesOn.StageAssembly
