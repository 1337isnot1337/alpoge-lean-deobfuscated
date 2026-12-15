/- Reading edition
Combining the band hypothesis with the main approximation statement, yields constants and
an approximant for rescaled profile families with error terms decaying like an arbitrary
negative power of the large parameter.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.G.GoodFamilyStackApproximation
public import P.Zeta.L.LiftedFamilyEntropyBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem exists_scaled_profile_approximant (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧
    ∀ A : ℝ, ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (modulus5 : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ modulus5 →
    (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      (∃ ζ : ∀ α : σ₀ × Fin (r + 1), CellStableFamily w sc q' ((weightedBandProfile r (g α.1) α.2).toBoundedStep h η),
        (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) ∧
        ControlledApprox (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) (StructuralData.stack fun α => (ζ α).toStructuralData)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))))) ∧
      PrimePowerApproximation.UniformStackApproximation sc (fun α : σ₀ × Fin (r + 1) => (weightedBandProfile r (g α.1) α.2).toBoundedStep h η)
        (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨minCeN, hN⟩ := LiftedFamilyEntropy.exists_good_family_stack_approx hH hT
  obtain ⟨minCeA, hA⟩ := LiftedFamilyEntropy.lifted_band_family_entropy_bound hH hT
  refine ⟨max minCeN minCeA, fun ce hce => ?_⟩
  obtain ⟨constN, hN⟩ := hN ce (le_of_max_le_left hce)
  obtain ⟨CA, hA⟩ := hA ce (le_of_max_le_right hce)
  refine ⟨max (max constN CA) 1, le_max_right _ _, fun A => ?_⟩
  obtain ⟨cN, hN⟩ := hN (max (max constN CA) 1) ((le_max_left constN CA).trans (le_max_left _ _)) A
  obtain ⟨witnessA, hA⟩ := hA (max (max constN CA) 1) ((le_max_right constN CA).trans (le_max_left _ _)) A
  refine ⟨max cN witnessA, ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ h1 h2 h3 h4 h5 hHyp h7 hCond hAssump hPremise hSideCond h12 h13 hExtraCond hAuxCond hReq hSpec hAddCond hTailCond hPow20 h21 hPowTwentyTwo h23 hTwentyFour S
  exact ⟨hN (max cN witnessA) (le_max_left _ _) Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ h1 h2 h3 h4 h5 hHyp h7 hCond hAssump hPremise hSideCond h12 h13 hExtraCond hAuxCond hReq hSpec hAddCond hTailCond hPow20 h21 hPowTwentyTwo h23 hTwentyFour S,
    hA (max cN witnessA) (le_max_right _ _) Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ h1 h2 h3 h4 h5 hHyp h7 hCond hAssump hPremise hSideCond h12 h13 hExtraCond hAuxCond hReq hSpec hAddCond hTailCond hPow20 h21 hPowTwentyTwo h23 hTwentyFour S⟩

end ZetaTheory.DefectVanishesOn
