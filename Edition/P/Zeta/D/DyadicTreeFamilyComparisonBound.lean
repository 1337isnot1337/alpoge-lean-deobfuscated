/- Reading edition
Proves a comparison inequality under add-lift modulus 2^e for the combined tree family
given admissible local data, a band-approximant hypothesis, and a larger auxiliary modulus
q.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.A.ActiveBandIndicesAndStepIdentity
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.T.TruncatedTableComparison
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.L.LiftedBoxComparisonAtScale
public import P.Zeta.L.LiftedBoxFilteredProperty
public import P.Zeta.B.BoundedInjectiveFilterProperty
public import P.Zeta.E.ErrorBudgetFiveToSix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.FullBandAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3 ZetaTheory.DefectVanishesOn

theorem le_dyadic_tree_family (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ degree11 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c : ℕ,
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, ZeroEstimates.crossEnergy sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.VanishingWeights sc q (a φ),
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet degree11 𝓔 N →
      (N : ℝ) * (degree11 : ℝ) ^ m * ((κ : ℝ) * m) ^ degree11 * sc.T ^ 4 ≤ 2 ^ e →
      Le (addLiftMod 𝓔 N (2 ^ e)) (combineNodes (twoFifths h) (κ * ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊) fun v =>
          GradedFlag.pushNodeFamily (fun _ : CoordIndex2 κ m => 2 ^ e) v 0 (GradedFlag.weightedStackFamily (Q := fun _ : CoordIndex2 κ m => q) 0 fun α => J₀ α.1))
        (simplexFamily (w := w) 𝓔 N (twoFifths h) R) (PrimePowerApproximation.lowDigitSum sc 6) := by
  obtain ⟨ceA, hA⟩ := LiftedBox.branchSpace_le_of_first_row_proportional hH
  obtain ⟨ceB, hB⟩ := LiftedBox.lifted_family_filtered hH
  obtain ⟨ceF, hF⟩ := LiftedBox.filtered_of_bounded_injective hH
  refine ⟨max ceA (max ceB ceF), fun ce hce degree11 => ?_⟩
  obtain ⟨CA, hA⟩ := hA ce (le_trans (le_max_left _ _) hce) degree11
  obtain ⟨witnessB2, hB⟩ := hB ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce) degree11
  obtain ⟨witnessF, hF⟩ := hF ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce) degree11
  refine ⟨max CA (max witnessB2 witnessF), fun C hC => ?_⟩
  obtain ⟨witnessA, hA⟩ := hA C (le_trans (le_max_left _ _) hC)
  obtain ⟨witnessB, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC)
  obtain ⟨cF, hF⟩ := hF C (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC)
  refine ⟨max 2 (max witnessA (max witnessB cF)), ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS e q _ he heBound hq hq' a ha J₀ 𝓔 hE hN
  have hCombinedLe : witnessA ≤ max 2 (max witnessA (max witnessB cF)) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRelLe : witnessB ≤ max 2 (max witnessA (max witnessB cF)) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hcF : cF ≤ max 2 (max witnessA (max witnessB cF)) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hTwoLe : 2 ≤ max 2 (max witnessA (max witnessB cF)) := le_max_left _ _
  have hABound := fun v hWitness => hA _ hCombinedLe B x w sc h η ε Θ m κ kl logTwoSteps N R hS e q he heBound hq hq' a ha J₀ 𝓔 hE hN v hWitness
  have hBBound := fun v hWitness => hB _ hRelLe B x w sc h η ε Θ m κ kl logTwoSteps N R hS e q he heBound hq hq' a ha J₀ 𝓔 hE hN v hWitness
  have hForallV := fun v hWitness => hF _ hcF B x w sc h η ε Θ m κ kl logTwoSteps N R hS e q he heBound hq hq' a ha J₀ 𝓔 hE hN v hWitness
  have hValueCases : ∀ i : Fin 3, nodeChoices i = some (-1) ∨ nodeChoices i = some (-2) ∨ nodeChoices i = none := by
    intro i
    fin_cases i <;> simp [nodeChoices]
  have hHPos : 0 < h := hS.hh
  have hϖ : 0 < twoFifths h := Real.toNNReal_pos.mpr (by positivity)
  have hTripleSpec : admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have hHundredLeT : (100 : ℝ) ≤ sc.T :=
    le_trans (by calc (100 : ℝ) = 10 ^ 2 := by norm_num
                    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hS.prime_power_scale_of_bounds.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hHundredLeT
  have hTNonneg : (0 : ℝ) ≤ sc.T := le_trans zero_le_one hOneLeT
  have hTSqLeH : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ hOneLeT hTwoLe) hS.scale9.hPowLeH
  have hbase : ((twoFifths h : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have hTLeBase : sc.T ≤ ((twoFifths h : ℝ≥0) : ℝ) := by
    rw [hbase]
    nlinarith [mul_le_mul_of_nonneg_left hHundredLeT hTNonneg]
  have hnum := LiftedBox.error_budget_five_to_six sc hS.prime_power_scale_of_bounds _ hTLeBase
  unfold simplexFamily combineNodes
  refine ZetaTheory.TransferCertificate.le_mono_error2 (ZetaTheory.TransferCertificate.le_smul (ZetaTheory.TransferCertificate.saturated_le_of_le three_injective hTripleSpec (by norm_num) hϖ
    (fun i => hABound (nodeChoices i) (hValueCases i)) (fun i => hBBound (nodeChoices i) (hValueCases i))
    (fun i => hForallV (nodeChoices i) (hValueCases i))) 3) ?_
  push_cast
  linarith

end ZetaTheory.Base.FullBandAssembly
