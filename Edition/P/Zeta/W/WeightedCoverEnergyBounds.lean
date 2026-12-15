/- Reading edition
Combines cover and approximation hypotheses to give matching upper and lower bounds for
the pairing of a weighted family against a logarithmic cardinality term, up to small
error.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.B.BlockFibreDepthBounds
public import P.Zeta.S.ShiftedPartitionGramIdentity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityData2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem weighted_cover_energy_bounds (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (r : ℕ) (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → (∀ b, E.liftStable m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AdmissibleModulus m r q → E.AdmissibleModulus m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → DepthProfile L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → matrixBlock k = matrixBlock k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      E.S.b (coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints)
            (E.S.nu2 (E.pairedProfileSum matrixBlock Θ s X blockPoints)) ≤
          ∑ b, (E.A : ℝ) * totalWeightSum m (Θ b) + s * E.entropyBudget κ q + E.g.β * (E.Z ^ k)⁻¹ ∧
        s * E.entropyBudget κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.shiftedPartition2 matrixBlock X blockPoints) (E.S.nu2 (E.pairedProfileSum matrixBlock Θ s X blockPoints)) := by
  intro integerShift k
  obtain ⟨k₁, c₁, h₁⟩ := ZetaTheory.BlockPairingEstimates.model_integral_le_pow hH integerShift k
  obtain ⟨k₂, c₂, h₂⟩ := ZetaTheory.BlockPairingEstimates.model_integral_pos hH integerShift k
  refine ⟨max k₁ k₂, max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF r Θ s bigS hLocal hS hS' hr hΘ hsA hβ f hf hd
  have hz : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hAllAdmissible : ∀ i, i ≤ max k₁ k₂ → ∀ b, E.liftStable m r (E.Z ^ i)⁻¹ (Θ b) := fun i hi b =>
    ZeroDensityData2.liftStable.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hz) _) (pow_le_pow_right₀ hz hi)) (hLocal b)
  exact ⟨h₁ E (hE.mono (le_max_left _ _)) matrixBlock m q q' X blockPoints hF r Θ s bigS (hAllAdmissible k₁ (le_max_left _ _)) hS hS' hr hΘ
      hsA hβ f hf hd,
    h₂ E (hE.mono (le_max_right _ _)) matrixBlock m q q' X blockPoints hF r Θ s bigS (hAllAdmissible k₂ (le_max_right _ _)) hS hS' hr hΘ
      hsA hβ f hf hd⟩

end ZetaTheory.ZeroDensityData2

end
