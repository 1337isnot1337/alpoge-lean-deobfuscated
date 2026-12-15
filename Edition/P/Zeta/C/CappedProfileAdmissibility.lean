/- Reading edition
Shows that the capped profile and the indicator of full entries of an iterated tiered
profile are both decreasing and band constant when the row lies below the current tier.
-/

module

public import P.Zeta.T.TieredProfileProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem capped_and_indicator_admissible {g : ExtendedGridPoint} {i₀ kl logTwoSteps m k d n : ℕ} (hK : i₀ + logTwoSteps ≤ g.K) (hmn : m ≤ n)
    (hKAddSuccDEqM : k + (d + 1) = m) {row : ℕ} (hRowEq2 : row ≤ k) :
    ZeroEstimates.IsDecreasingProfile n (capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) row) ∧ ZeroEstimates.IsDecreasingProfile n (unitWeightIndicator (iteratedTierProfile g i₀ kl logTwoSteps m d) row) ∧
      g.IsBandConstant (capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) row) ∧ g.IsBandConstant (unitWeightIndicator (iteratedTierProfile g i₀ kl logTwoSteps m d) row) := by
  classical
  obtain ⟨⟨htm, -, hRowAux, hRowProp⟩, ⟨htc, hto⟩, hRowCond⟩ := iteratedTier_admissible (kl := kl) hK hmn d row
  obtain ⟨-, -, -, hbl, -⟩ := iteratedTier_step_split (g := g) (i₀ := i₀) (kl := kl) (logTwoSteps := logTwoSteps) hKAddSuccDEqM hRowEq2
  have hRowThird := (rowWindow_admissible (kl := kl) (k := m) (row := row) hK hmn).2.2
  have hLeOne : ∀ j μ, iteratedTierProfile g i₀ kl logTwoSteps m d row j μ ≤ 1 := fun j μ =>
    (hRowCond j μ).trans (by rcases hRowThird j μ with h | h <;> simp [h])
  have hDownwardClosed : ∀ j μ, iteratedTierProfile g i₀ kl logTwoSteps m d row (j + 1) μ = 1 → iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1 := by
    intro j μ h
    have h' := hRowAux j μ
    rw [h] at h'
    exact le_antisymm (hLeOne j μ) h'
  refine ⟨⟨fun j => ?_, ⟨tierRatio m k, hbl⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩⟩
  · exact Measurable.ite (p := fun μ => iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const (htm j)
  · by_cases h1 : iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1
    · calc capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) row (j + 1) μ ≤ tierRatio m k := hbl _ _
        _ = capAtRatio m k (iteratedTierProfile g i₀ kl logTwoSteps m d) row j μ := by simp [capAtRatio, h1]
    · have h2 : iteratedTierProfile g i₀ kl logTwoSteps m d row (j + 1) μ ≠ 1 := fun h => h1 (hDownwardClosed j μ h)
      simpa [capAtRatio, h1, h2] using hRowAux j μ
  · funext μ
    simp [capAtRatio, hRowProp j hj]
  · exact Measurable.ite (p := fun μ => iteratedTierProfile g i₀ kl logTwoSteps m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const measurable_const
  · simp only [unitWeightIndicator]
    split_ifs <;> simp
  · by_cases h2 : iteratedTierProfile g i₀ kl logTwoSteps m d row (j + 1) μ = 1
    · simp [unitWeightIndicator, h2, hDownwardClosed j μ h2]
    · simp [unitWeightIndicator, h2]
  · funext μ
    simp [unitWeightIndicator, hRowProp j hj]
  · simp only [capAtRatio]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [capAtRatio, hto j μ hμ]
  · simp only [unitWeightIndicator]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [unitWeightIndicator, hto j μ hμ]

end ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly
