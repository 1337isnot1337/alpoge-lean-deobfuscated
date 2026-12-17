/- Reading edition
Under a band approximant hypothesis, for large x combines the two chain lower bounds:
admissible weights exist, pairings at large attached primes are bounded below, and
pairings at attached primes above the level are bounded below by an integral mass
minus a small error.
-/

module

public import P.Zeta.A.AdmissibleInputsChainLowerBound
public import P.Zeta.A.AttachedPrimeChainLowerBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.hLocalSum (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∃ v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ p b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v p b)) ∧
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      (∀ p ∈ R.attachedLargePrimeSupport,
        ∑ b, (((R.L' p).A : ℝ) * totalWeightSum Support2.exponentBound ((R.L' p).weight3 (v p b)) + (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b)) -
            (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ≤
          (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints))) ∧
      ∀ p ∈ R.attachedSuppAtQ,
        ∑ ν : Fin Support2.N, (R.r' * Support2.a₀ * dampedMass (Real.log Support2.x) (R.S (.inl ν)) -
            Support2.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) -
            Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) ≤
          (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := RefinedSetup.exists_admissible_inputs_chain_lower_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := RefinedSetup.chain_lower_bound_hPart_at_attached_primes hH β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ bound5 (le_of_max_le_left hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := h₂ bound5 (le_of_max_le_right hc) windowProfileFamily2 upperExponent c B
  refine ⟨max x₁ x₂, fun Support2 R hx => ?_⟩
  obtain ⟨v, hAdmissible, hg⟩ := hx₁ Support2 R (le_of_max_le_left hx)
  exact ⟨v, hAdmissible, fun X blockPoints hX => ⟨hg X blockPoints hX, hx₂ Support2 R (le_of_max_le_right hx) X blockPoints hX⟩⟩

end ZetaTheory
