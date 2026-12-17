/- Reading edition
`supply_exists_of_le_rowWindow` assumes `IsGoodModulus` at both `Q` and `q'`, plus
bounds on `m` and `i₀ + logTwoSteps`. For a decreasing, band-constant profile `a`
dominated by `rowWindow`, it gives vanishing weights at every modulus in the stated
logarithmic window. It also gives a `CellStableFamily` at `Q` and at `q'`, each with
`CellApproximationBounds`. The proof derives the support and bound conditions on `a`
and then applies the two `IsGoodModulus` hypotheses. It does not construct the supply
families from scratch.
-/

module

public import P.Zeta.T.TieredProfileProperties
public import P.Zeta.A.ApproximantSupply

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem supply_exists_of_le_rowWindow {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {i₀ kl logTwoSteps m Q q' : ℕ} [NeZero Q] [NeZero q']
    (hmn : m ≤ sc.n) (hK : i₀ + logTwoSteps ≤ g.K) (hGoodModulusQ : IsGoodModulus w sc g i₀ kl logTwoSteps m Q) (hsq : IsGoodModulus w sc g i₀ kl logTwoSteps m q')
    (row : ℕ) : ∀ (a : ℕ → ℝ → ℝ≥0), ZeroEstimates.IsDecreasingProfile sc.n a → g.IsBandConstant a →
      (∀ j μ, a j μ ≤ rowWindow g i₀ kl logTwoSteps m row j μ) →
      (∀ (Q'' : ℕ) [NeZero Q''], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q'' → Real.log Q'' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.VanishingWeights sc Q'' a)) ∧
      (∃ ζ : CellStableFamily w sc Q a, PrimePowerApproximation.CellApproximationBounds ζ) ∧ (∃ ζ : CellStableFamily w sc q' a, PrimePowerApproximation.CellApproximationBounds ζ) := by
  intro a ha hon hle
  have hz : ∀ j, m ≤ j → a j = 0 := by
    intro j hj
    funext μ
    have h := hle j μ
    have hs : rowWindow g i₀ kl logTwoSteps m row j μ = 0 := by
      unfold rowWindow
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      omega
    rw [hs] at h
    exact nonpos_iff_eq_zero.mp h
  have hst : ZeroEstimates.IsDecreasingProfile m a := ⟨ha.1, ha.2.1, ha.2.2.1, hz⟩
  have hRowBound := (rowWindow_admissible (kl := kl) (row := row) hK hmn).2.2
  have h1 : ∀ j μ, a j μ ≤ 1 := by
    intro j μ
    refine (hle j μ).trans ?_
    rcases hRowBound j μ with h | h <;> rw [h]
    exact zero_le_one
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), μ ∈ g.schemeTensor i := by
    intro j μ hANeZero
    have hs : rowWindow g i₀ kl logTwoSteps m row j μ ≠ 0 := by
      intro h0
      exact hANeZero (nonpos_iff_eq_zero.mp ((hle j μ).trans h0.le))
    unfold rowWindow at hs
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    refine ⟨i, hi, ?_⟩
    by_contra hμ
    apply hne'
    split_ifs
    · exact Set.indicator_of_notMem hμ _
    · rfl
  obtain ⟨vanishingWeightsWitness, hQ⟩ := hGoodModulusQ a hst hon h1 hsupp
  exact ⟨vanishingWeightsWitness, hQ, (hsq a hst hon h1 hsupp).2⟩

end ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly
