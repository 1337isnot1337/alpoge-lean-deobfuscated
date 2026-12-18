/- Reading edition
`b_lower_bound_add_u_partitions` assumes `Quantitative2.BandApproximantExists L`.
For every `k` it gives thresholds `k'` and `c` such that, for every `E` within bounds
`c` and every descent step with the stated lift stability at `(E.Z ^ k')⁻¹`, adding
`auxPartitionSum` to the gathered and residual partition sums lowers the `E.S.b`
value by at most `E.g.β * (E.Z ^ k)⁻¹`. The proof combines the two imported bounds at
`k + 1` and uses `100 ≤ E.Z`.
-/

module

public import P.Zeta.U.UPartitionInsertionWithGramCorrection
public import P.Zeta.W.WeightedUPartitionGramLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem b_lower_bound_add_u_partitions (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 (DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 ((DiscretizationSteps.hU8 F ⊞₂ DiscretizationSteps.differencePartitionSum F) ⊞₂ DiscretizationSteps.auxPartitionSum F)) := by
  intro k
  obtain ⟨firstConst, c1, h1⟩ := UPartitionInsertion.gram_base_u_partitions_ge hH (k + 1)
  obtain ⟨secondConst, c2, h2⟩ := UPartitionInsertion.b_add_u_partitions_ge_with_gram hH (k + 1)
  refine ⟨max firstConst secondConst, max c1 c2, ?_⟩
  intro E hE F hF
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hMonoDelta : ∀ {m r : ℕ} {a : GaloisWeightFamily L} {δ δ' : ℝ}, δ ≤ δ' → E.liftStable m r δ a → E.liftStable m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 hPairCondition hXCondition hXPrimeCondition
    exact (h q q' X X' e1 e2 hPairCondition hXCondition hXPrimeCondition).trans hδ
  have hInvZPowAntitone : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (hMonoDelta (hInvZPowAntitone (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (hMonoDelta (hInvZPowAntitone (le_max_right _ _)) hF)
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.betaPos
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have hBetaMulInvPowPos : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end ZetaTheory.ZeroDensityData2.DiscretizationSteps

end
