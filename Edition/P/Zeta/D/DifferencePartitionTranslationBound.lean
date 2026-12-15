/- Reading edition
Uses band approximants and a row stability hypothesis to show that adding the difference
partition sum decreases the Busemann evaluation by at most βZ⁻ᵏ.
-/

module

public import P.Zeta.B.BusemannAlmostAdditivityBounds
public import P.Zeta.R.ResidualFrameMomentsAndNorms
public import P.Zeta.T.TransformedResidualGramUpperBound
public import P.Zeta.U.UnscaledResidualGramLowerBound
public import P.Zeta.R.ResidualEntropyAndScaledGramBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem busemann_add_difference_sum_le_error (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 (F.u)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 (F.u ⊞₂ DiscretizationSteps.differencePartitionSum F)) := by
  intro k
  obtain ⟨κ, cs, hs⟩ := ResidualGramBounds.residual_first_moment_and_norm_bounds hH
  obtain ⟨constR, cr, hr⟩ := busemann_nu_box_add_ge (L := L) κ (k + 1)
  obtain ⟨constO, co, ho⟩ := ResidualGramBounds.trace_zero_on_real_span hH (constR + 1)
  obtain ⟨cp, hp⟩ := ResidualGramBounds.scaled_adjoint_product_nonneg hH (constR + 1)
  obtain ⟨cl, hl⟩ := ResidualGramBounds.residueRatio hH (k + 1)
  refine ⟨constO, cs + cr + co + cp + cl, ?_⟩
  intro E hE F hR
  obtain ⟨hy0, hy1, hu0, hWAux, hw0, hwn⟩ := hs E (hE.mono (by omega)) F
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hb : 0 < E.g.β := E.g.betaPos
  have ho' := ho E (hE.mono (by omega)) F hR
  have hp' := hp E (hE.mono (by omega)) F
  have hl' := hl E (hE.mono (by omega)) F
  have hTwoInvLe : 2 * E.Z⁻¹ ≤ 1 := by
    calc 2 * E.Z⁻¹ = 2 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one hZPos]; linarith
  have h2 : 2 * (E.Z ^ (constR + 1))⁻¹ ≤ (E.Z ^ constR)⁻¹ := by
    have hi : 0 ≤ (E.Z ^ constR)⁻¹ := inv_nonneg.2 (pow_nonneg hZPos.le _)
    calc 2 * (E.Z ^ (constR + 1))⁻¹ = (E.Z ^ constR)⁻¹ * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.Z ^ constR)⁻¹ * 1 := mul_le_mul_of_nonneg_left hTwoInvLe hi
      _ = (E.Z ^ constR)⁻¹ := mul_one _
  have hGramDiff : pairing2 (E.S.reduce2 (ResidualGramBounds.u₀ F)) (E.S.reduce2 (ResidualGramBounds.normalizedDifferencePartitionSum F)) - pairing2 (ResidualGramBounds.u₀ F) (ResidualGramBounds.normalizedDifferencePartitionSum F) ≤
      (E.Z ^ constR)⁻¹ := by linarith
  have hStep := hr E (hE.mono (by omega)) F.B (ResidualGramBounds.u₀ F) (ResidualGramBounds.normalizedDifferencePartitionSum F) hy0 hu0 hw0 hy1 hWAux hwn hGramDiff
  rw [ResidualGramBounds.scale_box_normalized_residual, ← ResidualGramBounds.u_def] at hStep
  have hBetaStep : E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hi : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hb.le (inv_nonneg.2 (pow_nonneg hZPos.le _))
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 = (E.g.β * (E.Z ^ k)⁻¹) * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left hTwoInvLe hi
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end ZetaTheory.ZeroDensityData2.DiscretizationSteps

end
