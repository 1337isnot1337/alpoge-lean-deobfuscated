/- Reading edition
Under a quantitative band-approximant hypothesis, establishes an asymptotic statement for
each selected support element and every admissible pair of random input families once
threshold parameters are sufficiently large.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.C.ChainImageBandEstimate
public import P.Zeta.C.ChainImageOriginDistance
public import P.Zeta.Z.ZeroDensityRefinedBounds
public import P.Zeta.P.PairingStabilityUnderPerturbation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SectorPieceBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem band_approximant_support_bound (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedSuppAtQ, ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      haveI := Support2.qNeZero
      ∑ k, (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
          ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) - Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / 2 ≤
        (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := ChainImage.chain_image_band_approximant_bound hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := ChainImage.chain_image_volume_zero_and_dist_le (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := ZetaTheory.RefinedSetupBounds.refined_setup_estimate (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ bound5 (le_trans (le_max_left _ _) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := h₂ bound5 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, hx₃⟩ := h₃ bound5 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max 16 (max x₁ (max x₂ x₃)), fun Support2 R hx p hp X blockPoints hXAux => ?_⟩
  have hSixteenLeX : (16 : ℝ) ≤ Support2.x := le_trans (le_max_left _ _) hx
  have hxm : max x₁ (max x₂ x₃) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hS := hx₁ Support2 R (le_trans (le_max_left _ _) hxm) p hp X blockPoints hXAux
  obtain ⟨hvol, hN⟩ := hx₂ Support2 R (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxm) p hp X blockPoints hXAux
  have hD := hx₃ Support2 R (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxm) p X blockPoints hXAux
  haveI := Support2.qNeZero
  have hlip := ZetaTheory.PairingPerturbation.abs_pairing_sub_le_of_volume_zero (R.chain2 p.1)
    (coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) (R.gatheredBoxSum X) hvol
  rw [dist_comm] at hlip
  generalize hDistEqD : dist (R.gatheredBoxSum X)
    (coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) = D at hD hlip
  generalize hDistEqN : dist ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) ImportedChain.o = N at hN hlip
  have hD0 : 0 ≤ D := hDistEqD ▸ dist_nonneg
  have hNNonneg : 0 ≤ N := hDistEqN ▸ dist_nonneg
  have hxp : 0 < Support2.x := by linarith
  have hI1 : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hSqrtIPos : 0 < Real.sqrt Support2.I := Real.sqrt_pos.2 (by linarith)
  have ha₀ : 0 ≤ Support2.a₀ := by
    by_contra h
    push_neg at h
    have : Support2.a₀ * Real.sqrt Support2.I * Support2.x ^ 4 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hSqrtIPos) (pow_pos hxp 4)
    linarith
  have hNegPowEqInv : Support2.x ^ (-25 : ℝ) = (Support2.x ^ 25)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hXNegEightEqInv : Support2.x ^ (-8 : ℝ) = (Support2.x ^ 8)⁻¹ := by
    rw [Real.rpow_neg hxp.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hNegPowEqInv] at hD
  rw [hXNegEightEqInv] at hS ⊢
  have hXPowPos : 0 < Support2.x ^ 25 := pow_pos hxp 25
  have hXPowEightPos : 0 < Support2.x ^ 8 := pow_pos hxp 8
  have hDSqXPowLeI : D ^ 2 * Support2.x ^ 25 ≤ Support2.I := by
    have := mul_le_mul_of_nonneg_right hD hXPowPos.le
    rwa [mul_assoc, inv_mul_cancel₀ hXPowPos.ne', mul_one] at this
  have hN2 : N ^ 2 ≤ Support2.a₀ ^ 2 * Support2.I * Support2.x ^ 8 := by
    have h1 := pow_le_pow_left₀ hNNonneg hN 2
    have h2 : (Support2.a₀ * Real.sqrt Support2.I * Support2.x ^ 4) ^ 2 = Support2.a₀ ^ 2 * Support2.I * Support2.x ^ 8 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
    linarith
  have h3 : D ^ 2 * N ^ 2 * Support2.x ^ 17 ≤ (Support2.I * Support2.a₀) ^ 2 := by
    have h4 : D ^ 2 * N ^ 2 * Support2.x ^ 25 ≤ Support2.I * (Support2.a₀ ^ 2 * Support2.I * Support2.x ^ 8) := by
      calc D ^ 2 * N ^ 2 * Support2.x ^ 25 = (D ^ 2 * Support2.x ^ 25) * N ^ 2 := by ring
        _ ≤ Support2.I * N ^ 2 := mul_le_mul_of_nonneg_right hDSqXPowLeI (sq_nonneg _)
        _ ≤ Support2.I * (Support2.a₀ ^ 2 * Support2.I * Support2.x ^ 8) := mul_le_mul_of_nonneg_left hN2 (by linarith)
    have h5 : (D ^ 2 * N ^ 2 * Support2.x ^ 17) * Support2.x ^ 8 ≤ (Support2.I * Support2.a₀) ^ 2 * Support2.x ^ 8 := by
      calc (D ^ 2 * N ^ 2 * Support2.x ^ 17) * Support2.x ^ 8 = D ^ 2 * N ^ 2 * Support2.x ^ 25 := by ring
        _ ≤ Support2.I * (Support2.a₀ ^ 2 * Support2.I * Support2.x ^ 8) := h4
        _ = (Support2.I * Support2.a₀) ^ 2 * Support2.x ^ 8 := by ring
    exact le_of_mul_le_mul_right h5 hXPowEightPos
  have hScaledDNSqLeIASq : (D * N * (4 * Support2.x ^ 8)) ^ 2 ≤ (Support2.I * Support2.a₀) ^ 2 := by
    have h7 : (D * N * (4 * Support2.x ^ 8)) ^ 2 = 16 * (D ^ 2 * N ^ 2 * Support2.x ^ 16) := by ring
    have hSixteenMulLeNextPow : 16 * (D ^ 2 * N ^ 2 * Support2.x ^ 16) ≤ D ^ 2 * N ^ 2 * Support2.x ^ 17 := by
      have hDSqNSqXPowNonneg : 0 ≤ D ^ 2 * N ^ 2 * Support2.x ^ 16 := by positivity
      calc 16 * (D ^ 2 * N ^ 2 * Support2.x ^ 16) ≤ Support2.x * (D ^ 2 * N ^ 2 * Support2.x ^ 16) :=
            mul_le_mul_of_nonneg_right hSixteenLeX hDSqNSqXPowNonneg
        _ = D ^ 2 * N ^ 2 * Support2.x ^ 17 := by ring
    linarith
  have hScaledDNLeIA : D * N * (4 * Support2.x ^ 8) ≤ Support2.I * Support2.a₀ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hScaledDNSqLeIASq
  have hDNLeScaledIA : D * N ≤ Support2.I * Support2.a₀ * (Support2.x ^ 8)⁻¹ / 4 := by
    have e : Support2.I * Support2.a₀ * (Support2.x ^ 8)⁻¹ / 4 = (Support2.I * Support2.a₀) / (4 * Support2.x ^ 8) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h12 := le_abs_self ((R.chain2 p.1).b
    (coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
    ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) - (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)))
  have hmul : D * N = N * D := mul_comm _ _
  linarith

end ZetaTheory.SectorPieceBounds

end
