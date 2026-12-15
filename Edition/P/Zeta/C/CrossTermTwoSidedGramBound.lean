/- Reading edition
Proves a two-sided inverse-power-of-Z bound on the Gram pairing between an isolated
gathered term and the complementary gathered sum combined with the scaled shifted
partition.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.C.CrossTermGramScaleLowerBound
public import P.Zeta.C.CrossTermProjectedGramUpperBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PairedSumDecoupling.CrossTermGram

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem trace_zero_on_real_span (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (r : ℕ) (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → (∀ b, E.liftStable m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.AdmissibleModulus m r q → E.AdmissibleModulus m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s →
    ∀ (a : GaloisWeightFamily L) (k₁ : κ), E.SizeParams m a q →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁))) (E.S.reduce2 (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
               (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints)) -
               pairing2 (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁)) (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
               (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints) ≤ (E.Z ^ k)⁻¹ ∧
      -(E.Z ^ k)⁻¹ ≤ pairing2 (E.ℛ.evalOrZero a q (X k₁)) (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
          (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints) := by
  intro integerShift k
  obtain ⟨k', cr, hr⟩ := KappaBounds.gram_proj_cross_term_le (L := L) integerShift (k + 1)
  obtain ⟨cl, hl⟩ := KappaBounds.shifted_partition_sum_estimate (L := L) integerShift
  refine ⟨k', max cr cl + k + 10, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF r Θ s hOn hRAux hSBound hRBound hCube hsA hsB a k₁ hMemAll
  have hCrLe : cr ≤ max cr cl + k + 10 := by omega
  have hClLe : cl ≤ max cr cl + k + 10 := by omega
  have hSizeParams : E.SizeParams m (Θ (matrixBlock k₁)) q := ⟨hMemAll.1, hMemAll.2.1, hMemAll.2.2.1, hOn _, hMemAll.2.2.2.2⟩
  have h1 := hr E (hE.mono hCrLe) matrixBlock m q q' X blockPoints hF r Θ s hOn hRAux hSBound hRBound hCube hsA hsB k₁
  have h2 := hl E (hE.mono hClLe) matrixBlock m q q' X blockPoints hF Θ s hOn hsA hsB (Θ (matrixBlock k₁)) k₁ hSizeParams
  have h3 := hl E (hE.mono hClLe) matrixBlock m q q' X blockPoints hF Θ s hOn hsA hsB a k₁ hMemAll
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hInvPowLe : (E.sc.T ^ E.depth6)⁻¹ ≤ (E.sc.T ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT (by have := hE.1; omega))
  have he : E.sc.e * E.sc.T ^ 2 ≤ E.sc.T⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (E.width_params_exist.1.1.1.trans hInvPowLe) (sq_nonneg _)
      _ = E.sc.T⁻¹ := by
          rw [show E.sc.T ^ 3 = E.sc.T ^ 2 * E.sc.T by ring, mul_inv, mul_comm, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ hTPos.ne'), one_mul]
  have hTInvLe : E.sc.T⁻¹ ≤ (E.Z ^ (k + 1))⁻¹ :=
    inv_anti₀ (pow_pos hZPos _) ((pow_le_pow_right₀ hOneLeZ (by omega : k + 1 ≤ max cr cl + k + 10)).trans hE.2.1)
  have hInvZPowNonneg : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hZPos.le _)
  have hInvZSuccNonneg : 0 ≤ (E.Z ^ (k + 1))⁻¹ := inv_nonneg.2 (pow_nonneg hZPos.le _)
  have hsum : (E.Z ^ (k + 1))⁻¹ + (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZInvLeHalf : E.Z⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (le_trans (by norm_num) E.hundred_le)
    have h := mul_le_mul_of_nonneg_left hZInvLeHalf hInvZPowNonneg
    rw [pow_succ, mul_inv]
    linarith
  constructor
  · linarith
  · linarith

end ZetaTheory.PairedSumDecoupling.CrossTermGram

end
