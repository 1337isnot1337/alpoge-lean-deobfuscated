/- Reading edition
From `Quantitative2.BandApproximantExists L`, for every `integerShift` and `k` there is a
`c` such that for every `E` with `E.withinBounds c` and
`E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints`, if `f k τ j ≤ m`, the
stated disjointness condition for `f` holds, `E.classMass` of each gathered level family is
at most `r`, `(r : ℝ) ≤ E.Z ^ 3`, `E.AdmissibleModulus m r q'`, `q' = N * E.P ^ r`, and
`N.Coprime E.P`, then `pairing2` of the `coneSum` of
`E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)` terms shifted by
`E.shiftedPartition2 matrixBlock X blockPoints`, against
`E.reducedPairPartition matrixBlock N X blockPoints`, is at most
`E.entropyBudget κ q + (E.Z ^ k)⁻¹`. Warning: `cover_gram_le_log_bound` states no cover
hypothesis and no logarithm. The bound is the entropy budget term plus an inverse power.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.Zeta.D.DisjointSupportLevelSets
public import P.Zeta.F.FibreGatherGramSplitting
public import P.Zeta.R.ReducedPairPartitionNorm
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityData2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cover_gram_le_log_bound (hH : Quantitative2.BandApproximantExists L) : ∀ integerShift k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ f : κ → DepthProfile L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → matrixBlock k = matrixBlock k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.classMass (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => matrixBlock k₁ = b), f k₁ τ j) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.AdmissibleModulus m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      pairing2 (coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints) (E.reducedPairPartition matrixBlock N X blockPoints) ≤
        E.entropyBudget κ q + (E.Z ^ k)⁻¹ := by
  intro integerShift k
  obtain ⟨c₁, h₁⟩ := ZetaTheory.FibreGatherEstimates.grid_box_weighted_degree_le hH integerShift (k + integerShift + 1)
  obtain ⟨c₂, h₂⟩ := ZetaTheory.FibreGatherEstimates.split hH integerShift (k + 1)
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF f hf hd r N ht hr hS hq hN
  have hM := h₁ E (hE.mono (le_max_left _ _)) matrixBlock m q q' X blockPoints hF f hf hd
  have hSp := h₂ E (hE.mono (le_max_right _ _)) matrixBlock m q q' X blockPoints hF f hf hd r N ht hr hS hq hN
  have hn := ZetaTheory.FibreGatherEstimates.norm_reducedPairPartition_le E matrixBlock m q q' X blockPoints integerShift hF r N hq
  have hz : (0 : ℝ) < E.Z := by linarith [E.hundred_le]
  have hz3 : (3 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
  have hlip := abs_inner_sub_le_norm_mul_dist (E.reducedPairPartition matrixBlock N X blockPoints)
    (coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints)
    (E.fibreGatherSum matrixBlock f q' blockPoints ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints)
  rw [inner_comm (E.reducedPairPartition matrixBlock N X blockPoints), inner_comm (E.reducedPairPartition matrixBlock N X blockPoints)] at hlip
  have hpk : (0 : ℝ) < E.Z ^ integerShift := pow_pos hz _
  have e1 : E.Z ^ integerShift * (E.Z ^ (k + integerShift + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + integerShift + 1 = (k + 1) + integerShift by ring, pow_add]
    field_simp
  have e2 : 3 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have h3 : 3 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hz]; exact hz3
    rw [pow_succ, mul_inv]
    have hk : (0 : ℝ) ≤ (E.Z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hz.le _)
    nlinarith
  have hNormMulDist : norm2 (E.reducedPairPartition matrixBlock N X blockPoints) *
      dist (coneSum Finset.univ (fun k₁ => E.ℛ.evalOrZero (E.weightLevelSet (f k₁)) q (X k₁)) ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints)
        (E.fibreGatherSum matrixBlock f q' blockPoints ⊞₂ E.shiftedPartition2 matrixBlock X blockPoints) ≤ 2 * (E.Z ^ (k + 1))⁻¹ := by
    calc _ ≤ (2 * E.Z ^ integerShift) * (E.Z ^ (k + integerShift + 1))⁻¹ :=
          mul_le_mul hn hM dist_nonneg (by positivity)
      _ = 2 * (E.Z ^ (k + 1))⁻¹ := by rw [mul_assoc, e1]
  have := (abs_le.1 hlip).2
  linarith

end ZetaTheory.ZeroDensityData2

end
