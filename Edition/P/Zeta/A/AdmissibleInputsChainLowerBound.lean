/- Reading edition
Assuming band approximants exist, constructs admissible input vectors so that each chain
pairing of the projected shift against shifted pair outputs is bounded below by flat mass
terms minus a small error.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.P.PairingContinuityAndScaleBounds
public import P.Zeta.L.LocalCoverBoxConditions
public import P.Zeta.S.SupportElementAsymptoticProperty
public import P.Zeta.S.ScaledComponentPairingBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.exists_admissible_inputs_chain_lower_bound (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∃ v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ p b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v p b)) ∧
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      ∀ p ∈ R.attachedLargePrimeSupport,
        ∑ b, (((R.L' p).A : ℝ) * totalWeightSum Support2.exponentBound ((R.L' p).weight3 (v p b)) + (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b)) -
            (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ≤
          (R.chain2 p.1).b (R.gatheredBoxSum X) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨k', hkSpec, hP⟩ := ZeroDensityData2.pairing_ge_scaled_component hH 3 2
  obtain ⟨c₁, h₁⟩ := LocalCoverBounds.exists_threshold_of_band_approximant2 hH β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := LocalCoverBounds.doubleLowerThreshold hH k' β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := LocalCoverBounds.eventual_base_mem (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max c₁ c₂) (max c₃ hkSpec), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ bound5 (le_trans (by omega) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := h₂ bound5 (le_trans (by omega) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, hx₃⟩ := h₃ bound5 (le_trans (by omega) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun Support2 R hx => ?_⟩
  have hx1 : x₁ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hOneLeX : (1 : ℝ) ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hT := hx₂ Support2 R hx2
  have hT' : ∀ (p : R.supp) (b : Fin Support2.I), _ := fun p b => (hT p).2 b
  choose v hWitness using hT'
  refine ⟨v, fun p b => (hWitness p b).1, fun X blockPoints hXAux p hp => ?_⟩
  haveI := Support2.qNeZero
  obtain ⟨hFApplied, hS, hS', hr, hsA, hβ, hUpper, hRatio⟩ := hx₃ Support2 R hx3 p
  have hB := hx₁ Support2 R hx1 p hp (v p) (fun b => (hWitness p b).1) X blockPoints hXAux
  have hWithinBounds : (R.L' p).withinBounds hkSpec := ZeroDensityData2.withinBounds.mono (le_trans (by omega) hc) (R.hPlanWithinBounds p.1 p.2)
  have hPc : ∀ k : R.ComponentIndex2,
      (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
          ((R.chain2 p.1).nu2 ((R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 (v p (R.pieceBlock k))) Support2.q (X k))) -
          (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
        (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k))
          ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) := fun k =>
    hP (R.L' p) hWithinBounds R.pieceBlock Support2.exponentBound Support2.q R.q' X blockPoints (hFApplied X blockPoints hXAux) (Support2.exponentBound / 2)
      (fun b => (R.L' p).weight3 (v p b)) (Support2.scaledWeightPerPrime p.1) (fun b => (hWitness p b).1.2.2.2.1) (fun b => (hWitness p b).2.1)
      hS hS' hr (fun b => (hWitness p b).2.2.1) hsA hβ _ k ((hT p).1 k)
  have hBlockProp : ∀ b, _ := fun b => (hWitness p b).2.2.2 X blockPoints hXAux
  have e1 := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) => hBlockProp b)
  have e2 := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hPc k)
  have hSumRegroup : ∀ T : Fin Support2.I → R.ComponentIndex2 → ℝ,
      (∑ b, ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b), T b k) = ∑ k, T (R.pieceBlock k) k := by
    intro T
    rw [← Finset.sum_fiberwise Finset.univ R.pieceBlock (fun k => T (R.pieceBlock k) k)]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun k hk => ?_))
    rw [(Finset.mem_filter.1 hk).2]
  replace e1 := le_trans e1 (le_of_eq (hSumRegroup _))
  beta_reduce at e1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 e2
  have hXPowNonneg : 0 ≤ Support2.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (0 : ℝ) ≤ Support2.I := Nat.cast_nonneg _
  have hP0 : 0 ≤ Support2.I * (Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ)) := mul_nonneg hI (mul_nonneg hRatio hXPowNonneg)
  nlinarith [hB, e1, e2, hUpper, hP0, mul_nonneg hRatio hXPowNonneg]

end ZetaTheory
