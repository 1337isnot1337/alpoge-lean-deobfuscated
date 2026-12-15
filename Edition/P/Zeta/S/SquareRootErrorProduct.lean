/- Reading edition
Shows that if d² ≤ I·x⁻²⁵ and D ≤ s·√I·x², then d·D ≤ I·s·x⁻⁸. This elementary estimate
controls error terms in the pairing comparison.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.Z.ZeroDensityRefinedBounds
public import P.Zeta.S.ShiftedPairAndPartNormBounds
public import P.Zeta.P.PairingStabilityUnderPerturbation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityPairing.PairingErrorEstimates

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mul_le_of_sq_le_and_sqrt {I s x d D : ℝ} (hI : 0 ≤ I) (hx : 1 ≤ x) (hPowDvdPow : 0 ≤ d) (hD0 : 0 ≤ D)
    (hd : d ^ 2 ≤ I * x ^ (-25 : ℝ)) (hD : D ≤ s * Real.sqrt I * x ^ 2) :
    d * D ≤ I * s * x ^ (-8 : ℝ) := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hsq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI
  have hNegTenSqEqNegTwenty : (x ^ (-10 : ℝ)) ^ 2 = x ^ (-20 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have hNegTwentyFiveLeNegTwenty : x ^ (-25 : ℝ) ≤ x ^ (-20 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have he : 0 ≤ Real.sqrt I * x ^ (-10 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hx0.le _)
  have hDLeScaledSqrtI : d ≤ Real.sqrt I * x ^ (-10 : ℝ) := by
    have h2 : d ^ 2 ≤ (Real.sqrt I * x ^ (-10 : ℝ)) ^ 2 := by
      rw [mul_pow, hsq, hNegTenSqEqNegTwenty]; exact hd.trans (mul_le_mul_of_nonneg_left hNegTwentyFiveLeNegTwenty hI)
    nlinarith
  have hNegTenMulSqEqNegEight : x ^ (-10 : ℝ) * x ^ 2 = x ^ (-8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]; norm_num
  calc d * D ≤ (Real.sqrt I * x ^ (-10 : ℝ)) * (s * Real.sqrt I * x ^ 2) := mul_le_mul hDLeScaledSqrtI hD hD0 he
    _ = Real.sqrt I ^ 2 * s * (x ^ (-10 : ℝ) * x ^ 2) := by ring
    _ = I * s * x ^ (-8 : ℝ) := by rw [hsq, hNegTenMulSqEqNegEight]

theorem eventually_chain_pairing_bound (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ p b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v p b)) →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      ∀ p ∈ R.attachedLargePrimeSupport,
        (R.chain2 p.1).b (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) ≤
          (R.chain2 p.1).b
              ((haveI := Support2.qNeZero
                coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) ⊞₂
                R.coordinatePartition X blockPoints)
              ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) +
            Support2.I * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := ZetaTheory.RefinedSetupBounds.refined_setup_estimate (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := ZetaTheory.OutputNormBounds.shiftedPair_norm_le (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun bound5 hBound windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ bound5 (le_of_max_le_left hBound) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := hc₂ bound5 (le_of_max_le_right hBound) windowProfileFamily2 upperExponent c B
  refine ⟨max 1 (max x₁ x₂), fun Support2 R hx v hV X blockPoints hXBound p hp => ?_⟩
  have hx1 : 1 ≤ Support2.x := (le_max_left _ _).trans hx
  have hd := hx₁ Support2 R ((le_max_left _ _).trans ((le_max_right _ _).trans hx)) p X blockPoints hXBound
  have hN := hx₂ Support2 R ((le_max_right _ _).trans ((le_max_right _ _).trans hx)) p hp (v p) (fun b => hV p b)
    X blockPoints hXBound
  have hSubUnitMassOne : AuxiliaryTheory.mass2 (Support2.w.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact Support2.w.W.mass
  have hvol := ((R.chain2 p.1).stageFactor.center_properties (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)).2.1
  have hdn : dist ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) ImportedChain.o ≤ norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) := by
    have h0 := (R.chain2 p.1).stageFactor.dist_center_origin (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)
    have h2 := Filtration2.normOf_truncation_sq hSubUnitMassOne (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)
    have h3 := normOf_nonneg (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints).center2
    have h4 := normOf_nonneg (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)
    have h5 : norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints).center2 ≤ norm2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints) := by
      nlinarith [sq_nonneg (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints).mean2]
    exact h0.le.trans h5
  haveI := Support2.qNeZero
  have hl := ZetaTheory.PairingPerturbation.abs_pairing_sub_le_of_volume_zero (R.chain2 p.1) (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints)
    ((coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) ⊞₂ R.coordinatePartition X blockPoints)
    hvol
  have hBoxSumDistBound : dist (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints)
      ((coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) ⊞₂
        R.coordinatePartition X blockPoints) ≤
      dist (R.gatheredBoxSum X) (coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) := by
    simpa using dist_box_eq_of_compatible (R.gatheredBoxSum X) (R.coordinatePartition X blockPoints)
      (coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) (R.coordinatePartition X blockPoints)
  have hI : (0 : ℝ) ≤ Support2.I := Nat.cast_nonneg _
  have key := mul_le_of_sq_le_and_sqrt hI hx1 dist_nonneg dist_nonneg hd (hdn.trans hN)
  have hm := mul_le_mul_of_nonneg_right hBoxSumDistBound (dist_nonneg (x := (R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints))
    (y := ImportedChain.o))
  rw [abs_le] at hl
  linarith [hl.2, hm, key]

end ZetaTheory.ZeroDensityPairing.PairingErrorEstimates

end
