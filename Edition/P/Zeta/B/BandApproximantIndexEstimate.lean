/- Reading edition
Under a quantitative band-approximant hypothesis, proves an asymptotic per-index statement
for each selected support element, every admissible pair of random input families, and
every component index once parameters are sufficiently large.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.F.FlattenedBandProfiles
public import P.Zeta.S.SupportElementAsymptoticProperty
public import P.Zeta.L.LocalCoverBoxConditions
public import P.Zeta.B.BlockProfileEnergyLowerBound
public import P.Zeta.P.PrimePowerPartitionBusemannBounds
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.J.JointCoordinateLocalityAndMoments
public import P.Zeta.F.FlatCoefficientSupportBound
public import P.Zeta.P.ParameterRegimeBounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SectorPieceBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem band_approximant_index_bound (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedSuppAtQ, ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints → ∀ ν : Fin Support2.N,
      haveI := Support2.qNeZero
      ∑ τ, ∑ j ∈ Finset.range (R.L' p).index7, (R.L' p).bandWidth * (R.L' p).bandScale j *
          ((R.r' : ℝ) * ((R.L' p).flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat Support2.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) - Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ComponentIndex2 : ℝ)) ≤
        (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S (.inl ν)))) Support2.q (X (.inl ν)))
          ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hCF⟩ := ZeroDensityData2.pairing_lower_bound_depth_sum hH 2
  obtain ⟨cG, hCG⟩ := ZeroDensityData2.prime_power_partition_busemann_bounds hH 3 2
  obtain ⟨thresholdA, hA⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨thresholdB, hB⟩ := LocalCoverBounds.eventual_base_mem (L := L) β₀ A a K₀ Q cH
  obtain ⟨thresholdC, hC⟩ := LocalCoverBounds.doubleLowerThreshold hH 2 β₀ A a K₀ Q cH
  obtain ⟨cS, hS⟩ := ParameterRegimeBounds.eventually_rank_and_error_bounds (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max cF cG) (max thresholdA thresholdB)) (max thresholdC cS), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  have hcF : cF ≤ bound5 := le_trans (by simp) hc
  have hCGLeThreshold : cG ≤ bound5 := le_trans (by simp) hc
  obtain ⟨x₁, g₁⟩ := hA bound5 (le_trans (by simp) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, g₂⟩ := hB bound5 (le_trans (by simp) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₃, g₃⟩ := hC bound5 (le_trans (by simp) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨x₄, g₄⟩ := hS bound5 (le_trans (by simp) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max (max x₁ x₂) (max x₃ x₄), fun Support2 R hx p hp X blockPoints hRelation ν => ?_⟩
  haveI := Support2.qNeZero
  obtain ⟨hFirstEstimate, -, -, -, -, -, hPrimeBounds, hScaleEstimate11, -, -, -, -⟩ := g₁ Support2 R (le_trans (by simp) hx)
  obtain ⟨hSecondEstimate, -, -, -, -, -, -, -⟩ := g₂ Support2 R (le_trans (by simp) hx) p
  obtain ⟨hThirdEstimate, -⟩ := g₃ Support2 R (le_trans (by simp) hx) p
  obtain ⟨hnr, hRankLe, hNAux, hAdm, hAuxNonneg, hRankAux, hra, hSumLe⟩ := g₄ Support2 R (le_trans (by simp) hx)
  have hPEqQ : (R.L' p).P = Q := (Finset.mem_filter.1 hp).2
  have hWithinBounds : (R.L' p).withinBounds cF := ZeroDensityData2.withinBounds.mono hcF (R.hPlanWithinBounds p.1 p.2)
  have hLevelWithinBounds : (R.L' p).withinBounds cG := ZeroDensityData2.withinBounds.mono hCGLeThreshold (R.hPlanWithinBounds p.1 p.2)
  have hβ : (R.L' p).g.β = R.β := R.hPlanBetaEq p.1 p.2
  have hOneLeZ : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hundred_le
  have hFlatLeN : ∀ τ j, (R.L' p).flat Support2.a₀ (R.S (.inl ν)) τ j ≤ Support2.sc.n := fun τ j =>
    ZeroDensityData2.comparison_of_pointwise_bound (hFirstEstimate p (R.pieceBlock (.inl ν))) ⟨.inl ν, rfl⟩ τ j
  have hPairIndexCondition : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < (R.L' p).index7 → y.2 < (R.L' p).index7 →
      (R.L' p).flat Support2.a₀ (R.S (.inl ν)) x.1 x.2 ≠ 0 → (R.L' p).flat Support2.a₀ (R.S (.inl ν)) y.1 y.2 ≠ 0 →
      (R.L' p).frobeniusNormalize x = (R.L' p).frobeniusNormalize y → x = y := fun x y _ _ hx hy ht =>
    ZeroDensityData2.frobenius_normalize_injective_on_support (hFirstEstimate p (R.pieceBlock (.inl ν))) ⟨.inl ν, rfl⟩ hx hy ht
  have hFlatNeZeroCondition : ∀ τ j, j < (R.L' p).index7 → (R.L' p).flat Support2.a₀ (R.S (.inl ν)) τ j ≠ 0 →
      (R.r' : ℝ) * (R.L' p).bandScale j ≤ Support2.twiceSquareScale := fun τ j _ hf =>
    (mul_le_mul_of_nonneg_left
      (FlatCoefficientSupport.index_bound_of_flat_ne_zero R p (hFirstEstimate p (R.pieceBlock (.inl ν))) ⟨.inl ν, rfl⟩ τ j hf)
      (Nat.cast_nonneg _)).trans hra
  have hLeBetaZ : Support2.twiceSquareScale ≤ (R.L' p).g.β * (R.L' p).Z := by rw [hβ]; exact hRankAux
  have hnn : Support2.sc.n ≤ (R.L' p).sc.n := by
    show Support2.sc.n ≤ R.sc'.n
    rw [R.n'_eq]; exact_mod_cast hNAux.trans (Nat.le_ceil _)
  have hLevelSizeParams : (R.L' p).SizeParams Support2.sc.n ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S (.inl ν)))) Support2.q :=
    ⟨Support2.sc.one_le_n, hnn, hNAux, ZeroDensityData2.SliceDecomposition.hMapLevels (R.L' p) hFlatLeN, hAdm⟩
  have hQMulUpsilonLeExp : (Support2.q : ℝ) * (R.L' p).Υ ≤ Real.exp ((R.L' p).Z ^ 2) := (hPrimeBounds p).2.2.2
  have hX : Uniform2 (X (.inl ν)) := R.primary_coordinate_nondegenerate hRelation _
  have hF := hCF (R.L' p) hWithinBounds Support2.sc.n R.r' Support2.q ((R.L' p).flat Support2.a₀ (R.S (.inl ν))) Support2.twiceSquareScale (X (.inl ν))
    Support2.sc.one_le_n hnr hRankLe hFlatLeN hPairIndexCondition hFlatNeZeroCondition hLeBetaZ hLevelSizeParams (hScaleEstimate11 p hp) hQMulUpsilonLeExp hX
  have htA : Support2.twiceSquareScale ≤ ((R.L' p).A : ℝ) := hLeBetaZ.trans (Real.le_coe_toNNReal _)
  have hdvd : (R.L' p).P ^ R.r' ∣ R.q' := by rw [hPEqQ]; exact dvd_mul_right _ _
  have hRankLeZCube : (R.r' : ℝ) ≤ (R.L' p).Z ^ 3 := hRankLe.trans (le_self_pow₀ hOneLeZ (by norm_num))
  have hG := (hCG (R.L' p) hLevelWithinBounds R.pieceBlock Support2.exponentBound Support2.q R.q' X blockPoints (hSecondEstimate X blockPoints hRelation) R.r' Support2.twiceSquareScale hAuxNonneg htA hdvd hRankLeZCube
    ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S (.inl ν)))) (.inl ν) (hThirdEstimate (.inl ν))).1
  have hPrimeExpressionEq : (R.L' p).reducedPairPartition R.pieceBlock ((R.L' p).P ^ R.r') X blockPoints = R.jointCoordinatePartition X blockPoints := by rw [hPEqQ]; rfl
  have key : (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S (.inl ν)))) Support2.q (X (.inl ν)))
        ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) =
      (R.L' p).S.b ((R.L' p).ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S (.inl ν)))) Support2.q (X (.inl ν)))
        ((R.L' p).S.nu2 (Support2.twiceSquareScale.toNNReal • (R.L' p).reducedPairPartition R.pieceBlock ((R.L' p).P ^ R.r') X blockPoints)) := by
    rw [hPrimeExpressionEq]; rfl
  have hBetaInvSqSumLe : (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ + (R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹ ≤
      Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / (4 * (Fintype.card R.ComponentIndex2 : ℝ)) := by
    rw [hβ]; show R.β * (R.Z ^ 2)⁻¹ + R.β * (R.Z ^ 2)⁻¹ ≤ _; linarith
  rw [key]
  linarith

end ZetaTheory.SectorPieceBounds

end
