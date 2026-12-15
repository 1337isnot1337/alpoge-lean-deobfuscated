/- Reading edition
Provides, under a field hypothesis, an eventual statement uniform in the main parameters
concerning sector pieces and modular relation data for sufficiently large x, whose
conclusion is elided here.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.F.FlattenedStepFunctionBounds
public import P.Zeta.S.SupportElementAsymptoticProperty
public import P.Zeta.P.PrimePowerPartitionBusemannBounds
public import P.Zeta.S.SliceRestrictionAndDigitInvariance

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SectorPieceBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gridWindowComplement (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedSuppAtQ, ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints → ∀ bi : Fin Support2.I × Fin R.componentInterval,
      haveI := Support2.qNeZero;
      -(Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ComponentIndex2 : ℝ))) ≤
        (R.chain2 p.1).b (R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S (.inr bi)))) Support2.q (X (.inr bi)))
          ((R.chain2 p.1).nu2 (R.hPart2 X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨cF2, hAuxBound14⟩ := LocalCoverBounds.eventual_base_mem (L := L) β₀ A a K₀ Q cH
  obtain ⟨cL, hL⟩ := ZeroDensityData2.prime_power_partition_busemann_bounds hH 3 3
  refine ⟨max (max cF cF2) cL, fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨thresholdF, hThresholdF⟩ := hF bound5 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc) windowProfileFamily2 upperExponent c B
  obtain ⟨xThreshold, hThresholdSpec⟩ := hAuxBound14 bound5 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc) windowProfileFamily2 upperExponent c B
  refine ⟨max (max thresholdF xThreshold) 1, fun Support2 R hx p hp X blockPoints hXAux bi => ?_⟩
  haveI := Support2.qNeZero
  have hx1 : (1 : ℝ) ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hx0 : max thresholdF xThreshold ≤ Support2.x := le_trans (le_max_left _ _) hx
  obtain ⟨hFSpec, hFAux, -, -, -, -, -, hReductionEstimate, -, -, -, -⟩ := hThresholdF Support2 R (le_trans (le_max_left _ _) hx0)
  obtain ⟨hXCondition, -, -, -, -, -, hPointAux, -⟩ := hThresholdSpec Support2 R (le_trans (le_max_right _ _) hx0) p
  have hAuxBound14 := hXCondition X blockPoints hXAux
  set E : ZeroDensityData2 L := R.L' p with hE
  have hEBound : E.withinBounds bound5 := R.hPlanWithinBounds p.1 p.2
  have hP : E.P = Q := (Finset.mem_filter.mp hp).2
  have hOneLeQ : (1 : ℝ) ≤ Q := by exact_mod_cast R.hQPrime.one_lt.le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) R.hundred_le
  have hh : 0 ≤ Support2.h := le_trans (pow_nonneg (by linarith [R.hundred_le]) _) R.hZPowLeH
  have ha₀ : 0 ≤ Support2.a₀ := by unfold ZeroDensityData.a₀; exact mul_nonneg hh (by linarith)
  have hFiberSum : ∀ (b : Fin Support2.I) τ u, ∑ i ∈ Finset.range (E.index7 + 1), ∑ k : {k : R.ComponentIndex2 // R.pieceBlock k = b},
      R.S k.1 (E.Frame2 ^ i * τ) (u + i * Real.log E.P) ≤ (Support2.exponentBound : ℝ) / 2 := by
    intro b τ u
    have := hFAux p b τ u
    simpa only [FlattenedStepBounds.sum_filter_eq_sum_fiber R.pieceBlock b] using this
  have hHalfParamNonneg : (0 : ℝ) ≤ Support2.exponentBound / 2 := by positivity
  have hFlatLeParam : ∀ τ j, E.flat Support2.a₀ (R.S (.inr bi)) τ j ≤ Support2.exponentBound := fun τ j => by
    have h1 : (E.flat Support2.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ Support2.exponentBound / 2 :=
      FlattenedStepBounds.flat_le_of_shifted_sum_le (hFSpec p (R.pieceBlock (.inr bi))) hHalfParamNonneg (hFiberSum (R.pieceBlock (.inr bi))) ⟨.inr bi, rfl⟩ τ j
    have h2 : (E.flat Support2.a₀ (R.S (.inr bi)) τ j : ℝ) ≤ Support2.exponentBound := by
      linarith [show (0 : ℝ) ≤ Support2.exponentBound from Nat.cast_nonneg _]
    exact_mod_cast h2
  obtain ⟨hm1, hParamLeZ2, -, -, -, -, -, hAppliedAux, -⟩ := id hAuxBound14
  have hFlatCondition : E.SizeParams Support2.exponentBound (E.weightLevelSet (E.flat Support2.a₀ (R.S (.inr bi)))) Support2.q :=
    ⟨hm1, by exact_mod_cast le_trans hParamLeZ2 R.hZLeNPrime, hParamLeZ2, ZeroDensityData2.SliceDecomposition.hMapLevels E hFlatLeParam, hAppliedAux⟩
  have hTwoLeQZero : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.two_le
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hTwoQCubeXSqLeZ : 2 * (R.q₀ : ℝ) ^ 3 * Support2.x ^ 2 ≤ E.Z := by
    have h1 : 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := by
      calc 2 * (R.q₀ : ℝ) ^ 3 ≤ (R.q₀ : ℝ) * (R.q₀ : ℝ) ^ 3 := by gcongr
        _ = (R.q₀ : ℝ) ^ (3 + 1) := by ring
        _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : Support2.x ^ 2 ≤ Support2.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.ha0_2])
    have h3 := R.hZLower
    calc 2 * (R.q₀ : ℝ) ^ 3 * Support2.x ^ 2
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * Support2.x ^ (4 * (a + 30)) := by
          gcongr
      _ ≤ E.Z := h3
  have hβ : E.g.β = Support2.h * Support2.x / (R.q₀ : ℝ) ^ 3 := by rw [← R.β_eq]; exact R.hPlanBetaEq p.1 p.2
  have hParamNonneg : 0 ≤ Support2.twiceSquareScale := by unfold ZeroDensityData.twiceSquareScale; positivity
  have hLowerLeA : Support2.twiceSquareScale ≤ (E.A : ℝ) := by
    unfold ZeroDensityData2.A
    rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]
    unfold ZeroDensityData.twiceSquareScale ZeroDensityData.a₀
    rw [hβ]
    have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hq3]
    have := mul_le_mul_of_nonneg_left hTwoQCubeXSqLeZ (mul_nonneg hh (by linarith : (0 : ℝ) ≤ Support2.x))
    nlinarith [this]
  have hdvd : E.P ^ R.r' ∣ R.q' := by
    rw [hP]; unfold RefinedSetup.q'; exact Dvd.intro _ rfl
  have hRPrimeLeZCube : (R.r' : ℝ) ≤ E.Z ^ 3 := by
    have hS := (hReductionEstimate p hp).2.1
    rw [hP] at hS
    have hOneLeUpsilonPowFour : 1 ≤ E.Υ ^ 4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (NeZero.ne _))
    have hQq : (Q : ℝ) ^ R.r' ≤ Support2.q := by
      have : Q ^ R.r' ≤ Support2.q := le_trans (Nat.le_mul_of_pos_right _ hOneLeUpsilonPowFour) hS
      exact_mod_cast this
    have hOneLeLogQ : 1 ≤ Real.log Q := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      have : (5 : ℝ) ≤ Q := by exact_mod_cast R.hFiveLeQ
      linarith
    have hr : (R.r' : ℝ) ≤ 2 * Support2.x ^ 2 := by
      have h1 : (R.r' : ℝ) * Real.log Q ≤ Real.log Support2.q := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hQq
      have h2 := Support2.log_two_mul_cube_le
      nlinarith [Nat.cast_nonneg (α := ℝ) R.r']
    have h4 : 2 * Support2.x ^ 2 ≤ E.Z := by
      have h := one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ R.q₀)
      nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg Support2.x)]
    calc (R.r' : ℝ) ≤ E.Z := le_trans hr h4
      _ ≤ E.Z ^ 3 := le_self_pow₀ hOneLeZ (by norm_num)
  have hLApplied := (hL E (hEBound.mono (le_trans (le_max_right _ _) hc)) R.pieceBlock Support2.exponentBound Support2.q R.q' X blockPoints (hXCondition X blockPoints hXAux)
    R.r' Support2.twiceSquareScale hParamNonneg hLowerLeA hdvd hRPrimeLeZCube (E.weightLevelSet (E.flat Support2.a₀ (R.S (.inr bi)))) (.inr bi) hFlatCondition).2
  have hEvalEq : E.reducedPairPartition R.pieceBlock (E.P ^ R.r') X blockPoints = R.jointCoordinatePartition X blockPoints := by rw [hP]; rfl
  rw [hEvalEq] at hLApplied
  have hIndexCardPos : (0 : ℝ) < (Fintype.card R.ComponentIndex2 : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨.inr bi⟩)
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hParamLeZ : (Support2.exponentBound : ℝ) ≤ E.Z := (id hAuxBound14).2.1
  have hPointValueLeZA : Support2.scaledWeightPerPrime p.1 ≤ E.Z * Support2.a₀ := by
    unfold ZeroDensityData.scaledWeightPerPrime
    have hPQ : ((p.1.1.P : ℕ) : ℝ) = Q := by exact_mod_cast hP
    rw [hPQ, div_le_iff₀ (by linarith)]
    calc (Support2.exponentBound : ℝ) * Support2.a₀ ≤ E.Z * Support2.a₀ := mul_le_mul_of_nonneg_right hParamLeZ ha₀
      _ ≤ E.Z * Support2.a₀ * Q := le_mul_of_one_le_right (mul_nonneg hZPos.le ha₀) hOneLeQ
  have hXPowNonneg : 0 ≤ Support2.x ^ (-8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hI : (1 : ℝ) ≤ Support2.I := by exact_mod_cast R.I_pos
  have hBetaInvZCubeLe : E.g.β * (E.Z ^ 3)⁻¹ ≤ Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ComponentIndex2 : ℝ)) := by
    have hBetaInvZSqLe : E.g.β * (E.Z ^ 2)⁻¹ ≤ Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) / 2 / (Fintype.card R.ComponentIndex2 : ℝ) := by
      rw [le_div_iff₀ hIndexCardPos]; linarith [hPointAux]
    have hBetaInvZCubeEq : E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := by ring
    have hPointValueDivZLe : Support2.scaledWeightPerPrime p.1 / E.Z ≤ Support2.I * Support2.a₀ := by
      rw [div_le_iff₀ hZPos]
      nlinarith [le_mul_of_one_le_left ha₀ hI, mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha₀ hI) hZPos.le]
    have hXPowDivCardNonneg : 0 ≤ Support2.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ComponentIndex2 : ℝ)) := by positivity
    calc E.g.β * (E.Z ^ 3)⁻¹ = E.g.β * (E.Z ^ 2)⁻¹ / E.Z := hBetaInvZCubeEq
      _ ≤ Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) / 2 / (Fintype.card R.ComponentIndex2 : ℝ) / E.Z := div_le_div_of_nonneg_right hBetaInvZSqLe hZPos.le
      _ = Support2.scaledWeightPerPrime p.1 / E.Z * (Support2.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ComponentIndex2 : ℝ))) := by ring
      _ ≤ Support2.I * Support2.a₀ * (Support2.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ComponentIndex2 : ℝ))) := mul_le_mul_of_nonneg_right hPointValueDivZLe hXPowDivCardNonneg
      _ = Support2.I * Support2.a₀ * Support2.x ^ (-8 : ℝ) / (2 * (Fintype.card R.ComponentIndex2 : ℝ)) := by ring
  have hR : E.S = R.chain2 p.1 := rfl
  have hℛ : E.ℛ = R.ℛ := rfl
  rw [hR, hℛ] at hLApplied
  exact le_trans (neg_le_neg hBetaInvZCubeLe) hLApplied

end ZetaTheory.SectorPieceBounds

end
