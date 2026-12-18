/- Reading edition
Under a band approximation hypothesis, produces constants and thresholds so that for
large x and suitable η, n, block approximation data with a controlled approximant whose
error term is at most n^(−C₃) plus x^(−A₁/3) yield a stage expansion. The error bound
and the controlled approximation are hypotheses, not conclusions.
-/

module

public import P.Zeta.G.GridCountDensityLowerBound
public import P.Zeta.S.SplitIndexTranslationTransfer
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.R.ReplicatedWideProfileExpansion
public import P.Zeta.W.WideProfileReplicationEstimates
public import P.Zeta.P.PowerScaleDefectConstruction
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.B.BaseParameterMonotonicity
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.B.BitLengthBudget
public import P.Zeta.A.ApproximationErrorBudget
public import P.Zeta.P.PowerParameterBudget
public import P.Zeta.S.SegmentHeightEstimate
public import P.Zeta.D.DepthAndLogSquareBounds
public import P.Zeta.S.SegmentGrowthAndCountingEstimates
public import P.Zeta.W.WeightSplittingAndTaperedBlocks
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.S.ScaledEnergyAndRoundingSupport

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.IndexSize

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

set_option maxHeartbeats 800000 in
theorem uniform_band_approximation_construction (hH : BandApproximantExists) : ∃ (threshold : ℕ) (C₃ : ℝ), 0 < C₃ ∧ ∀ ce : ℕ, threshold ≤ ce →
    ∀ β₀ cr delta2 : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < cr → 0 < delta2 → ∃ C : ℝ, 0 < C ∧
    ∀ (ϑ C' A'' : ℝ) (cg : ℕ), 0 < ϑ → ∃ A₁ h₁ : ℝ, 20 ≤ A₁ ∧ 0 < h₁ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ),
    ∀ B : ℝ, ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₁) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] (stepFamily : Φ × Fin (r + 1) → WeightSystem) (eq eq₁ G' : ℕ),
      cr * n ≤ r → r ≤ n → (Fintype.card Φ : ℝ) ≤ x ^ a → (G' : ℝ) ≤ C' * Real.log x →
      (n : ℝ) * Real.log x ^ 3 / 2 ≤ eq → (eq : ℝ) ≤ 2 * n * Real.log x ^ 3 → eq₁ ≤ eq →
      (eq : ℝ) - eq₁ ≤ delta2 * n →
    ∃ (h₀ M' baseOffset2 : ℕ), 1 ≤ M' ∧ ((segmentCount (reducedBeta β₀) r h₀ * M' : ℕ) : ℝ) ≤ x ^ a' ∧
      10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ ∧ ((baseOffset2 + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 ∧
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h : ℝ), ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → sc.n = n →
      (r + 1) * Real.log 5 + cg * Real.log sc.T ≤ ((baseOffset2 : ℝ) - 1) * Real.log 2 ∧
      ∀ (E D R o ν U δ δ₁ errorTerm5 : ℝ)
        (S : BlockApproximationData w sc h η (reducedBeta β₀) r Φ (2 ^ eq) (2 ^ eq₁) stepFamily ⌊Real.log (x ^ (-A₁)) / η⌋
          D R o ν (3 * n * Real.log sc.Y) U δ δ₁
          (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))))
        (ζ : ∀ α : Φ × Fin (r + 1), CellStableFamily w sc (2 ^ eq) ((stepFamily α).toBoundedStep h η)),
        0 ≤ E → E ≤ (n : ℝ) ^ 3 →
        D ≤ h * (∑ α, WeightSystem.wt (stepFamily α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
          delta2 * h * Fintype.card (Φ × Fin (r + 1)) * (E + n ^ 2) →
        R ≤ x * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) → o ≤ sc.T ^ (-(13 / 20 : ℝ)) →
        ν ≤ Real.sqrt (delta2 * r * Fintype.card (Φ × Fin (r + 1))) →
        sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
        δ ≤ x ^ (-(A₁ / 4)) → δ₁ ≤ x ^ (-(A₁ / 4)) →
        (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) → errorTerm5 ≤ (n : ℝ) ^ (-C₃) + x ^ (-(A₁ / 3)) →
        ControlledApprox S.y (StructuralData.stack fun α => (ζ α).toStructuralData) (errorTerm5 * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
        Nonempty (StageExpansion w sc h η r (Λ := Fin (segmentCount (reducedBeta β₀) r h₀) × Fin M')
          (fun α => segmentOutput η (reducedBeta β₀) r h₀ α.1) (fun s => baseOffset2 + (G' + 1) * s)
          (C * (E + n ^ 2 * Real.log n)) n (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-A''))) := by
  obtain ⟨cFirst, kLeft, hP⟩ := Sieve.exists_replicated_wide_expansion hH
  obtain ⟨cMiddle, kRight, hMiddleAux, hRightAux, hL⟩ := Sieve.wide_profile_replication_estimate hH
  obtain ⟨cFinal, hF⟩ := Sieve.admissibleDefect_scale_consequences (max kLeft kRight + 10 ^ 8)
  refine ⟨max cFirst (max cMiddle cFinal), 3, by norm_num, fun ce hce β₀ cr delta2 hβ₀ hBetaZeroLe hCrPos hDeltaPos => ?_⟩
  have hcFirstLe : cFirst ≤ ce := le_trans (le_max_left _ _) hce
  have hcMiddleLe : cMiddle ≤ ce := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce
  have hcLastLe : cFinal ≤ ce := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce
  have hβ : 0 < reducedBeta β₀ := lt_min (by linarith) (by norm_num)
  obtain ⟨CP, hCPAux, hCPBound, hP'⟩ := hP ce hcFirstLe (reducedBeta β₀) delta2 hβ hDeltaPos
  obtain ⟨cL, hL'⟩ := hL ce hcMiddleLe
  obtain ⟨cF, hF'⟩ := hF ce hcLastLe
  refine ⟨hMiddleAux * (CP + 1), by positivity, fun ϑ C' A'' cg hVarthetaPos => ?_⟩
  set K : ℕ := max kLeft kRight + 10 ^ 8 with hK
  set A : ℝ := |A''| + 4 with hA
  have hFourLeA : 4 ≤ A := by have := abs_nonneg A''; linarith
  set A₁ : ℝ := 30 * A + 40 with hA₁
  refine ⟨A₁, K * (A₁ + 2) + 20 * A + 20, by linarith, by positivity, fun a => ?_⟩
  set b : ℝ := |a| + A₁ + 2 * A + 10 with hb
  set cS : ℕ := max hCPAux (max (cL * 2100) (max cF cg)) + 1 with hCSDef
  refine ⟨|a| + 10 + b * 10 ^ 7, cS * ⌈b⌉₊, fun B => ?_⟩
  obtain ⟨xMin, hXMin, hS⟩ := Sieve.eventually_admissibleDefect_rpow K cS ϑ (100 * (6 * A + 8)) B hVarthetaPos
    (le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) _)) (Nat.le_add_left 1 _)
  set β : ℝ := reducedBeta β₀ with hBetaDef
  have hBetaSmall : β ≤ 1 / 500 := min_le_right _ _
  have hBetaThird : β ≤ β₀ / 3 := min_le_left _ _
  have hBaseLeCS : hCPAux ≤ cS := Nat.le_succ_of_le (le_max_left _ _)
  have hScaledLeCS : cL * 2100 ≤ cS := Nat.le_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
  have hcF : cF ≤ cS :=
    Nat.le_succ_of_le (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hcg : cg < cS :=
    Nat.lt_succ_of_le (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hBaseLeK : kLeft ≤ K := (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hkRightLe : kRight ≤ K := (le_max_right _ _).trans (Nat.le_add_right _ _)
  set Λ : ℝ := 10 ^ 6 / β₀ + 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + delta2 + CP + |a| + A + 1) with hLambdaDef
  obtain ⟨x₁, hx₁, hN⟩ := SegmentGrowthBounds.exists_log_six_growth_threshold Λ ϑ (10 ^ 4 * (CP + 1)) hVarthetaPos
  refine ⟨max (max xMin x₁) 1, le_max_right _ _, fun x hx η hη hEtaUpper n hn hn' r Φ _ _ _ stepFamily eq eq₁ G'
    hrLower2 hrn hΦ hG' heq heq' hEqOneLe hEqGap => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hxS : xMin ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  obtain ⟨hLambdaLeX, hLambdaLeLogX, hParamBound4, hParamAux, hParamLast⟩ :=
    hN x (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
  have hOneDivBetaPos : 0 < 1 / β := one_div_pos.mpr hβ
  have hTenThousandDivBetaPos := div_pos (by norm_num : (0 : ℝ) < 10 ^ 4) hβ
  have hMillionDivBetaZeroPos := div_pos (by norm_num : (0 : ℝ) < 10 ^ 6) hβ₀
  have hB0 := abs_nonneg B
  have hAbsCNonneg := abs_nonneg C'
  have ha0 := abs_nonneg a
  have hMillionDivBetaZeroLeLambda : 10 ^ 6 / β₀ ≤ Λ := by
    rw [hLambdaDef]; linarith only [hTenThousandDivBetaPos, hB0, hAbsCNonneg, ha0, hDeltaPos, hCPBound, hFourLeA]
  have hTenThousandDivBetaLeLambda : 10 ^ 4 / β ≤ Λ := by
    rw [hLambdaDef]; linarith only [hMillionDivBetaZeroPos, hB0, hAbsCNonneg, ha0, hDeltaPos, hCPBound, hFourLeA]
  have hScaledSumLeLambda : 10 ^ 4 * (|B| + |C'| + delta2 + CP + |a| + A + 1) ≤ Λ := by
    rw [hLambdaDef]; linarith only [hTenThousandDivBetaPos, hMillionDivBetaZeroPos]
  have hLambdaLarge : 10 ^ 4 / β + 10 ^ 4 * (|B| + |C'| + delta2 + CP + |a| + A + 1) ≤ Λ := by
    rw [hLambdaDef]; linarith only [hMillionDivBetaZeroPos]
  have hDivBetaPos : 0 < 300 / β := div_pos (by norm_num) hβ
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hTenThousandLeLogX : 10 ^ 4 ≤ Real.log x := by linarith only [hLambdaLeLogX, hScaledSumLeLambda, hB0, hAbsCNonneg, ha0, hDeltaPos, hCPBound, hFourLeA]
  have hTenThousandLeX : 10 ^ 4 ≤ x := by linarith only [hLambdaLeX, hScaledSumLeLambda, hB0, hAbsCNonneg, ha0, hDeltaPos, hCPBound, hFourLeA]
  have hPL : 3 * |B| + |C'| + delta2 + 300 / β + 30 ≤ Real.log x := by
    have hThreeHundredDivBetaLe : 300 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [hLambdaLeLogX, hLambdaLarge, hThreeHundredDivBetaLe, hB0, hAbsCNonneg, ha0, hDeltaPos, hCPBound, hFourLeA]
  have hSixtyTwoDivBetaLeX : 62 / β ≤ x := by
    have : 62 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, hTenThousandDivBetaLeLambda, hLambdaLeX]
  have hxr : ∀ p : ℝ, 0 ≤ x ^ p := fun p => Real.rpow_nonneg hx0.le p
  have hxn : ∀ m : ℕ, x ^ (m : ℝ) = x ^ m := fun m => Real.rpow_natCast x m
  have hmono : ∀ p q : ℝ, p ≤ q → x ^ p ≤ x ^ q := fun p q h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hpn : ∀ (m : ℕ) (q : ℝ), (m : ℝ) ≤ q → x ^ m ≤ x ^ q := fun m q h => by
    rw [← hxn m]; exact hmono _ _ h
  have hRpowMulPow : ∀ (p : ℝ) (m : ℕ), x ^ p * x ^ m = x ^ (p + m) := fun p m => by
    rw [← hxn m, ← Real.rpow_add hx0]
  have hxLeRpow : ∀ q : ℝ, 1 ≤ q → x ≤ x ^ q := fun q h => by
    have := hpn 1 q (by exact_mod_cast h); simpa using this
  have hLogXSixthLeX : Real.log x ^ 6 ≤ x := by
    have h1 := hmono (1 / 2) 1 (by norm_num)
    rw [Real.rpow_one] at h1
    have hLogXSixthNonneg := pow_nonneg hLogXNonneg 6
    nlinarith only [h1, hParamLast, hLogXSixthNonneg, hCPBound]
  have hnx : (n : ℝ) ≤ x := hn'.trans (by simpa using hmono (0.95 : ℝ) 1 (by norm_num))
  have hTenThousandLeN : 10 ^ 4 ≤ (n : ℝ) := by linarith only [hParamBound4, hn, hScaledSumLeLambda, hB0, hAbsCNonneg, ha0, hDeltaPos, hCPBound, hFourLeA]
  have hCastRLeN : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hSegmentDegreeUpper : (segmentDegree β r : ℝ) ≤ 60 * n / β + 1 := (SegmentGrowthBounds.ceil_sixty_mul_div_beta_bounds hβ hBetaSmall hTenThousandLeX hSixtyTwoDivBetaLeX hnx hCastRLeN).1
  have hWidthSuccLe : (segmentDegree β r : ℝ) + 1 ≤ x ^ 2 := (SegmentGrowthBounds.ceil_sixty_mul_div_beta_bounds hβ hBetaSmall hTenThousandLeX hSixtyTwoDivBetaLeX hnx hCastRLeN).2
  have hr1 : (r : ℝ) + 1 ≤ 2 * x := by linarith only [hCastRLeN, hnx, hTenThousandLeX]
  have hCardPhiLeXPowAbsA : (Fintype.card Φ : ℝ) ≤ x ^ |a| := hΦ.trans (hmono _ _ (le_abs_self a))
  have hG'' : (G' : ℝ) ≤ |C'| * Real.log x := hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hLogXNonneg)
  obtain ⟨k, hTwoPowKLe, hLtTwoPowSuccK⟩ := exists_nat_pow_near (Real.one_le_rpow hx1 (by linarith : (0 : ℝ) ≤ 2 * A + 2))
    (by norm_num : (1 : ℝ) < 2)
  set h₀ : ℕ := k + 1 with hh₀
  set Θ : ℝ := x ^ b with hThetaEq3
  have hThetaNonneg2 : 0 ≤ Θ := Real.rpow_nonneg hx0.le _
  set N₂ : ℕ := ⌈Θ ^ 450⌉₊ with hN₂
  set N₃ : ℕ := ⌈(Θ ^ 2100) ^ 300⌉₊ with hN₃
  set N₄ : ℕ := ⌈(Θ ^ 2100) ^ 700⌉₊ with hNFour
  have hXLeTheta : x ≤ Θ := hxLeRpow b (by linarith only [ha0, hFourLeA])
  have hThetaLarge : 10 ^ 4 ≤ Θ := le_trans hTenThousandLeX hXLeTheta
  have hThetaPos : 0 < Θ := Real.rpow_pos_of_pos hx0 _
  have hOneLeTheta : 1 ≤ Θ := by linarith only [hThetaLarge]
  have h2h : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2) := by rw [hh₀, pow_succ]; linarith only [hTwoPowKLe]
  have hNTwoLeThetaPow : (N₂ : ℝ) ≤ 2 * Θ ^ 450 := SegmentGrowthBounds.nat_ceil_le_twice (one_le_pow₀ hOneLeTheta)
  have hNThreeBound : (N₃ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 300 := SegmentGrowthBounds.nat_ceil_le_twice (one_le_pow₀ (one_le_pow₀ hOneLeTheta))
  have hNFourBound : (N₄ : ℝ) ≤ 2 * (Θ ^ 2100) ^ 700 := SegmentGrowthBounds.nat_ceil_le_twice (one_le_pow₀ (one_le_pow₀ hOneLeTheta))
  have hCardProductOne : 1 ≤ Fintype.card Φ * N₂ * N₃ * N₄ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos Fintype.card_pos (Nat.ceil_pos.mpr (pow_pos hThetaPos _)))
      (Nat.ceil_pos.mpr (pow_pos (pow_pos hThetaPos _) _))) (Nat.ceil_pos.mpr (pow_pos (pow_pos hThetaPos _) _))
  have hCardProductBound : ((segmentCount β r h₀ * (Fintype.card Φ * N₂ * N₃ * N₄) : ℕ) : ℝ) ≤ x ^ (|a| + 10 + b * 10 ^ 7) :=
    SegmentGrowthBounds.segment_index_product_le_rpow (w := segmentDegree β r) (c := Fintype.card Φ) hTenThousandLeX (by linarith only [hFourLeA]) hThetaEq3
      (by linarith only [ha0, hFourLeA, hA₁]) hWidthSuccLe h2h hCardPhiLeXPowAbsA hNTwoLeThetaPow hNThreeBound hNFourBound
  have hTwoPowLower : 10 ^ 6 / β₀ ≤ (2 : ℝ) ^ h₀ := by
    have := hxLeRpow (2 * A + 2) (by linarith only [hFourLeA]); linarith only [this, hLtTwoPowSuccK, hMillionDivBetaZeroLeLambda, hLambdaLeX]
  have hCountLeLogCube : ((6 * n + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 :=
    SegmentGrowthBounds.power_bound (by linarith only [hPL, hB0, hDeltaPos, hDivBetaPos]) (by linarith only [hTenThousandLeLogX]) hrn hG''
  refine ⟨h₀, Fintype.card Φ * N₂ * N₃ * N₄, 6 * n, hCardProductOne, hCardProductBound, hTwoPowLower, hCountLeLogCube, fun w sc h hScaleBounds hScNEq => ?_⟩
  subst hScNEq
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ (by linarith only [hHundredLeT])).trans hScaleBounds.hPowLeH
  have hHPos : (0 : ℝ) < h := by linarith only [hOneLeH]
  have hb₀ : (2 : ℝ) ≤ A₁ + 2 := by linarith only [hFourLeA, hA₁]
  have hAOneAddTwoLeB : A₁ + 2 ≤ b := by linarith only [ha0, hFourLeA, hA₁]
  have hab : a ≤ b := by linarith only [le_abs_self a, hFourLeA, hA₁]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast le_trans (by norm_num) (Nat.le_add_left (10 ^ 8) (max kLeft kRight))
  have hKA : A₁ + 2 ≤ (K : ℝ) * (A₁ + 2) := by nlinarith only [hK1, hFourLeA, hA₁]
  have hEtaLeNegPow : η ≤ x ^ (-((K : ℝ) * (A₁ + 2))) :=
    hEtaUpper.trans (hmono _ _ (by linarith only [hFourLeA]))
  have hW : (Fintype.card (GridParameters Φ β r) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) * ((segmentDegree β r : ℝ) + 1) := by
    simp only [GridParameters, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hValidScaleCard : (Fintype.card (GridParameters Φ β r) : ℝ) ≤ x ^ b := by
    rw [hW]; exact SegmentGrowthBounds.card_le_pow_two_of_fixed_squares hTenThousandLeX hCardPhiLeXPowAbsA hr1 hWidthSuccLe (by linarith only [hFourLeA, hA₁])
  obtain ⟨hSt, hScaleEstimates⟩ := hS (ce := ce) (b₀ := A₁ + 2) (b := b) (a := a) (M := Fintype.card (GridParameters Φ β r))
    hxS hScaleBounds hn hn' hb₀ hAOneAddTwoLeB hab hη hEtaLeNegPow hValidScaleCard
  obtain ⟨hScaleOk, heF, hTLeH, hHTLeLo, hLoLeY, hScaleBound, hRadius, hEtaLower, hScaleAux, hScaleLast⟩ :=
    hF' hx1 (Sieve.admissibleDefect.mono hx1 hcF le_rfl le_rfl hSt)
  have hn1 : 1 ≤ sc.n := by exact_mod_cast (show (1 : ℝ) ≤ sc.n by linarith only [hTenThousandLeN])
  set k₀ : ℤ := ⌊Real.log (x ^ (-A₁)) / η⌋ with hkFloor
  set M₀ : ℕ := Fintype.card (Φ × Fin (r + 1)) with hMZeroDef
  set δ' : ℝ := x ^ (-(A₁ / 4)) with hDeltaPrimeDef
  refine ⟨?_, fun E D R o ν U δ δ₁ errorTerm5 S ζ hENonneg hE hD hR ho hν hU hU' hδ hδ₁ hζ hErrorTermBound hApprox => ?_⟩
  · exact SegmentGrowthBounds.log_five_add_log_t_le_log_two hrn hTenThousandLeN hHundredLeT (Real.log_le_log (by linarith only [hHundredLeT]) hTLeH) hcg.le hSt.hLogHTLeN
  set errorPosPart : ℝ := max errorTerm5 0 with hErrorMax
  obtain ⟨S', hS'⟩ := ZetaTheory.Base.BlockApproximationData.mono S hD hR ho hν le_rfl le_rfl hδ hδ₁ le_rfl le_rfl
  have hStackApprox2 : ControlledApprox S'.y (StructuralData.stack fun α => (ζ α).toStructuralData) (errorPosPart * Real.sqrt M₀) := by
    rw [hS']
    intro X hX
    exact (hApprox X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hEtaPos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη
  have hEtaLeInvX : η ≤ x⁻¹ := by
    refine hEtaUpper.trans ?_
    rw [← Real.rpow_neg_one]
    exact hmono _ _ (by linarith only [hKA, hFourLeA, hA₁])
  have hInvXLeHundredth : x⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith only [hTenThousandLeX])
  have hEtaLeOne : η ≤ 1 := by linarith only [hEtaLeInvX, hInvXLeHundredth]
  have hEtaLeBetaDivHundred : η ≤ β / 100 := by
    have h1 : 100 / β ≤ x := le_trans (div_le_div_of_nonneg_right (by norm_num) hβ.le) (hTenThousandDivBetaLeLambda.trans hLambdaLeX)
    have h2 : x⁻¹ ≤ (100 / β)⁻¹ := inv_anti₀ (div_pos (by norm_num) hβ) h1
    rw [inv_div] at h2; exact hEtaLeInvX.trans h2
  have hOneLeR : 1 ≤ r := by
    have h1 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos hCrPos (by linarith only [hTenThousandLeN])) hrLower2
    have : 0 < r := by exact_mod_cast h1
    omega
  have hkNonpos : k₀ ≤ 0 := by
    apply Int.floor_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hEtaPos.le
    rw [Real.log_rpow hx0]; nlinarith only [hLogXNonneg, hFourLeA, hA₁]
  have hParameterSet : SieveParams.ParameterSet h η β r k₀ := ⟨hHPos, hβ, by linarith only [hBetaSmall], hEtaPos, hEtaLeBetaDivHundred, hOneLeR, hkNonpos⟩
  have hxA : x ≤ x ^ (A₁ + 2) := hxLeRpow _ (by linarith only [hFourLeA, hA₁])
  have hXSqLeXPowAOneAddTwo : x ^ 2 ≤ x ^ (A₁ + 2) := hpn 2 _ (by push_cast; linarith only [hFourLeA, hA₁])
  have hWidthLePow : (segmentDegree β r : ℝ) ≤ x ^ (A₁ + 2) := by linarith only [hWidthSuccLe, hXSqLeXPowAOneAddTwo]
  have hInvBetaLePow : 1 / β ≤ x ^ (A₁ + 2) := by
    have : 1 / β ≤ 10 ^ 4 / β := div_le_div_of_nonneg_right (by norm_num) hβ.le
    linarith only [this, hTenThousandDivBetaLeLambda, hLambdaLeX, hxA]
  have hExpNegLePow : Real.exp (-(k₀ * η)) ≤ x ^ (A₁ + 2) :=
    DepthBounds2.exp_floor_log_bound (by linarith only [hTenThousandLeX]) (by linarith only [hFourLeA, hA₁]) hEtaPos hEtaLeOne
  have hMZeroCast : (M₀ : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [hMZeroDef]; simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hMZeroOne : (1 : ℝ) ≤ M₀ := by
    have h1 : (1 : ℝ) ≤ Fintype.card Φ := by exact_mod_cast Fintype.card_pos (α := Φ)
    rw [hMZeroCast]; nlinarith only [h1, Nat.cast_nonneg (α := ℝ) r]
  have hMZeroBound : (M₀ : ℝ) ≤ x ^ |a| * (2 * x) := by
    rw [hMZeroCast]; exact mul_le_mul hCardPhiLeXPowAbsA hr1 (by positivity) (hxr _)
  have hxSqrtMLe : x * Real.sqrt M₀ ≤ Θ := SegmentGrowthBounds.sqrt_product_le_pow hTenThousandLeX hMZeroOne hMZeroBound (by linarith only [hFourLeA, hA₁])
  have hEqLeXSq : (eq : ℝ) ≤ x ^ 2 := SegmentGrowthBounds.le_sq_of_le_twice_log_cube (by linarith only [hTenThousandLeLogX]) hLogXSixthLeX (Nat.cast_nonneg _) hnx heq'
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hEqMulLogTwoLeXSq : (eq : ℝ) * Real.log 2 ≤ x ^ 2 :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne).trans hEqLeXSq
  have hEqLogTwoLe : (eq : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) := hEqMulLogTwoLeXSq.trans hXSqLeXPowAOneAddTwo
  have hDeltaPrimeSmall : δ' ≤ 1 / 100 := SegmentGrowthBounds.neg_rpow_le_one_div_hundred (by linarith only [hTenThousandLeX]) (by linarith only [hFourLeA, hA₁])
  have hErrorLeOne2 : errorPosPart ≤ 1 := by
    have hnr : (sc.n : ℝ) ^ (-3 : ℝ) ≤ 1 / 100 := SegmentGrowthBounds.neg_rpow_le_one_div_hundred (by linarith only [hTenThousandLeN]) (by norm_num)
    have hx3 : x ^ (-(A₁ / 3)) ≤ 1 / 100 := SegmentGrowthBounds.neg_rpow_le_one_div_hundred (by linarith only [hTenThousandLeX]) (by linarith only [hFourLeA, hA₁])
    exact max_le (by linarith only [hErrorTermBound, hnr, hx3]) zero_le_one
  have hStepWeightNonneg : ∀ α, 0 ≤ WeightSystem.wt (stepFamily α) η r 0 ⌈Real.log 1.9 / η⌉ := fun α => BlockApproximation.wt_nonneg _ hEtaPos.le _ _ _
  have hStepFamilyEstimate := SegmentGrowthBounds.sum_grid_weights_le_card_mul_five_x stepFamily (fun α j k => (S.depthBound α j k).trans (ScaledProfileEstimates.roundingExcess_le_one _ _ _ _ _ _))
    (c := 1.9) hEtaPos hEtaLeOne (by norm_num) (by norm_num) (hCastRLeN.trans hnx)
  have hS0 : 0 ≤ ∑ α, WeightSystem.wt (stepFamily α) η r 0 ⌈Real.log 1.9 / η⌉ := Finset.sum_nonneg fun α _ => hStepWeightNonneg α
  have hFiveAddTwiceDeltaLeX : 5 + 2 * delta2 ≤ x := by linarith only [hScaledSumLeLambda, hLambdaLeX, hB0, hAbsCNonneg, ha0, hCPBound, hFourLeA, hDeltaPos]
  have hFiveAddTwiceCPLeX : 5 + 2 * CP ≤ x := by linarith only [hScaledSumLeLambda, hLambdaLeX, hB0, hAbsCNonneg, ha0, hCPBound, hFourLeA, hDeltaPos]
  have hWeightExprNonneg : 0 ≤ h * (∑ α, WeightSystem.wt (stepFamily α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      delta2 * h * M₀ * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg hHPos.le hS0) (by positivity))
      (mul_nonneg (mul_nonneg (mul_nonneg hDeltaPos.le hHPos.le) (Nat.cast_nonneg _)) (by positivity))
  have hWeightExprBound : h * (∑ α, WeightSystem.wt (stepFamily α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      delta2 * h * M₀ * (E + sc.n ^ 2) ≤ h * Θ := by
    exact SegmentHeightBounds.weighted_growth_bound hx1 hHPos.le hDeltaPos.le hS0 hStepFamilyEstimate hMZeroBound (by positivity) hEqMulLogTwoLeXSq hENonneg hE hnx hFiveAddTwiceDeltaLeX
      (SegmentGrowthBounds.pow_le_pow_add_two hTenThousandLeX (by linarith only [hFourLeA, hA₁]))
  obtain ⟨hEqEstimate, hEqEstimateMid, hEqEstimateLast⟩ := BitBudget.dyadic_exponent_lower_bounds (Y := sc.Y) (w := segmentDegree β r) hβ hDeltaPos hPL hTenThousandLeLogX hn1 hrn hSegmentDegreeUpper
    hG'' heq hEqOneLe hEqGap hScaleBounds.hLogBound18
  have hReducedEqLe : eq₁ - 3 * segmentDegree β r - 9 * sc.n ≤ eq := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hEqOneLe)
  obtain ⟨hPowerEstimate4, hPowerEstimateMid, hPowerEstimateNext, hPowerEstimateLast⟩ := ErrorBudget.error_bound_chain (A₁ := A₁) (h₁ := (K : ℝ) * (A₁ + 2) + 20 * A + 20)
    (CP := CP) (errorTerm5 := errorPosPart) (eq := eq) (eA := eq₁ - 3 * segmentDegree β r - 9 * sc.n) hFourLeA hA₁
    (by nlinarith only [hKA, hFourLeA, hA₁]) (by nlinarith only [hKA, hFourLeA, hA₁]) hCPBound hTenThousandLeX hEtaPos hEtaUpper hn1 hnx hLogXNonneg hLogXSixthLeX
    (hParamAux.trans hn) heq' hReducedEqLe hLtTwoPowSuccK h2h (le_max_right _ _)
    (max_le hErrorTermBound (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hxr _)))
  obtain ⟨hParams2⟩ := hP' (bound12 := x ^ (A₁ + 2)) (Θ := Θ) (k₀ := k₀) hx1
    (Sieve.admissibleDefect.mono hx1 hBaseLeCS hBaseLeK le_rfl hSt) hParameterSet hWidthLePow hInvBetaLePow hExpNegLePow S' ζ hζ hStackApprox2 hU hU'
    (by positivity) hxSqrtMLe (Real.rpow_nonneg (by linarith only [hHundredLeT]) _) le_rfl hrn hEqLogTwoLe
    (Real.rpow_nonneg hx0.le _) hDeltaPrimeSmall (Real.rpow_nonneg hx0.le _) hDeltaPrimeSmall (le_max_right _ _) hErrorLeOne2 hENonneg hE
    hWeightExprNonneg hWeightExprBound le_rfl (Real.sqrt_nonneg _) le_rfl hEqOneLe hEqGap hEqEstimate hPowerEstimate4
  set eA : ℕ := eq₁ - 3 * segmentDegree β r - 9 * sc.n with heLeA
  have hCardParamsFinEq : (Fintype.card (GridParameters Φ β r × Fin N₂) : ℝ) = Fintype.card (GridParameters Φ β r) * N₂ := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCardParamsFinLeThetaPow : (Fintype.card (GridParameters Φ β r × Fin N₂) : ℝ) ≤ 2 * Θ ^ 451 := by
    rw [hCardParamsFinEq]
    calc (Fintype.card (GridParameters Φ β r) : ℝ) * N₂ ≤ Θ * (2 * Θ ^ 450) :=
          mul_le_mul hValidScaleCard hNTwoLeThetaPow (Nat.cast_nonneg _) hThetaNonneg2
      _ = 2 * Θ ^ 451 := by ring
  have hNTwoPos : 1 ≤ N₂ := Nat.ceil_pos.mpr (pow_pos hThetaPos _)
  have hNThreeLower : (Θ ^ 2100) ^ 300 ≤ N₃ := Nat.le_ceil _
  have hNFourLower : (Θ ^ 2100) ^ 700 ≤ N₄ := Nat.le_ceil _
  have hTwoPowLe3 : 2 * Θ ^ 451 ≤ Θ ^ 452 := by
    rw [pow_succ]; nlinarith only [hThetaLarge, pow_nonneg hThetaNonneg2 451]
  have hCardLe13 : (Fintype.card (GridParameters Φ β r × Fin N₂) : ℝ) ≤ Θ ^ 2100 :=
    hCardParamsFinLeThetaPow.trans (hTwoPowLe3.trans (pow_le_pow_right₀ hOneLeTheta (by norm_num)))
  have hDefectBound : Sieve.admissibleDefect ce cL kRight B x (x ^ (A₁ + 2)) (Θ ^ 2100) sc h η
      (Fintype.card (GridParameters Φ β r × Fin N₂)) :=
    Sieve.admissibleDefect.pow hx1 (by norm_num) hCardLe13 (Sieve.admissibleDefect.mono hx1 hScaledLeCS hkRightLe le_rfl hSt)
  have heALeSq : (eA : ℝ) ≤ x ^ 2 := (by exact_mod_cast hReducedEqLe : (eA : ℝ) ≤ eq).trans hEqLeXSq
  obtain ⟨hPartialSum, hPartialBound⟩ := SegmentGrowthBounds.dyadic_power_upper_and_lower_bounds (b := b) hTenThousandLeX (by linarith only [hFourLeA]) (by linarith only [ha0, hFourLeA, hA₁])
    h2h hLtTwoPowSuccK (hCastRLeN.trans hnx) heALeSq
  have hOneLeLogHT : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (mul_pos hHPos (by linarith only [hHundredLeT]))]
    nlinarith only [Real.exp_one_lt_d9, hOneLeH, hHundredLeT]
  have hLogLeN : 100 * ((h₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
    DepthBounds2.scaled_succ_exponent_le hTwoPowKLe hFourLeA (by linarith only [hTenThousandLeLogX]) hOneLeLogHT hScaleEstimates
  have hNThreeUpper2 : (N₃ : ℝ) ≤ (Θ ^ 2100) ^ 301 := by
    have hY : 2 ≤ Θ ^ 2100 := le_trans (by linarith only [hThetaLarge]) (le_self_pow₀ hOneLeTheta (by norm_num))
    rw [pow_succ]; nlinarith only [hNThreeBound, hY, pow_nonneg (pow_nonneg hThetaNonneg2 2100) 300]
  obtain ⟨hFirstBound5, hSecondBound5, hThirdBound⟩ := PowerBudget.power_budget_estimates hThetaLarge hHundredLeT (Nat.le_add_left _ _) hScaleAux hNThreeBound hNFourBound
  have hLogSqLeN : (100 * Real.log sc.T) ^ 2 ≤ sc.n :=
    DepthBounds2.log_square_le_of_size hHundredLeT hTLeH (by linarith only [hTenThousandLeLogX]) hFourLeA hScaleEstimates
  have heALogLe : (eA : ℝ) * Real.log 2 ≤ x ^ (A₁ + 2) :=
    (mul_le_mul_of_nonneg_right heALeSq (Real.log_nonneg (by norm_num))).trans
      ((mul_le_of_le_one_right (by positivity) hLogTwoLeOne).trans hXSqLeXPowAOneAddTwo)
  have hParamWeightNonneg : ∀ p : GridParameters Φ β r × Fin N₂, 0 ≤ WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η) :=
    fun p => BlockApproximation.wt_nonneg _ hEtaPos.le _ _ _
  have hWeightSumNonneg := Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hParamWeightNonneg p
  have hParamFamilyEstimate := SegmentGrowthBounds.sum_grid_weights_le_card_mul_five_x (fun p : GridParameters Φ β r × Fin N₂ => shiftedUnitFamily (β := β) h η p.1)
    (fun p j k => (towerOutputBound.wide_unit_profile_grid_bounds hHPos hEtaPos hβ (by linarith only [hBetaSmall]) hOneLeR hkNonpos p.1).2.1 j k)
    (c := 1.8) hEtaPos hEtaLeOne (by norm_num) (by norm_num) (hCastRLeN.trans hnx)
  have hEAMulLogTwoNonneg : (0 : ℝ) ≤ (eA : ℝ) * Real.log 2 := by positivity
  have hEAMulLogTwoLeXSq : (eA : ℝ) * Real.log 2 ≤ x ^ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne).trans heALeSq
  have hScaledWeightSumBound : h * (∑ p : GridParameters Φ β r × Fin N₂, WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (GridParameters Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * Θ ^ 2100 := by
    refine SegmentHeightBounds.weighted_growth_bound hx1 hHPos.le (by linarith only [hCPBound]) hWeightSumNonneg hParamFamilyEstimate hCardParamsFinLeThetaPow hEAMulLogTwoNonneg hEAMulLogTwoLeXSq hENonneg hE hnx hFiveAddTwiceCPLeX ?_
    have h4 : x ^ 4 ≤ Θ := hpn 4 _ (by push_cast; linarith only [ha0, hFourLeA, hA₁])
    calc 2 * Θ ^ 451 * x ^ 4 ≤ 2 * Θ ^ 451 * Θ := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * Θ ^ 452 := by ring
      _ ≤ Θ ^ 453 := by rw [pow_succ Θ 452]; nlinarith only [hThetaLarge, pow_nonneg hThetaNonneg2 452]
      _ ≤ Θ ^ 2100 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hWeightedNonneg : 0 ≤ h * (∑ p : GridParameters Φ β r × Fin N₂, WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (GridParameters Φ β r × Fin N₂) * (E + sc.n ^ 2) :=
    add_nonneg (mul_nonneg (mul_nonneg hHPos.le hWeightSumNonneg) hEAMulLogTwoNonneg)
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hCPBound]) hHPos.le) (Nat.cast_nonneg _)) (by positivity))
  have hErrNonnegPrime : 0 ≤ Θ ^ 300 * (sc.T ^ (-(13 / 20 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) :=
    mul_nonneg (pow_nonneg hThetaNonneg2 _) (add_nonneg (Real.rpow_nonneg (by linarith only [hHundredLeT]) _)
      (Real.rpow_nonneg (by linarith only [hHundredLeT]) _))
  have hCPNonneg2 : 0 ≤ CP * (E + sc.n ^ 2) := mul_nonneg (by linarith only [hCPBound]) (by positivity)
  have hScaledWeightSumBound2 : h * (∑ p : GridParameters Φ β r × Fin N₂, WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η)) *
      ((eA : ℝ) * Real.log 2) + CP * h * Fintype.card (GridParameters Φ β r × Fin N₂) * (E + sc.n ^ 2) ≤
      h * (∑ p : GridParameters Φ β r × Fin N₂, WeightSystem.wt (shiftedUnitFamily (β := β) h η p.1) η r 0 (MatrixExpBound.topScaleIndex η)) *
      (eA * Real.log 2) + h * Fintype.card (GridParameters Φ β r × Fin N₂) * (CP * (E + sc.n ^ 2)) :=
    le_of_eq (by ring)
  obtain ⟨hLift5⟩ := hL' (bound12 := x ^ (A₁ + 2)) (Θ := Θ ^ 2100) (k₀ := k₀) (h₀ := h₀) (N₃ := N₃) (N₄ := N₄)
    (baseOffset2 := 6 * sc.n) (G' := G') (E₁ := CP * (E + sc.n ^ 2)) hx1 hDefectBound hParameterSet hrn hNTwoPos hPartialSum hPartialBound hLogLeN
    hNThreeLower hNThreeUpper2 hNFourLower hFirstBound5 hLogSqLeN hEqEstimateMid hEqEstimateLast heALogLe (by omega) (pow_nonneg hThetaNonneg2 _) le_rfl hWeightedNonneg hScaledWeightSumBound
    hErrNonnegPrime hSecondBound5 hCPNonneg2 hScaledWeightSumBound2 (Real.sqrt_nonneg _) hPowerEstimateMid hPowerEstimateNext hParams2
  have hReduction8 := SegmentGrowthBounds.reductionDefect_le_sum_localDefect (by linarith only [hRightAux]) (by linarith only [hCPBound]) hENonneg
    (by linarith only [hTenThousandLeN] : (3 : ℝ) ≤ sc.n)
  have hTotalBound4 : 2 ^ h₀ * (Real.sqrt (CP * sc.n * (δ' + δ' + Real.sqrt η)) + η) + Real.sqrt (sc.n / 2 ^ h₀) +
      3 * η ≤ x ^ (-A'') := hPowerEstimateLast.trans (hmono _ _ (by linarith only [le_abs_self A'', hA]))
  have hRestrict3 : MatrixExpBound.stageDegreeBound2 h η r
      (fun α : Fin (segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => segmentOutput η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (hMiddleAux * (CP * (E + sc.n ^ 2) + sc.n ^ 2)) ≤
      MatrixExpBound.stageDegreeBound2 h η r
      (fun α : Fin (segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => segmentOutput η β r h₀ α.1)
      (fun s => 6 * sc.n + (G' + 1) * s) (hMiddleAux * (CP + 1) * (E + sc.n ^ 2 * Real.log sc.n)) := by
    unfold MatrixExpBound.stageDegreeBound2
    have := mul_le_mul_of_nonneg_left hReduction8 (mul_nonneg hHPos.le (Nat.cast_nonneg (Fintype.card
      ((Fin (segmentCount β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)))))
    linarith only [this]
  obtain ⟨s', -⟩ := HasLocalProductExpansion.mono hRestrict3 le_rfl hThirdBound hTotalBound4 hLift5
  exact ⟨s'⟩

end ZetaTheory.SieveParams.IndexSize
