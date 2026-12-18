/- Reading edition
A preliminary `withinBounds_mono_interval` widens a `withinBounds` interval. From
`BandApproximantExists`, there exist `threshold`, `C₀`, and `C` with `1 ≤ C` such that for
every `ce ≥ threshold` there is a `c` for which, under `admissibleDefect`,
`ParameterSet h η (1 / 20) sc.n k₀`, `DefectVanishesOn.BlockApproximationData` at `1 / 20`,
and the stated bounds on `U`, `R`, `D`, `o`, `δ`, `δ₁`, `ν`, `eq`, `eq₁`, and `e''`, there
exists `s : HasLocalProductExpansion` for `shiftedUnitFamily` at `β = 1 / 20`, and
`PrimePowerApproximation.UniformStackApproximation` holds for `boundedStepFamily` applied to
that family at `s.y`. Warning: `ParameterSet` is a hypothesis bundle used through its
fields, not a set. Warning: `hDeltaLeOne2` binds `δ₁ ≤ 1`, not `δ ≤ 1`.
-/

module
public import P.Zeta.S.SplitActionControl
public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.T.TruncatedProfileTransfer
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.G.GoodModuliForExponentialGridWindows
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.P.PositiveScaleStackEnergyBounds
public import P.Zeta.R.RampProfileMonotonicity
public import P.Zeta.I.InputNormBound
public import P.Zeta.P.ParameterArithmetic
public import P.Zeta.E.ErrorTermAbsorption

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.Sieve

open Classical

namespace WideExpansionSupport

theorem withinBounds_mono_interval {P : WeightSystem} {m : ℕ} {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0)
    (h : P.withinBounds m 0 (MatrixExpBound.topScaleIndex η)) : P.withinBounds m k₀ (logTwoIndex η) := by
  unfold WeightSystem.withinBounds at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, fun j k hJK => ?_⟩
  obtain ⟨h0, h1⟩ := h.2.2.2 j k hJK
  refine ⟨hk₀.trans h0, lt_of_lt_of_le h1 ?_⟩
  unfold MatrixExpBound.topScaleIndex logTwoIndex
  apply Int.ceil_mono
  apply div_le_div_of_nonneg_right _ hη.le
  exact Real.log_le_log (by norm_num) (by norm_num)

end WideExpansionSupport

set_option maxHeartbeats 800000 in
theorem exists_wide_expansion_of_block_data (hH : BandApproximantExists) : ∃ (threshold C₀ : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, threshold ≤ ce → ∃ c : ℕ,
    ∀ {B x bound Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
      {stepFamily : Φ × Fin (sc.n + 1) → WeightSystem} {k₀ : ℤ} {eq eq₁ e'' : ℕ} {D R o ν deltaScaled U δ δ₁ : ℝ},
    1 ≤ x → admissibleDefect ce c C₀ B x bound Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) →
    ParameterSet h η (1 / 20) sc.n k₀ → Real.exp (-(k₀ * η)) ≤ bound →
    DefectVanishesOn.BlockApproximationData w sc h η (1 / 20) sc.n Φ (2 ^ eq) (2 ^ eq₁) stepFamily k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))) →
    sc.T ^ (1 / 1000 : ℝ) / 16 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 →
    0 ≤ ν → ν ^ 2 ≤ Fintype.card (Φ × Fin (sc.n + 1)) * deltaScaled → deltaScaled ≤ Θ →
    (eq : ℝ) * Real.log 2 ≤ bound → eq₁ ≤ eq → e'' + 3 * segmentDegree (1 / 20) sc.n + 6 * sc.n ≤ eq₁ →
    sc.n * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e'' * Real.log 2 →
    ∃ s : HasLocalProductExpansion w sc h η (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (fun _ => 2 ^ e'')
        ((segmentDegree (1 / 20) sc.n + 1) * D +
          C * h * Fintype.card (GridParameters Φ (1 / 20) sc.n) * shiftedLevelCount (1 / 20) sc.n * (deltaScaled + 1))
        (Θ ^ 40) (Θ ^ 2 * o + 2 * sc.T ^ (-(9 / 10 : ℝ))) (Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η))),
      PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η)) s.y (3 * sc.n * Real.log sc.Y)
        (U - Θ ^ 20) (δ + 2 * Real.sqrt η) := by
  obtain ⟨rcThreshold, rcOffset, C₁, hC₁, hrc⟩ := exists_split_action_controlled hH
  obtain ⟨weightOffset, hA⟩ := ZetaTheory.SieveParams.exists_truncated_transfer
  obtain ⟨auxThreshold, hAuxThreshold⟩ := admissibleDefect_scale_consequences (rcOffset + weightOffset + 8)
  obtain ⟨supThreshold, hsup⟩ := ZetaTheory.WeightedStepFiberCompatibility.exists_good_modulus hH
  refine ⟨max rcThreshold (max auxThreshold supThreshold), rcOffset + weightOffset + 8, C₁ + 1, by linarith, ?_⟩
  intro ce hce
  obtain ⟨c₁, hCOne⟩ := hrc ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, hsf'⟩ := hAuxThreshold ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨cS, hCS⟩ := hsup ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  clear hrc hAuxThreshold hsup
  refine ⟨2 * (c₁ + c₂ + cS + weightOffset + ⌈C₁⌉₊ + 100), ?_⟩
  intro B x bound Θ w sc h η Φ _ _ _ stepFamily k₀ eq eq₁ e'' D R o ν deltaScaled U δ δ₁ hx hS hN hX hEstimate hStepLe hStepCondition hRBound hRLeTheta hD0
    hDEstimate hONonneg hoLeTNegThreeFifths hDeltaLower hδ1 hDeltaOneNonneg hDeltaLeOne2 hNuNonneg hNuSqLe hScaleBoundAux heq hExpBound5 he'' hVariables
  set c₀ : ℕ := c₁ + c₂ + cS + weightOffset + ⌈C₁⌉₊ + 100 with hc₀
  obtain ⟨hScaleOk, he, hTLeHT, hHTLeLo, hLoLeY, -, hRadius, hBudget, hThetaPowLeTPow, hTPowLeH2⟩ :=
    hsf' hx (admissibleDefect.mono hx (by omega) le_rfl le_rfl hS)
  clear hsf'
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaleOk.1
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hFiveThousandLeLogT : (5000 : ℝ) ≤ Real.log sc.T := ParameterArithmetic3.five_thousand_le_log hScaleOk.1
  have hLogTNonneg : (0 : ℝ) ≤ Real.log sc.T := le_trans (by norm_num) hFiveThousandLeLogT
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have hThetaNonneg : (0 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hHundredLeScale : (100 : ℝ) ≤ bound := hS.hScaleLower5
  have hScaleLeTheta : bound ≤ Θ := hS.hScaleBoundLeTheta
  have hn2 : 2 ≤ sc.n := hS.step.hNBound5
  have hNRealNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hY : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log hTPos (hTLeHT.trans (hHTLeLo.trans hLoLeY))
  have hOneLeLogY : (1 : ℝ) ≤ Real.log sc.Y := le_trans (by norm_num) (hFiveThousandLeLogT.trans hY)
  have hNMulFiveThousandLeScale : (sc.n : ℝ) * 5000 ≤ bound :=
    (mul_le_mul_of_nonneg_left (hFiveThousandLeLogT.trans hY) hNRealNonneg).trans hS.hSymm
  have hNLeTheta : (sc.n : ℝ) ≤ Θ := le_trans (le_mul_of_one_le_right hNRealNonneg (by norm_num)) (hNMulFiveThousandLeScale.trans hScaleLeTheta)
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hTPowLeH2
  have hHPos : (0 : ℝ) < h := lt_of_lt_of_le one_pos hOneLeH
  have hLogTLeLogHT : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log hTPos hTLeHT
  have hLogTLeTheta : Real.log sc.T ≤ Θ := hLogTLeLogHT.trans (hS.hT.trans hScaleLeTheta)
  have hMulLogTLeN : ∀ a : ℕ, a ≤ 2 * c₀ → (a : ℝ) * Real.log sc.T ≤ sc.n := fun a ha =>
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) hLogTNonneg).trans
      ((mul_le_mul_of_nonneg_left hLogTLeLogHT (Nat.cast_nonneg _)).trans hS.hLogHTLeN)
  have hTPowLeTwoPow : ∀ a N : ℕ, 2 * a ≤ 2 * c₀ → sc.n ≤ N → sc.T ^ a ≤ (2 : ℝ) ^ N := fun a N ha hN' =>
    ParameterArithmetic3.pow_le_two_pow_of_log_bound hTPos hLogTNonneg (hMulLogTLeN (2 * a) ha) hN'
  have hCountAddOneLeScale : (segmentDegree (1 / 20) sc.n : ℝ) + 1 ≤ bound := ParameterArithmetic3.depth_add_one_le_scale hNMulFiveThousandLeScale hHundredLeScale
  have hCountLeScale : (segmentDegree (1 / 20) sc.n : ℝ) ≤ bound := le_trans (le_add_of_nonneg_right zero_le_one) hCountAddOneLeScale
  have hStepNamesBound := ParameterArithmetic3.card_widePairs_le_sq hS.step.names (hCountAddOneLeScale.trans hScaleLeTheta)
  have hInvFractionLeScale : 1 / (1 / 20 : ℝ) ≤ bound := le_trans (by norm_num) hHundredLeScale
  have hThetaLeSq : Θ ≤ Θ ^ 2 := le_self_pow₀ hOneLeTheta (by norm_num)
  have hHundredThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hΘ hThetaNonneg
  have hThetaPowLeT : ∀ a : ℕ, a ≤ 2 * c₀ → Θ ^ a ≤ sc.T := fun a ha =>
    (pow_le_pow_right₀ hOneLeTheta ha).trans hS.step.pow_le
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := hThetaPowLeT 2 (by omega)
  have hTRpowNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have hThetaEighthLeTRpow : Θ ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (pow_le_pow_right₀ hOneLeTheta (by omega)).trans (hThetaPowLeTPow.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)))
  have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ 2 ≤ sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    calc sc.T ^ ((1 / 1000 : ℝ) * ((2 : ℕ) : ℝ)) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hMillionThetaSqLeEighth : 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 8 := by
    have h4 : (10 : ℝ) ^ 6 ≤ Θ ^ 6 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 6)
    calc 10 ^ 6 * Θ ^ 2 ≤ Θ ^ 6 * Θ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = Θ ^ 8 := by ring
  have hHundredThetaLePow : 100 * Θ ≤ Θ ^ 8 := hHundredThetaLeSq.trans (le_trans (le_mul_of_one_le_left (by positivity) (by norm_num)) hMillionThetaSqLeEighth)
  have hHundredThetaLeTRpow : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := hHundredThetaLePow.trans hThetaEighthLeTRpow
  have hThetaPowDivLeU : Θ ^ 8 / 16 ≤ U := le_trans (div_le_div_of_nonneg_right hThetaEighthLeTRpow (by norm_num)) hStepLe
  have hS2 : admissibleDefect ce c₁ rcOffset B x bound (Θ ^ 2) sc h η (Fintype.card (GridParameters Φ (1 / 20) sc.n)) := by
    have h2 : admissibleDefect ce (c₀ * 2) (rcOffset + weightOffset + 8) B x bound Θ sc h η (Fintype.card (Φ × Fin (sc.n + 1))) := by
      rw [mul_comm]; exact hS
    exact admissibleDefect.mono hx (by omega) (by omega) le_rfl (admissibleDefect.pow hx (by norm_num) hStepNamesBound h2)
  obtain ⟨u, -⟩ := hCOne (e' := e'' + 4 * sc.n) (e₂ := e'' + 2 * sc.n) hx hS2 hN hCountLeScale hInvFractionLeScale hX hEstimate
    (le_trans (div_le_div_of_nonneg_left hTRpowNonneg (by norm_num) (by norm_num)) hStepLe) hStepCondition hRBound (hRLeTheta.trans hThetaLeSq) hD0
    (hDEstimate.trans (mul_le_mul_of_nonneg_left hThetaLeSq hHPos.le)) hONonneg
    (hoLeTNegThreeFifths.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))) le_rfl heq hDeltaLower hδ1 hDeltaOneNonneg hDeltaLeOne2 hNuNonneg hNuSqLe
    (hScaleBoundAux.trans hThetaLeSq) (by omega) (by omega) (by omega)
    (hVariables.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))))
  clear hCOne
  have hX1 : (1 : ℝ) ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have hk : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.hKZeroNonpos
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨hk, hN.etaPos.le⟩))
  obtain ⟨q₀, hQZeroPrime, hCeilLtQZero, hQZeroLeTwiceCeil⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 * Real.exp (-(k₀ * η))⌉₊
    (by positivity)
  obtain ⟨hLowerBound, hScaleBound9⟩ := ParameterArithmetic3.modulus_window_bounds hX1 hCeilLtQZero hQZeroLeTwiceCeil
  clear hCeilLtQZero hQZeroLeTwiceCeil
  have hExpLeTheta : Real.exp (-(k₀ * η)) ≤ Θ := hX.trans hScaleLeTheta
  have hEightThetaLeT : 8 * Θ ≤ sc.T := le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num) hThetaNonneg) hHundredThetaLeSq) hThetaSqLeT
  have hQ0LeT : (q₀ : ℝ) ≤ sc.T := hScaleBound9.trans ((mul_le_mul_of_nonneg_left hExpLeTheta (by norm_num)).trans hEightThetaLeT)
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (by linarith) hEightThetaLeT
  have hEstimate2 := hCS (2 * c₀) (by omega) B x w sc h η sc.n k₀ (logTwoIndex η) q₀ (3 * sc.n * Real.log sc.Y)
    (U - 3 * Θ ^ 2 + 30 * Real.log sc.T) hS.scale9 hScaleOk hN.etaPos (le_trans hS.step.scaleEta_pos_le_one (by norm_num))
    (hN.hKZeroNonpos.trans (Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hN.etaPos.le))) hQZeroPrime hQ0LeT
    (ParameterArithmetic3.exp_span_le_mod_mul hN.etaPos hS.step.scaleEta_pos_le_one hLowerBound hTenLeT)
    (hExpLeTheta.trans (hThetaLeSq.trans hThetaSqLeT))
    (ParameterArithmetic3.inv_scaled_height_le hHPos hS.scale9.tauLower (hExpLeTheta.trans (hThetaLeSq.trans hThetaSqLeT)))
    ((ParameterArithmetic3.exp_logTwoIndex_mul_le hN.etaPos hS.step.scaleEta_pos_le_one).trans (le_trans (by norm_num) hTenLeT))
    (ParameterArithmetic3.index_span_le hN.etaPos hS.step.eta hN.hKZeroNonpos hExpLeTheta (le_trans (by norm_num) hΘ) (hThetaPowLeT 3 (by omega)))
    le_rfl
    (ParameterArithmetic3.linear_combo_le_three_mul (hMulLogTLeN cS (by omega)) (by exact_mod_cast hn2) hOneLeLogY)
    (ParameterArithmetic3.budget_add_log_le_quarter hStepCondition htT (le_trans (by linarith) hHundredThetaLeTRpow) (hLogTLeTheta.trans (le_trans (by linarith) hHundredThetaLeTRpow)) hThetaNonneg)
  have hLogPowLeTheta : Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) ≤ Θ := by
    rw [ParameterArithmetic3.log_nat_cast_two_pow2]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans hScaleLeTheta)
  have hThreeNLogYLe : 3 * (sc.n : ℝ) * Real.log sc.Y ≤ 3 * Θ := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hS.hSymm.trans hScaleLeTheta) (by norm_num)
  obtain ⟨modQ, hQNonneg, hQq, hLogQLower, hLogQUpper⟩ := ParameterArithmetic3.exists_nat_log_window
    (A := ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) * sc.T ^ 10) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 3 * Θ ^ 2 - 20 * Real.log sc.T)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) (one_le_pow₀ hOneLeT))
    (by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
      have := ParameterArithmetic3.le_budget_sub_of_le_fifty (a := Real.log ((2 ^ (e'' + 4 * sc.n) : ℕ) : ℝ) + 10 * Real.log sc.T +
        1 + 20 * Real.log sc.T) (U := U) (Θ := Θ) (by linarith) hThetaPowDivLeU hMillionThetaSqLeEighth hHundredThetaLeSq
      linarith)
    (by
      have := ParameterArithmetic3.le_budget_sub_of_le_fifty (a := 3 * sc.n * Real.log sc.Y + 1 + 20 * Real.log sc.T) (U := U) (Θ := Θ)
        (by linarith) hThetaPowDivLeU hMillionThetaSqLeEighth hHundredThetaLeSq
      linarith)
  have : NeZero modQ := ⟨hQNonneg.ne'⟩
  obtain ⟨hs1, hsLeThetaPow, hCardBound⟩ := ParameterArithmetic3.mul_add_one_and_log_bounds (W := Fintype.card (GridParameters Φ (1 / 20) sc.n))
    (E := e'' + 4 * sc.n) hStepNamesBound
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (Real.log_nonneg (by norm_num))).trans
      (heq.trans hScaleLeTheta)) hΘ
  have hToNNRealLeOne : ((segmentOffset (1 / 20) sc.n).toNNReal : ℝ) ≤ 1 := by
    rw [Real.coe_toNNReal _ (le_trans (by norm_num) (oddTheta_bounds hN).1)]; exact (oddTheta_bounds hN).2
  have hToNNRealNonneg : (0 : ℝ) ≤ ((segmentOffset (1 / 20) sc.n).toNNReal : ℝ) := NNReal.coe_nonneg _
  have hrange := ParameterArithmetic3.log_error_sum_le_theta_pow hToNNRealNonneg hToNNRealLeOne hs1 hsLeThetaPow hOneLeT hLogTLeTheta hΘ
  have hThetaPowLeT2 : Θ ^ 13 ≤ sc.T := hThetaPowLeT 13 (by omega)
  have hLowerNonneg : (0 : ℝ) ≤ ∑ l, (levelFraction (1 / 20) sc.n l : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hSumLeAddOne : ∑ l, (levelFraction (1 / 20) sc.n l : ℝ) ≤ (segmentDegree (1 / 20) sc.n : ℝ) + 1 := sum_wide_coefficients_le hN
  have hρ : (shiftedLevelCount (1 / 20) sc.n : ℝ) ≤ 2 * Θ := by
    unfold shiftedLevelCount; push_cast
    have : (2 : ℝ) * sc.n ≤ bound := le_trans (mul_le_mul_of_nonneg_right (by norm_num) hNRealNonneg |>.trans_eq (mul_comm _ _))
      hNMulFiveThousandLeScale
    linarith
  have hValNonneg : 0 ≤ deltaScaled := ParameterArithmetic3.nonneg_of_sq_le_mul (by exact_mod_cast Fintype.card_pos) hNuSqLe
  have hTPowLeH : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega)).trans hTPowLeH2
  have hLogHTSqLeTwoTheta : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (by positivity) hTPos.ne']
    have := hS.hT
    linarith
  have hStepBound := ErrorAbsorption.error_terms_le_height_scale (K := ⌈C₁⌉₊) hLowerNonneg (hSumLeAddOne.trans (hCountAddOneLeScale.trans hScaleLeTheta)) hD0 hDEstimate
    (le_trans (by norm_num) hC₁) (ParameterArithmetic3.le_pow_ceil2 (le_trans (by norm_num) hΘ)) (Nat.cast_nonneg _) hStepNamesBound
    (Nat.cast_nonneg _) hρ hValNonneg hScaleBoundAux hΘ (hThetaPowLeT _ (by omega)) hTPowLeH hLogHTSqLeTwoTheta
  have hTPowLogNonneg : (0 : ℝ) ≤ sc.T ^ 6 * Real.log (h * sc.T ^ 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith))
  obtain ⟨st, -, hStSpec⟩ := hA (m := sc.n) (k₀ := k₀) (k₁ := logTwoIndex η) (q := fun _ => 2 ^ (e'' + 4 * sc.n))
    (q₂ := fun _ => 2 ^ (e'' + 2 * sc.n)) (q₃ := fun _ => 2 ^ (e'' + sc.n)) (q'' := fun _ => 2 ^ e'')
    (Q := fun _ => modQ) (K := liftedStepFamily (β := 1 / 20) h η stepFamily) (P' := excessWeightFamily (β := 1 / 20) h η k₀)
    (P := shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) (scaledRoot := Real.sqrt sc.n)
    (s := (Fintype.card (GridParameters Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1)
    (segmentOffset (1 / 20) sc.n).toNNReal u.u hScaleOk (ParameterArithmetic3.power_bound he (by omega) hOneLeT) hEstimate2
    (fun α => WideExpansionSupport.withinBounds_mono_interval hN.etaPos hN.hKZeroNonpos
      (ZetaTheory.SieveParams.Sieve.wide_stepFamily_withinBounds hN (fun β => block_stepFamily_withinBounds hN hEstimate β) α))
    (fun α => excessWeightFamily_le hN.h_pos hN.etaPos hN.betaPos hN.beta_le_one_twentieth hN.one_le_r hN.hKZeroNonpos α)
    (fun α => WideExpansionSupport.withinBounds_mono_interval hN.etaPos hN.hKZeroNonpos (wide_unit_profile_withinBounds hN α)) hToNNRealLeOne
    (fun α j k => wide_stepFamily_pointwise_bound hN hEstimate α j k) (fun α j k => wide_upper_sub_theta_eq_unit_profile hN α j k)
    (hStepNamesBound.trans ((pow_le_pow_right₀ hOneLeTheta (by norm_num)).trans hThetaEighthLeTRpow))
    (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n)))
    (ParameterArithmetic3.sqrt_le_of_le (by exact_mod_cast (by omega : 1 ≤ sc.n))
      (hNLeTheta.trans (le_trans (le_mul_of_one_le_left hThetaNonneg (by norm_num)) hHundredThetaLeTRpow)))
    (fun α => (ZetaTheory.DefectVanishesOn.PositiveScaleEnergy.positive_step_self_energy_le hN.h_pos hN.etaPos (le_trans hS.step.scaleEta_pos_le_one (by norm_num))
      le_rfl (wide_unit_profile_withinBounds hN α)).trans (Real.sq_sqrt hNRealNonneg).ge)
    (ParameterArithmetic3.budget_add_log_le hStepCondition hLogTLeTheta (le_trans (by linarith) hHundredThetaLeTRpow) hThetaNonneg)
    (fun _ => ParameterArithmetic3.le_budget_sub_of_le_fifty (by linarith) hThetaPowDivLeU hMillionThetaSqLeEighth hHundredThetaLeSq)
    (ParameterArithmetic3.log_term_le_three_mul (Real.log_le_log (by exact_mod_cast hQZeroPrime.pos) (hQ0LeT.trans (hTLeHT.trans (hHTLeLo.trans hLoLeY))))
      (hMulLogTLeN cS (by omega)) hOneLeLogY)
    (by
      have hb : ((weightOffset : ℝ) + 60) * Real.log sc.T ≤ 3 * Θ := by
        have := hMulLogTLeN (weightOffset + 60) (by omega)
        push_cast at this
        linarith
      exact ParameterArithmetic3.add_le_sub_three_mul_sq hThreeNLogYLe hb hThetaPowDivLeU hMillionThetaSqLeEighth hHundredThetaLeSq)
    (fun _ => ParameterArithmetic3.two_pow_mul_pow_le_of_add_eq (hTPowLeTwoPow 4 (2 * sc.n) (by omega) (by omega)) rfl)
    (fun _ => ParameterArithmetic3.two_pow_mul_pow_le_of_add_eq (hTPowLeTwoPow 4 (2 * sc.n) (by omega) (by omega)) (by omega))
    (fun _ => pow_dvd_pow 2 (by omega))
    (fun _ => ParameterArithmetic3.two_pow_mul_pow_le_of_add_eq (hTPowLeTwoPow weightOffset sc.n (by omega) le_rfl) (by omega))
    (fun _ => ParameterArithmetic3.log_modulus_add_le_log_pow_two hQZeroPrime.pos hScaleBound9 (hMulLogTLeN cS (by omega)) hVariables (by omega))
    (fun _ => ParameterArithmetic3.log_modulus_add_le_log_pow_two hQZeroPrime.pos hScaleBound9 (hMulLogTLeN cS (by omega)) hVariables le_rfl)
    (fun _ => hQq) (fun _ => ⟨hLogQLower, hLogQUpper⟩) u.rat u.abv
    (fun X hX' => by
      have hcard : Real.log (Fintype.card (Box fun _ : GridParameters Φ (1 / 20) sc.n => 2 ^ (e'' + 4 * sc.n))) ≤
          ((Fintype.card (GridParameters Φ (1 / 20) sc.n) : ℝ) * ((e'' + 4 * sc.n : ℕ) : ℝ) + 1) ^ 2 := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Nat.cast_pow, Real.log_pow,
          ParameterArithmetic3.log_nat_cast_two_pow2]
        exact hCardBound
      have hThetaSqPowLeT : (Θ ^ 2) ^ 6 ≤ sc.T := by rw [← pow_mul]; exact hThetaPowLeT 12 (by omega)
      have hThetaEstimate3 := ParameterArithmetic3.error_sum_le_pow_thirteen hToNNRealNonneg hToNNRealLeOne hs1 hsLeThetaPow hOneLeT hLogTLeTheta hΘ
      have hStepEstimate := pathApprox_smoothing hRadius (segmentOffset (1 / 20) sc.n).toNNReal (hToNNRealLeOne.trans hOneLeT) hs1 (hsLeThetaPow.trans (hThetaPowLeT 4 (by omega)))
        hcard hThetaSqPowLeT (hThetaEstimate3.trans hThetaPowLeT2) ((le_add_of_nonneg_right hTPowLogNonneg).trans hStepBound) u.rat
      refine (norm_eval_le_of_inputs hStepEstimate X hX').trans ?_
      have hOLeOne : o ≤ 1 := hoLeTNegThreeFifths.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num))
      have hTNegRpowLeOne : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
      exact ParameterArithmetic3.total_error_le_sqrt le_rfl
        (add_le_add ((mul_le_mul_of_nonneg_left hOLeOne (by positivity)).trans_eq (mul_one _)) hTNegRpowLeOne)
        hToNNRealNonneg hToNNRealLeOne hs1 hsLeThetaPow hOneLeT hLogTLeTheta hΘ (hThetaPowLeT 28 (by omega)))
    u.upper u.mod hRadius hs1 (hsLeThetaPow.trans (hThetaPowLeT 4 (by omega)))
    (by
      rw [Finset.prod_const, Finset.card_univ, Real.log_pow, ParameterArithmetic3.log_nat_cast_two_pow2]
      linarith)
    (by linarith)
    (by linarith)
  have hSqrtEtaLeOne : Real.sqrt η ≤ 1 := Real.sqrt_le_one.mpr (le_trans hS.step.scaleEta_pos_le_one (by norm_num))
  have hP : (160000 : ℝ) ≤ Θ ^ (rcOffset + weightOffset + 8) :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 3)) (pow_le_pow_right₀ hOneLeTheta (by omega))
  obtain ⟨hScaledBudget, hScaledAux, hScaledKappa, hScaledSpec⟩ := ErrorAbsorption.low_digit_sum_and_inv_scale_bounds hOneLeT hN.etaPos (le_trans hS.step.scaleEta_pos_le_one (by norm_num)) hP hBudget
  have hM1 : (1 : ℝ) ≤ Fintype.card (GridParameters Φ (1 / 20) sc.n) := by exact_mod_cast Fintype.card_pos
  have hOneLeTRpow : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hTenLeTRpow : (10 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_trans (by norm_num : (10 : ℝ) ≤ 100 * 100) (mul_le_mul_of_nonneg_left hΘ (by norm_num))) hHundredThetaLeTRpow
  have hTRpowLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ hOneLeTRpow (by norm_num)) htT
  have hκ := ErrorAbsorption.kernel_bound_of_rpow_bounds (M := (Fintype.card (GridParameters Φ (1 / 20) sc.n) : ℝ)) (S := sc.T ^ (1 / 1000 : ℝ))
    hOneLeT (by positivity) (hStepNamesBound.trans hThetaSqLeT) hTRpowNonneg hTRpowLeT (by positivity) hScaledSpec
  have hSumNonneg : (0 : ℝ) ≤ ∑ α, crossEnergy sc.n (boundedStepFamily h η (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (boundedStepFamily h η (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) := by
    apply Finset.sum_nonneg
    intro α _
    unfold crossEnergy
    exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
      div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have hG : ∑ α, crossEnergy sc.n (boundedStepFamily h η (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
      (boundedStepFamily h η (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α) ≤
        (Fintype.card (GridParameters Φ (1 / 20) sc.n) : ℝ) * Real.sqrt sc.n ^ 2 := by
    calc _ ≤ ∑ _α : GridParameters Φ (1 / 20) sc.n, Real.sqrt sc.n ^ 2 := Finset.sum_le_sum fun α _ =>
          (ZetaTheory.DefectVanishesOn.PositiveScaleEnergy.positive_step_self_energy_le hN.h_pos hN.etaPos (le_trans hS.step.scaleEta_pos_le_one (by norm_num))
            le_rfl (wide_unit_profile_withinBounds hN α)).trans (Real.sq_sqrt hNRealNonneg).ge
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hOneLeSqrtN : (1 : ℝ) ≤ Real.sqrt sc.n := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ sc.n))
  have hSqrtNLeN : Real.sqrt sc.n ≤ sc.n := ParameterArithmetic3.sqrt_le_of_le (by exact_mod_cast (by omega : 1 ≤ sc.n)) le_rfl
  have hLowDigitSumNonneg : (0 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 4 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hce : (0 : ℝ) ≤ PrimePowerApproximation.thirdOrderTolerance sc := by unfold PrimePowerApproximation.thirdOrderTolerance PrimePowerApproximation.lowDigitSum; positivity
  have hBoundNonneg : (0 : ℝ) ≤ hKBound6 ((Fintype.card (GridParameters Φ (1 / 20) sc.n) : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) := by
    unfold hKBound6; exact Real.sqrt_nonneg _
  have hε : Real.sqrt (transferErrorBound sc (∑ α, crossEnergy sc.n (boundedStepFamily h η (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)
        (boundedStepFamily h η (shiftedUnitFamily (Φ := Φ) (β := 1 / 20) (r := sc.n) h η) α)) (Fintype.card (GridParameters Φ (1 / 20) sc.n))
        (Real.sqrt sc.n) (δ + Real.sqrt η + 3 * PrimePowerApproximation.lowDigitSum sc 4) (8 * δ₁ + Real.sqrt η + 4 * PrimePowerApproximation.lowDigitSum sc 4) sc.T⁻¹ 2
        (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card (GridParameters Φ (1 / 20) sc.n)) ≤
      Real.sqrt (400 * sc.n * (δ + δ₁ + Real.sqrt η)) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith), mul_comm _ (Fintype.card (GridParameters Φ (1 / 20) sc.n) : ℝ)]
    unfold transferErrorBound
    refine (ErrorAbsorption.sq_expansion_le_mul hM1 hSumNonneg hG hOneLeSqrtN (by positivity) (by positivity) hce (by positivity)
      (by positivity) (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_left (ErrorAbsorption.weighted_error_sum_le2 (Real.sqrt_nonneg _) hSqrtNLeN hDeltaLower hDeltaOneNonneg hN.etaPos.le
      hScaledBudget hScaledAux hScaledKappa hκ) (by linarith)
  have hOneLeCount : (1 : ℝ) ≤ shiftedLevelCount (1 / 20) sc.n := by
    exact_mod_cast (show 1 ≤ shiftedLevelCount (1 / 20) sc.n by unfold shiftedLevelCount; omega)
  obtain ⟨st', hst'⟩ := HasLocalProductExpansion.mono
    (ErrorAbsorption.absorb_log_term hSumLeAddOne hD0 (le_trans (by norm_num) hC₁) hM1 hOneLeCount hValNonneg hΘ hThetaSqLeT hTPowLeH hLogHTSqLeTwoTheta)
    (hrange.trans (pow_le_pow_right₀ hOneLeTheta (by norm_num : 13 ≤ 40)))
    (ErrorAbsorption.theta_error_le_two_rpow hToNNRealLeOne hOneLeT hTenLeTRpow) hε st
  refine ⟨st', ?_⟩
  rw [hst']
  exact dominance_mono_upper_error (ErrorAbsorption.budget_sub_pow_twenty_le hLogTLeTheta hΘ) (by linarith) hStSpec

end ZetaTheory.SieveParams.towerOutputBound

end
