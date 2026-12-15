/- Reading edition
Proves that the approximation error is at most 2/T for small τ and that low digit sums are
monotone up to index nine, then assembles from the band approximant hypothesis a stage
structure with explicit truncation parameters.
-/

module

public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.TruncatedStage

theorem log_nat_cast_two_pow (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
  push_cast
  exact Real.log_pow 2 k

theorem two_pow_mul_pow_le_of_log_le {T : ℝ} (hT : 0 < T) {a b n k : ℕ} (hab : a + 2 * n ≤ b)
    (hk : (k : ℝ) * Real.log T ≤ n) : ((2 ^ a : ℕ) : ℝ) * T ^ k ≤ ((2 ^ b : ℕ) : ℝ) := by
  have hScaleAux24 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
    rw [← Real.log_le_log_iff (pow_pos hT k) (by positivity : (0 : ℝ) < 2 ^ (2 * n)), Real.log_pow,
      Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hScaleAux24 hn]
  push_cast
  calc (2 : ℝ) ^ a * T ^ k ≤ 2 ^ a * 2 ^ (2 * n) := by gcongr
    _ = 2 ^ (a + 2 * n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab

theorem approximationError_le_two_inv {T Θ t τ : ℝ} (hΘ : 1 ≤ Θ) (hThetaPowLe7 : Θ ^ 4 ≤ T) (hScalarCondition : 0 ≤ t) (htT : t ≤ T)
    (hTauLower : 0 ≤ τ) (hτ : τ ≤ Θ ^ 4 * (T ^ 4)⁻¹) : ZeroEstimates.hKBound6 τ t ≤ 2 * T⁻¹ := by
  have hT : 1 ≤ T := le_trans (one_le_pow₀ hΘ) hThetaPowLe7
  have hTPos4 : 0 < T := by linarith
  have hTNeZero : T ≠ 0 := hTPos4.ne'
  have hThetaPos : 0 < Θ := by linarith
  have ha : 0 < T / Θ := div_pos hTPos4 hThetaPos
  have h1 : τ ≤ ((T / Θ) ^ 4)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    exact hτ
  have hTauThreeQuartersBound : τ ^ ((3 : ℝ) / 4) ≤ ((T / Θ) ^ 3)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (((T / Θ) ^ 4)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hTauLower h1 (by norm_num)
      _ = ((T / Θ) ^ 3)⁻¹ := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (T / Θ) 4, ← Real.rpow_mul ha.le,
          show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : ((T / Θ) ^ 3)⁻¹ ≤ (T ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_le_iff₀ (by positivity)]
    have e1 : (T ^ 2)⁻¹ * T ^ 3 = T := by
      field_simp
    rw [e1]
    nlinarith [pow_le_pow_right₀ hΘ (show 3 ≤ 4 by norm_num)]
  have h3 : τ * t ≤ (T ^ 2)⁻¹ := by
    calc τ * t ≤ Θ ^ 4 * (T ^ 4)⁻¹ * T := mul_le_mul hτ htT hScalarCondition (by positivity)
      _ ≤ T * (T ^ 4)⁻¹ * T := by gcongr
      _ = (T ^ 2)⁻¹ := by
        field_simp
  have h4 : 3 * τ ^ ((3 : ℝ) / 4) + τ * t ≤ (2 * T⁻¹) ^ 2 := by
    have e2 : (2 * T⁻¹) ^ 2 = 4 * (T ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow]
      norm_num
    rw [e2]
    linarith
  unfold ZeroEstimates.hKBound6
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * t) ≤ Real.sqrt ((2 * T⁻¹) ^ 2) := Real.sqrt_le_sqrt h4
    _ = 2 * T⁻¹ := Real.sqrt_sq (by positivity)

theorem lowDigitSum_le_nine {sc : ZeroEstimates.InfiniteDepthScaling} {k : ℕ} (hk : k ≤ 9) : PrimePowerApproximation.lowDigitSum sc k ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
  unfold PrimePowerApproximation.lowDigitSum
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.hundred_le_T])
  rw [neg_le_neg_iff]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk

end ZetaTheory.SieveParams.Sieve.TruncatedStage

namespace ZetaTheory.SieveParams.Sieve

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility
set_option maxHeartbeats 800000 in
theorem exists_truncated_stage (hH : BandApproximantExists) : ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ {B x bound12 Θ : ℝ} {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ : ℤ} {σ : Type} [Fintype σ]
      [DecidableEq σ] [Nonempty σ] {K P' P : σ → WeightSystem} {e ex e₂ e₃ : ℕ} {D R o ε U δ δ₁ : ℝ}
      (θ : ℝ≥0) (u : StructuralData w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η (2 * Fintype.card σ) → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ bound12 →
    m ≤ sc.n → (∀ α, (K α).withinBounds m k₀ (logTwoIndex η)) → (∀ α, (P' α).withinBounds m k₀ (logTwoIndex η)) →
    (∀ α, (P α).withinBounds m k₀ (logTwoIndex η)) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → (e : ℝ) * Real.log 2 ≤ bound12 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
    3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → ex + 2 * sc.n ≤ e → e₂ + 2 * sc.n ≤ e →
    e₃ + 4 * sc.n ≤ ex → e₃ + 4 * sc.n ≤ e₂ → m * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ e₃ * Real.log 2 →
    (∀ J : ∀ α, w.VanishingWeights sc (2 ^ e) (boundedStepFamily h η K α),
      ControlledApprox u (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (ε * Real.sqrt (Fintype.card σ))) →
    HasUniformPathApproximation u R D o → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η K) u (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, CellStableFamily w sc (2 ^ e₂) (boundedStepFamily h η P' α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd u (StructuralData.stack fun α => (ζ α).toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AsympMonotone u (sc.T ^ (1 / 1000 : ℝ)) 2 (sc.T)⁻¹ →
    Nonempty (CappedProfileApproximationData w sc h η σ θ K P e ex e₃ (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ))) (ε + η)
      (sc.T ^ (1 / 1000 : ℝ)) 22 (sc.T)⁻¹ (3 * sc.n * Real.log sc.Y) (U - Θ) (2 * δ + η) (2 * δ₁ + η)) := by
  obtain ⟨cs, hsa⟩ := exists_shifted_sum_transfer
  obtain ⟨familyThreshold, hF⟩ := admissibleDefect_scale_consequences (cs + 1000)
  obtain ⟨baseThreshold, exponentThreshold, hsup⟩ := exists_good_modulus_general_window hH
  refine ⟨max familyThreshold baseThreshold, max exponentThreshold (cs + 1000), fun ce hce => ?_⟩
  obtain ⟨cf, hcf⟩ := hF ce (le_of_max_le_left hce)
  obtain ⟨upperConstant, hcu⟩ := hsup ce (le_of_max_le_right hce)
  refine ⟨cf + upperConstant + (cs + 1000), ?_⟩
  intro B x bound12 Θ w sc h η m k₀ σ _ _ _ K P' P e ex e₂ e₃ D R o ε U δ δ₁ θ u hx hst hk₀ hX hm hK hP' hP
    hThetaLeOne hGAux6 hKP hShiftEq6 hUnitNondegenerate hScaledSum4 hSizePos2 hR hD0 hD hONonneg ho he hDeltaLower3 hδ hDeltaOneNonneg hδ₁ hε0 hε hlo hex he₂ hEpsAux4 hExpAux5 hLogSumLe7
    hControlledApprox hwAux7 hValSub4 affine_height_linear_forms_le_add_const hLiftComparison
  obtain ⟨hScaleOk, hEBound, -, -, -, -, hRadius, hRadiusAux, hTUpper, hTLeH⟩ :=
    hcf hx (admissibleDefect.mono hx (by omega) (le_max_right _ _) le_rfl hst)
  have hMonoInstance := admissibleDefect.mono (c' := upperConstant) (C₀' := exponentThreshold) hx (by omega) (le_max_left _ _) le_rfl hst
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hst.step.ge
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hTLeH
  have hHPos : (0 : ℝ) < h := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hlh : ((cs + 1000 : ℕ) : ℝ) * Real.log sc.T ≤ Real.log h := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hTLeH
  push_cast at hlh
  have hLogHTEq : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul hHPos.ne' hTPos4.ne'
  have hLogHNonneg : 0 ≤ Real.log h := Real.log_nonneg hOneLeH
  have hLogHT3 : Real.log (h * sc.T) ≤ Θ := hst.step.hT
  have hCSNonneg : (0 : ℝ) ≤ cs := Nat.cast_nonneg cs
  have hLogSumLe5 : Real.log h + Real.log sc.T ≤ Θ := hLogHTEq ▸ hLogHT3
  have hThousandLogTLeTheta : 1000 * Real.log sc.T ≤ Θ := by linarith [mul_nonneg hCSNonneg hLogTNonneg]
  have hScaledLogTLeN : ((cs : ℝ) + 1000) * Real.log sc.T ≤ sc.n := by
    have hc := hst.hLogHTLeN
    have h1 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [hLogHTEq]; linarith
    have h2 : 0 ≤ Real.log (h * sc.T) := by linarith
    push_cast at hc
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cs + 1000),
      mul_nonneg (by positivity : (0 : ℝ) ≤ cf + upperConstant) h2]
  have hTenLogTLeN : ((10 : ℕ) : ℝ) * Real.log sc.T ≤ sc.n := by push_cast; linarith [mul_nonneg hCSNonneg hLogTNonneg]
  have hCsLogT : (cs : ℝ) * Real.log sc.T ≤ sc.n := by linarith
  have hThetaPowLeThousandthRoot : Θ ^ (cs + 1000) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hTUpper.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hScalarCondition : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos4.le _
  have hThetaCubeRpow : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowLeThousandthRoot
  have hThetaFourthLe : Θ ^ 4 ≤ sc.T := ((pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaPowLeThousandthRoot).trans htT
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T := hThetaCubeRpow.trans htT
  have hHundredThetaLeSq : 100 * Θ ≤ Θ ^ 2 := by linarith [mul_le_mul_of_nonneg_right hHundredLeTheta hThetaPos.le]
  have hHundredThetaSqLeCube : 100 * Θ ^ 2 ≤ Θ ^ 3 := by linarith [mul_le_mul_of_nonneg_right hHundredLeTheta (sq_nonneg Θ)]
  have hThetaPowLe7 : Θ ≤ sc.T := by linarith
  have hEtaPos : 0 < η := hst.step.hEtaPos7
  have hInvThetaLeEta : Θ⁻¹ ≤ η := (inv_le_comm₀ hEtaPos hThetaPos).mp hst.step.eta
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := Real.rpow_nonneg hTPos4.le _
  have hE : 100 * PrimePowerApproximation.lowDigitSum sc 9 ≤ η := by
    have : 100 ≤ Θ ^ (cs + 1000) := hHundredLeTheta.trans (le_self_pow₀ hOneLeTheta (by omega))
    linarith [mul_le_mul_of_nonneg_right this hLowDigitSumNonneg]
  have hInvTNonneg : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
  have hTi : 10000 * (sc.T)⁻¹ ≤ η := by
    have : 10000 * (sc.T)⁻¹ ≤ Θ⁻¹ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hTPos4, inv_mul_eq_div, le_div_iff₀ hThetaPos]
      linarith
    linarith
  have hN1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hTwoCardLeTheta : 2 * (Fintype.card σ : ℝ) ≤ Θ := by exact_mod_cast hst.step.names
  have hELogTwoLeTheta : (e : ℝ) * Real.log 2 ≤ Θ := he.trans hst.hScaleBoundLeTheta
  have hScaleAux24 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hELogTwoNonneg : (0 : ℝ) ≤ (e : ℝ) * Real.log 2 := by positivity
  have hNLogYLeTheta : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hst.step.hSymm
  have hThetaLeOne2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hGAux6
  have he'' : sc.e ≤ (sc.T ^ cs)⁻¹ :=
    hEBound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  have hUPlusLogTBound : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  obtain ⟨hCuBound, -⟩ := hcu hx hMonoInstance hk₀ hX hm hUPlusLogTBound
  have hTwoCardLogBound : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2 + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (e : ℝ) * Real.log 2 + 1 ≤ 2 * Θ := by linarith
    linarith [mul_le_mul hTwoCardLeTheta h1 (by positivity) hThetaPos.le]
  have hLogSumLeU : 3 * sc.n * Real.log sc.Y + 30 * Real.log sc.T ≤ U := by linarith
  have hLogPowTwo2 : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := fun _ => by
    rw [TruncatedStage.log_nat_cast_two_pow]; linarith
  have hOneLeELog : (1 : ℝ) ≤ (e : ℝ) * Real.log 2 + 1 := by linarith
  have hLogPowU : ∀ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    rw [TruncatedStage.log_nat_cast_two_pow]; linarith
  have hLogTwoPowEThreeLower : ∀ _α : σ, (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤ Real.log ((2 ^ e₃ : ℕ) : ℝ) :=
    fun _ => by rw [TruncatedStage.log_nat_cast_two_pow]; exact hLogSumLe7
  have hExPowLe : ∀ _α : σ, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    TruncatedStage.two_pow_mul_pow_le_of_log_le hTPos4 hex hTenLogTLeN
  have hPowTwoMulTTen : ∀ _α : σ, ((2 ^ e₂ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ =>
    TruncatedStage.two_pow_mul_pow_le_of_log_le hTPos4 he₂ hTenLogTLeN
  have hPowTLePowEx : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ex : ℕ) : ℝ) := fun _ =>
    TruncatedStage.two_pow_mul_pow_le_of_log_le hTPos4 (by omega) hTenLogTLeN
  have hPowTLePowETwo : ∀ _α : σ, ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e₂ : ℕ) : ℝ) := fun _ =>
    TruncatedStage.two_pow_mul_pow_le_of_log_le hTPos4 (by omega) hTenLogTLeN
  have hPowTwoMulTPow : ∀ _α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ cs ≤ ((2 ^ (e₃ + 2 * sc.n) : ℕ) : ℝ) := fun _ =>
    TruncatedStage.two_pow_mul_pow_le_of_log_le hTPos4 le_rfl hCsLogT
  have hc0 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.mpr hTPos4
  have hPowTLePowCeil : ∀ _α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := fun _ => by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hLogCeilBound : ∀ _α : σ, Real.log ((2 ^ e * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun _ => by
    have hc1 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
      have := Nat.ceil_lt_add_one hTPos4.le
      linarith
    have hlc : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) hTPos4.ne']
      exact Real.log_le_log hc0 hc1
    push_cast
    rw [Real.log_mul (by positivity) (pow_pos hc0 10).ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hNLogY3 : ∀ _α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ e : ℕ) : ℝ) := fun _ => by
    rw [TruncatedStage.log_nat_cast_two_pow]; exact hlo
  have hExLeE : (ex : ℝ) ≤ e := by exact_mod_cast (show ex ≤ e by omega)
  have hExLogLe : (ex : ℝ) * Real.log 2 ≤ (e : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hExLeE hScaleAux24.le
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hNe : 2 * (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ := mul_le_mul hTwoCardLeTheta hELogTwoLeTheta hELogTwoNonneg hThetaPos.le
  have hSumLogPowBound : ∑ _α : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [TruncatedStage.log_nat_cast_two_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg hCardSigmaNonneg hELogTwoNonneg]
  have f32 : ∑ _α : σ, Real.log ((2 ^ ex : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [TruncatedStage.log_nat_cast_two_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [mul_nonneg hCardSigmaNonneg hELogTwoNonneg, mul_le_mul_of_nonneg_left hExLogLe hCardSigmaNonneg]
  have hLogProdLe3 : Real.log ((∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) * ∏ _α : σ, ((2 ^ ex : ℕ) : ℝ)) ≤ Θ ^ 2 := by
    simp only [Finset.prod_const, Finset.card_univ]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, TruncatedStage.log_nat_cast_two_pow,
      TruncatedStage.log_nat_cast_two_pow]
    linarith [mul_le_mul_of_nonneg_left hExLogLe hCardSigmaNonneg]
  have hrange : R + 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) + 20 ≤ Θ ^ 3 := by
    have hlg : Real.log (Θ / (sc.T)⁻¹) = Real.log Θ + Real.log sc.T := by
      rw [div_inv_eq_mul, Real.log_mul hThetaPos.ne' hTPos4.ne']
    have hLogThetaLeLogT : Real.log Θ ≤ Real.log sc.T := Real.log_le_log hThetaPos hThetaPowLe7
    have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
    have hThetaNonneg : (0 : ℝ) ≤ θ := θ.2
    have hA : ((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 3 * (1 + Θ / 500) := by
      rw [hlg]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hB : 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹)) ≤ 200 * Θ * (3 * (1 + Θ / 500)) := by
      calc 200 * ((θ : ℝ) + 2) * Θ * (1 + Real.log (Θ / (sc.T)⁻¹))
          = 200 * Θ * (((θ : ℝ) + 2) * (1 + Real.log (Θ / (sc.T)⁻¹))) := by ring
        _ ≤ 200 * Θ * (3 * (1 + Θ / 500)) := mul_le_mul_of_nonneg_left hA (by positivity)
    linarith
  have hDLe5 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have hTenPowSixLeT : (10 : ℝ) ^ 6 ≤ sc.T := by linarith
    have hTenFourThetaLeT : 10 ^ 4 * Θ ≤ sc.T := by linarith
    have hTenNineThetaLeTSq : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by linarith [mul_le_mul hTenPowSixLeT hTenFourThetaLeT (by positivity) hTPos4.le]
    linarith [mul_le_mul_of_nonneg_left hTenNineThetaLeTSq hHPos.le]
  have hp2 : ∀ k : ℕ, NeZero (2 ^ k) := fun k => ⟨by positivity⟩
  have hPowCeilNeZero : NeZero (2 ^ e * ⌈sc.T⌉₊ ^ 10) :=
    ⟨Nat.pos_iff_ne_zero.mp (Nat.mul_pos (by positivity) (pow_pos (Nat.ceil_pos.mpr hTPos4) _))⟩
  obtain ⟨st, hy, hSaProp, hSaFinal⟩ := hsa (w := w) (sc := sc) (h := h) (η := η) (m := m) (k₀ := k₀)
    (lo := 3 * sc.n * Real.log sc.Y) (U := U) (zc := (m : ℝ) * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n)
    (z := (e : ℝ) * Real.log 2 + 1) (σ := σ) (K := K) (P' := P') (P := P)
    (q := fun _ => 2 ^ e) (qx := fun _ => 2 ^ ex) (q₁ := fun _ => 2 ^ e₂) (q₁' := fun _ => 2 ^ (e₃ + 2 * sc.n))
    (q₃ := fun _ => 2 ^ e₃) (Q := fun _ => 2 ^ e * ⌈sc.T⌉₊ ^ 10) (R := R) (D := D) (o := o) (ε := ε) (δ := δ)
    (δ₁ := δ₁) (S := sc.T ^ (1 / 1000 : ℝ)) (Λ := 2) (e₀ := (sc.T)⁻¹) (auxScale := h * sc.T ^ 2) (S₁ := sc.T)
    (deltaR := (sc.T)⁻¹) (s := Θ) θ u hScaleOk he'' hCuBound hK hP' hP hThetaLeOne hGAux6 hKP hShiftEq6 hTwoCardLogBound hUPlusLogTBound hLogSumLeU hLogPowTwo2 hOneLeELog hLogPowU hLogTwoPowEThreeLower
    hExPowLe hPowTwoMulTTen hPowTLePowEx hPowTLePowETwo hPowTwoMulTPow hPowTLePowCeil hLogCeilBound hControlledApprox hNLogY3 hwAux7 hValSub4 affine_height_linear_forms_le_add_const hLiftComparison hSumLogPowBound f32 hRadius hOneLeTheta hThetaPowLe7 hLogProdLe3 (hR.trans hThetaPowLe7)
    (hrange.trans hThetaCubeLeT) hDLe5
  have hDPlusLogLeH : D + 20 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ 2 * Θ := by
      rw [Real.log_mul hHPos.ne' (by positivity), Real.log_pow]
      push_cast
      linarith
    have hLogHTSqNonneg : 0 ≤ Real.log (h * sc.T ^ 2) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hOneLeH (one_le_pow₀ hOneLeT))
    have hTPowEightLeH : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega)).trans hTLeH
    have h7 : 40 * sc.T ^ 7 ≤ sc.T ^ 8 := by
      have := mul_le_mul_of_nonneg_right (show (40 : ℝ) ≤ sc.T by linarith) (pow_pos hTPos4 7).le
      linarith [this]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 20 * sc.T ^ 6),
      mul_le_mul_of_nonneg_left hThetaPowLe7 (by positivity : (0 : ℝ) ≤ 40 * sc.T ^ 6)]
  have hOShiftBound : o + (20 + 4 * (θ : ℝ)) * (sc.T)⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have h1 : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * (sc.T)⁻¹ := by
      rw [show (-(9 / 10 : ℝ)) = 1 / 10 + (-1) by norm_num, Real.rpow_add hTPos4, Real.rpow_neg_one]
    have h2 : Θ ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 1000 : ℝ) ≤ 1 / 10 by norm_num)
      linarith
    rw [h1]
    linarith [mul_le_mul_of_nonneg_right h2 hInvTNonneg,
      mul_le_mul_of_nonneg_right (show 20 + 4 * (θ : ℝ) ≤ Θ by linarith) hInvTNonneg]
  have hEpsAddLeEta : ε + PrimePowerApproximation.thirdOrderTolerance sc ≤ ε + η := by
    have := TruncatedStage.lowDigitSum_le_nine (sc := sc) (k := 3) (by norm_num)
    unfold PrimePowerApproximation.thirdOrderTolerance
    linarith
  obtain ⟨st', hy'⟩ := HasLocalProductExpansion.mono hDPlusLogLeH hrange hOShiftBound hEpsAddLeEta st
  have hr0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hr1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  refine ⟨⟨st', ?_, ?_, ?_⟩⟩
  · rw [hy', hy]
    exact TransferCertificate.asympMonotone_comap _ (TransferCertificate.asympMonotone_mono (PrimePowerApproximation.asympMonotone_thresholdLift hGAux6 hLiftComparison hSumLogPowBound f32) (by norm_num) le_rfl)
  · intro arg _ hCond hSpec J
    rw [hy']
    refine TransferCertificate.le_mono_error2 (hSaProp arg hCond (fun i => ⟨(hSpec i).1, (hSpec i).2.trans (by linarith)⟩) J) ?_
    rw [Fintype.card_sum]
    push_cast
    have hs : Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ) ≤ 3 / 2 * Real.sqrt (Fintype.card σ) := by
      rw [show (3 / 2 : ℝ) * Real.sqrt (Fintype.card σ) = Real.sqrt ((3 / 2) ^ 2 * Fintype.card σ) by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h4 := TruncatedStage.lowDigitSum_le_nine (sc := sc) (k := 4) (by norm_num)
    have hLowFourNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := Real.rpow_nonneg hTPos4.le _
    calc (δ + PrimePowerApproximation.lowDigitSum sc 4) * Real.sqrt ((Fintype.card σ : ℝ) + Fintype.card σ)
        ≤ (δ + PrimePowerApproximation.lowDigitSum sc 4) * (3 / 2 * Real.sqrt (Fintype.card σ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (2 * δ + η) * Real.sqrt (Fintype.card σ) := by
          linarith [mul_le_mul_of_nonneg_right
            (show 3 / 2 * δ + 3 / 2 * PrimePowerApproximation.lowDigitSum sc 4 ≤ 2 * δ + η by linarith) hr0]
  · intro zeta hζ
    rw [hy']
    refine TransferCertificate.le_mono_error2 (hSaFinal zeta hζ) ?_
    have hCardLe17 : (Fintype.card σ : ℝ) ≤ Θ ^ 4 := by
      linarith [mul_le_mul_of_nonneg_right hOneLeTheta (by positivity : (0 : ℝ) ≤ Θ ^ 3)]
    have hTPowFourPos : (0 : ℝ) < sc.T ^ 4 := by positivity
    have hBoundInvTNine : hKBound6 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ := by
      refine TruncatedStage.approximationError_le_two_inv hOneLeTheta hThetaFourthLe hScalarCondition htT (by positivity) ?_
      calc (sc.T ^ 9)⁻¹ ≤ (sc.T ^ 4)⁻¹ := inv_anti₀ hTPowFourPos (pow_le_pow_right₀ hOneLeT (by norm_num))
        _ ≤ Θ ^ 4 * (sc.T ^ 4)⁻¹ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hOneLeTheta)
    have hBoundCardInvTFour : hKBound6 ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ 2 * (sc.T)⁻¹ :=
      TruncatedStage.approximationError_le_two_inv hOneLeTheta hThetaFourthLe hScalarCondition htT (by positivity)
        (mul_le_mul_of_nonneg_right hCardLe17 (by positivity))
    have h3 := TruncatedStage.lowDigitSum_le_nine (sc := sc) (k := 3) (by norm_num)
    have h2 := TruncatedStage.lowDigitSum_le_nine (sc := sc) (k := 2) (by norm_num)
    have hLowThreeNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := Real.rpow_nonneg hTPos4.le _
    linarith [mul_le_mul_of_nonneg_right h3 hr0, mul_le_mul_of_nonneg_right h2 hr0,
      mul_le_mul_of_nonneg_left hr1 hLowDigitSumNonneg, mul_le_mul_of_nonneg_left hr1 hInvTNonneg,
      mul_le_mul_of_nonneg_right (show 55 * (sc.T)⁻¹ + 8 * PrimePowerApproximation.lowDigitSum sc 9 ≤ η by linarith) hr0]

end ZetaTheory.SieveParams.Sieve
