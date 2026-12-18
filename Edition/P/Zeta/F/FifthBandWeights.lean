/- Reading edition
Proves monotone maps preserve bounded profiles, elementary NNReal inequalities for
division by five, and that fifth band weights stay within bounds. Then assembles a
uniform stack approximation for the fivefold rescaled family with band weights. Plain
field name `scale9` is the scale hypotheses package. It has no index pair here, so it
cannot be renamed.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BaseGridBandAndWeightIdentities
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.G.GradedFamilyModulusContinuity
public import P.Zeta.C.CappedProfileValuationTransfer
public import P.Zeta.V.ValuationDominationOperations
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.M.ModulusChangeForCappedStacks
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.T.TopScaleGridApproximationCriteria

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.RescaledBox.FifthWeights

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter ZetaTheory.Base

theorem bounds_comp_monotone {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (hFZero : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : WeightSystem.withinBounds (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, hZero, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [hZero j k hj, hFZero], fun j k hNonzero => hsupp j k ?_⟩
  intro h0
  apply hNonzero
  simp only [h0, hFZero]

theorem toBoundedStep_comp (P : WeightSystem) (f : ℝ≥0 → ℝ≥0) (hFZero : f 0 = 0) (h η : ℝ) :
    WeightSystem.toBoundedStep (fun j k => f (P j k)) h η = fun j μ => f (P.toBoundedStep h η j μ) := by
  funext j μ
  unfold WeightSystem.toBoundedStep
  split_ifs <;> simp [hFZero]

theorem log_mul_million_le {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have hSqrtSLower : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hLogSSqrt : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hSqrtSLower)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right hSqrtSLower ht
  linarith

theorem half_mul_le_one {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem error_budget_nine {sc : InfiniteDepthScaling} (hOneLeT : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * PrimePowerApproximation.lowDigitSum sc 4 + 11 * PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
  have hTPos : 0 < sc.T := by linarith
  have hLowDigitFourEq : PrimePowerApproximation.lowDigitSum sc 4 = PrimePowerApproximation.lowDigitSum sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg hTPos.le, ← Real.rpow_add hTPos]
    norm_num
  have hLowDigitOneLeFour : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos hTPos _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have hLowDigitNineNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTPos.le _
  have h21 : 21 * PrimePowerApproximation.lowDigitSum sc 4 ≤ PrimePowerApproximation.lowDigitSum sc 9 := by
    rw [hLowDigitFourEq]
    calc 21 * (PrimePowerApproximation.lowDigitSum sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = PrimePowerApproximation.lowDigitSum sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ PrimePowerApproximation.lowDigitSum sc 9 * 1 := mul_le_mul_of_nonneg_left hinv hLowDigitNineNonneg
      _ = PrimePowerApproximation.lowDigitSum sc 9 := mul_one _
  linarith

theorem blockVector_le_one2 (r i j : ℕ) (k : ℤ) : shiftedRampWeight r i j k ≤ 1 := by
  unfold shiftedRampWeight
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem bandBlockWeight_le_one (η : ℝ) (m i j : ℕ) (k : ℤ) : bandBlockWeight η m i j k ≤ 1 := by
  unfold bandBlockWeight
  split_ifs
  · exact blockVector_le_one2 _ _ _ _
  · exact zero_le_one

theorem div_five_le_fifth {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 / 5 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem div_five_le_one {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  have := z.2
  linarith

theorem fifth_weight_within_bounds {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (fifthBandBlockWeight η m i).withinBounds m 0 (MatrixExpBound.topScaleIndex η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNonzero => ?_⟩
  · simp only [fifthBandBlockWeight, bandBlockWeight]
    split_ifs
    · unfold shiftedRampWeight
      gcongr
    · exact le_rfl
  · simp only [fifthBandBlockWeight]
    exact div_five_le_one (bandBlockWeight_le_one η m i j k)
  · simp only [fifthBandBlockWeight, bandBlockWeight]
    split_ifs
    · unfold shiftedRampWeight
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by
        rw [le_div_iff₀ hm0]
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      simp [Real.toNNReal_eq_zero.2 (by linarith : (1 : ℝ) - ((i : ℝ) + j) / m ≤ 0)]
    · simp
  · have hb : insideCentralWindow η k := by
      by_contra hk
      apply hNonzero
      simp [fifthBandBlockWeight, bandBlockWeight, hk]
    obtain ⟨h1, h2⟩ := hb
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hk))
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hk' hη.le)
      linarith
    · have hl : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := (Real.le_log_iff_exp_le (by norm_num)).2 h2
      have hLogLt : Real.log (8 / 5) < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hlt : (k : ℝ) + 1 < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have : k + 1 < MatrixExpBound.topScaleIndex η := by
        unfold MatrixExpBound.topScaleIndex
        exact Int.lt_ceil.2 (by push_cast; exact hlt)
      omega

theorem fifth_step_le_one {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) : (fifthBandBlockWeight η m i).toBoundedStep h η j μ ≤ 1 := by
  unfold WeightSystem.toBoundedStep
  split_ifs
  · exact div_five_le_one (bandBlockWeight_le_one η m i j _)
  · exact zero_le_one

theorem fifth_step_le_fifth {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) :
    (fifthBandBlockWeight η m i).toBoundedStep h η j μ ≤ 1 / 5 := by
  unfold WeightSystem.toBoundedStep
  split_ifs
  · exact div_five_le_fifth (bandBlockWeight_le_one η m i j _)
  · exact zero_le

theorem band_step_eq_five_smul {η : ℝ} (h : ℝ) (m i : ℕ) :
    (bandBlockWeight η m i).toBoundedStep h η = (5 : ℝ≥0) • (fifthBandBlockWeight η m i).toBoundedStep h η := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold WeightSystem.toBoundedStep
  split_ifs
  · simp only [fifthBandBlockWeight]
    field_simp
  · simp

end ZetaTheory.Base.RescaledBox.FifthWeights

namespace ZetaTheory.Base.RescaledBox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter ZetaTheory.Base

set_option maxHeartbeats 800000 in
open FifthWeights in
theorem rescaled_dominates_valuation (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : CoordIndex2 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      HasUniformPathApproximation y R' D o → AsympMonotone y S Λ e →
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (fifthBandBlockWeight η m α.2).toBoundedStep h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((tieredRampWeight kl logTwoSteps m α.2).toBoundedStep h η), (∀ α, CellApproximationBounds (ζ α)) →
        Le liftAdd y (StructuralData.stack fun α => (ζ α).toStructuralData) e₁) →
      UniformStackApproximation sc (fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) (StructuralData.smul 5 (changeModulus (1 / 5) (fun _ : CoordIndex2 κ m => W) y)) (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (5 * δ + lowDigitSum sc 9) := by
  obtain ⟨constC, hC⟩ := ZetaTheory.DefectVanishesOn.HalfThresholdStage.FifthWeights.weights_and_approximant_of_topScale hH
  refine ⟨constC, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC ce hce
  refine ⟨0, c₁ + 10000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ H W _ hWBound hWLower y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ _ _ _ hStepLe hFinal
    _ _ hValSub4 _
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hΘ : (100 : ℝ) ≤ Θ := H.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLe : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) H.hThetaPowBound
  have hThetaTenLeRoot : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) hThetaPowLe (by positivity)
  have hTenPowLeRoot : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hRoot := log_mul_million_le hTenPowLeRoot
  have hLogTRoot : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow hTPos]; ring
  have hThetaPowMono : Θ ^ 3 ≤ Θ ^ 10 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
  have hHundredLeThetaNine : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ hOneLeTheta (by norm_num))
  have hHundredThetaLeRoot : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right hHundredLeThetaNine (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hAdmissible : PrimePowerApproximation.isAdmissible2 sc := H.prime_power_scale_of_bounds
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [CoordIndex2, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.hmLeTheta2
    have hκ : (κ : ℝ) ≤ Θ := H.hKappaLeTheta
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hσ : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : Θ * (2 * Θ) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have hInvTLeFifth : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hHundredLeT
    have e : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by push_cast; ring
    rw [e]; linarith
  have hη : 0 < η := H.hη
  have eta_le_one_div_fifty : η ≤ 1 / 50 := H.eta_le_one_div_fifty
  have hEtaInvLe : η⁻¹ ≤ sc.T - 1 := by linarith [H.hInvEtaLeTheta]
  have hmn : m ≤ sc.n := H.mLeN
  have hm1 : 1 ≤ m := H.m_pos
  have hStepProp : ∀ α : CoordIndex2 κ m, (fifthBandBlockWeight η m α.2).withinBounds m 0 (MatrixExpBound.topScaleIndex η) := fun α => fifth_weight_within_bounds hη hm1 _
  have hp : ∀ (α : CoordIndex2 κ m) j μ, (fifthBandBlockWeight η m α.2).toBoundedStep h η j μ ≤ 1 := fun α j μ =>
    fifth_step_le_one h m α.2 j μ
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hWPos : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have hWLeN : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hWPos.le (one_le_pow₀ hOneLeT)) hWBound
  have hq4 : (W : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (Nat.cast_nonneg _)) hWBound
  have hLogNLe : Real.log N ≤ Θ := H.hNLeTwoTheta
  have hLogSumLe : Real.log N + 30 * Real.log sc.T ≤ U := by linarith
  have hLoLeY : sc.lo ≤ sc.Y := by
    obtain ⟨memberS, hPBound⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
    exact ((sc.bounded2 memberS hPBound).1).trans (sc.bounded2 memberS hPBound).2
  have hOneLeH : 1 ≤ h := le_trans (one_le_pow₀ hOneLeT) H.scale9.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hProdPowLeY : (h * sc.T) ^ c ≤ sc.Y := le_trans H.scale9.lamLower hLoLeY
  have hOneLeY : 1 ≤ sc.Y := le_trans (one_le_pow₀ hOneLeHT) hProdPowLeY
  have hYPos : 0 < sc.Y := by linarith
  have hLogYNonneg : 0 ≤ Real.log sc.Y := Real.log_nonneg hOneLeY
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hLogQBound : ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q := by
    intro Q _ hQ
    have hQPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hpos : 0 < sc.Y ^ sc.n * (h * sc.T) ^ c := by positivity
    rw [← Real.log_le_log_iff hpos hQPos, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hc' : Real.log ((h * sc.T) ^ c) ≤ Real.log sc.Y := Real.log_le_log (by positivity) hProdPowLeY
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) hLogYNonneg]
  have hMonotoneMapEstimate : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : CoordIndex2 κ m),
      (∀ j μ, gg j μ = f ((fifthBandBlockWeight η m α.2).toBoundedStep h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q → Real.log Q ≤ sc.T →
      Nonempty (w.VanishingWeights sc Q gg) := by
    intro f hf hFZero hf1 gg α hg Q _ hQ hQBounds2
    have hGgEq : gg = fun j μ => f ((fifthBandBlockWeight η m α.2).toBoundedStep h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst hGgEq
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (fifthBandBlockWeight η m α.2 j k))
      H.scale9 hη eta_le_one_div_fifty hEtaInvLe hmn (bounds_comp_monotone (hStepProp α) f hf hFZero hf1)).1 Q (hLogQBound Q hQ) hQBounds2
    rwa [toBoundedStep_comp _ _ hFZero] at key
  have hex : ∀ (Q : CoordIndex2 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) ((fifthBandBlockWeight η m α.2).toBoundedStep h η)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun j μ => min ((fifthBandBlockWeight η m α.2).toBoundedStep h η j μ) (1 / 5))) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun j μ => (fifthBandBlockWeight η m α.2).toBoundedStep h η j μ - 1 / 5)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (fifthBandBlockWeight η m α.2).toBoundedStep h η)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • ((fifthBandBlockWeight η m α.2).toBoundedStep h η +
          fun j μ => min ((fifthBandBlockWeight η m α.2).toBoundedStep h η j μ) (1 / 5)))) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • ((fifthBandBlockWeight η m α.2).toBoundedStep h η +
          fun j μ => (fifthBandBlockWeight η m α.2).toBoundedStep h η j μ - 1 / 5))) := by
    intro Q _ _ hQBounds2 α
    have hLogQLower := (hQBounds2 α).1
    have hLogQLe : Real.log (Q α) ≤ sc.T := by linarith [(hQBounds2 α).2]
    refine ⟨hMonotoneMapEstimate (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) hLogQLower hLogQLe,
      hMonotoneMapEstimate (fun z => min z (1 / 5)) (fun _ _ hab5 => min_le_min_right _ hab5) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) hLogQLower hLogQLe,
      hMonotoneMapEstimate (fun z => z - 1 / 5) (fun _ _ hab5 => tsub_le_tsub_right hab5 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) hLogQLower hLogQLe,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ hab5 => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => half_mul_le_one (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) hLogQLower hLogQLe,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 5)))
        (fun _ _ hab5 => by dsimp only; gcongr) (by simp)
        (fun z hz => half_mul_le_one ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hLogQLower hLogQLe,
      hMonotoneMapEstimate (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 5)))
        (fun _ _ hab5 => by dsimp only; gcongr) (by simp)
        (fun z hz => half_mul_le_one ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) hLogQLower hLogQLe⟩
  have hcell : ∀ α : CoordIndex2 κ m, ∃ ζ : CellStableFamily w sc W
      (fun j μ => (fifthBandBlockWeight η m α.2).toBoundedStep h η j μ - 1 / 5), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α
    have hε0 : 0 < ε := H.ε_pos
    have h5 : (5 : ℝ) ≤ 16 / ε := by
      rw [le_div_iff₀ hε0]; linarith [H.epsBound]
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => fifthBandBlockWeight η m α.2 j k - 1 / 5)
      H.scale9 hη eta_le_one_div_fifty hEtaInvLe hmn (bounds_comp_monotone (hStepProp α) (fun z => z - 1 / 5) (fun _ _ hab5 => tsub_le_tsub_right hab5 _)
        (zero_tsub _) (fun z hz => tsub_le_self.trans hz))).2 W ?_ ?_
    · rwa [toBoundedStep_comp _ (fun z => z - 1 / 5) (zero_tsub _)] at key
    · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h5 m) (by positivity)) hWLower
    · have := Real.log_le_log hWPos hWLeN
      linarith
  have hApprox := PrimePowerApproximation.dominates_valuation_change_modulus (p := fun α : CoordIndex2 κ m => (fifthBandBlockWeight η m α.2).toBoundedStep h η)
    (θ := (1 / 5 : ℝ≥0)) (q' := fun _ : CoordIndex2 κ m => W)
    hAdmissible hσ hU' hθ hInvTLeFifth hp (fun _ => hq4) (fun _ => hLogSumLe) y hex hcell hValSub4
  have hChangedModulusApprox : UniformStackApproximation sc (fun α : CoordIndex2 κ m => (fifthBandBlockWeight η m α.2).toBoundedStep h η)
      (changeModulus (1 / 5) (fun _ : CoordIndex2 κ m => W) y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (δ + lowDigitSum sc 4) := by
    convert hApprox using 2 with α
    funext j μ
    exact (inf_of_le_left (fifth_step_le_fifth h m _ _ _)).symm
  have hAdjustedULeRoot : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLargeQ : ∀ (Q : CoordIndex2 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) ((fifthBandBlockWeight η m α.2).toBoundedStep h η)) := by
    intro Q _ _ hQBounds2 α
    exact hMonotoneMapEstimate (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α)
      (hQBounds2 α).1 (by linarith [(hQBounds2 α).2])
  have hSmulDominance := PrimePowerApproximation.dominates_valuation_smul (q := fun _ : CoordIndex2 κ m => N) (y := changeModulus (1 / 5) (fun _ : CoordIndex2 κ m => W) y)
    (p := fun α : CoordIndex2 κ m => (fifthBandBlockWeight η m α.2).toBoundedStep h η) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 10 * Real.log sc.T) (δ := δ + lowDigitSum sc 4) hAdmissible hσ hAdjustedULeRoot 5
  have hSmulLargeQ := hSmulDominance hLargeQ
  have hScaledApprox := hSmulLargeQ hChangedModulusApprox
  have hFamEq : (fun α : CoordIndex2 κ m => (bandBlockWeight η m α.2).toBoundedStep h η) =
      fun α => (5 : ℝ≥0) • (fifthBandBlockWeight η m α.2).toBoundedStep h η := by
    funext α
    exact band_step_eq_five_smul h m α.2
  rw [hFamEq]
  refine WeightedStepFiberCompatibility.dominance_mono_upper_error le_rfl ?_ hScaledApprox
  have hb := error_budget_nine hOneLeT (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
  have h4 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have h1 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hFiveCastEq : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
  rw [hFiveCastEq]
  linarith

end ZetaTheory.Base.RescaledBox
