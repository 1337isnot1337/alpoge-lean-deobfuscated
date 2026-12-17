/- Reading edition
Establishes monotonicity of scale bounds in the exponent, of uniform weight approximations
and stack approximations in the upper endpoint, and of the stage transfer bound in its
exponent. It preserves weight bounds under truncated subtraction, selects a dyadic divisor
within a factor of two, and bounds a small multiple of an inverse scale. Warning:
`hOneLeT5` carries two meanings, `dominance_of_smaller_upper` and
`dominance_mono_upper_error` state stack approximation with no dominance, and
`ScaleBounds7`, `threshold_le_half` and `log_square_le_of_size` are shared names.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem ScaleBounds7.mono {c c' : ℕ} {Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M : ℕ} (hc : c ≤ c') (hE : ScaleBounds7 c' Θ sc h η M) :
    ScaleBounds7 c Θ sc h η M := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.prime_power_scale_of_bounds.1
  have hPowerLowerBound : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hTenLeT : (10 : ℝ) ≤ sc.T := hPowerLowerBound.trans hT
  have hOneLeT5 : 1 ≤ sc.T := le_trans (by norm_num) hTenLeT
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTenLeT
  have hExpOneLeT : Real.exp 1 ≤ sc.T := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hTenLeT
  have hΘ : 1 ≤ Θ := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) hExpOneLeT
    rw [Real.log_exp] at h1
    exact h1.trans hE.log_square_le_of_size
  have hh : 1 ≤ h := (one_le_pow₀ hOneLeT5).trans hE.threshold_le_half
  have hOneLeMul : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh hOneLeT5
  have hG : 1 ≤ sc.G := (one_le_pow₀ hOneLeMul).trans hE.scaleCondition
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (pow_pos hTPos c) (pow_le_pow_right₀ hOneLeT5 hc)
  refine ⟨hE.prime_power_scale_of_bounds, ?_, hE.hLowScale, ?_, ?_, hE.lowerBound4, ?_, hE.tauLe, ?_, ?_, ?_, hE.hMLePow, hE.etaPos, ?_, hE.log_square_le_of_size,
    hE.nLe, hE.secondUpperBound, hE.rpowEq, ?_⟩
  · exact hE.power_bound.trans hinv
  · exact (pow_le_pow_right₀ hOneLeMul hc).trans hE.lamLower
  · exact (pow_le_pow_right₀ hOneLeMul hc).trans hE.lambdaLe
  · intro P hP
    obtain ⟨h1, h2⟩ := hE.thin P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hinv]) (Nat.cast_nonneg _))⟩
  · exact (pow_le_pow_right₀ hOneLeMul hc).trans hE.scaleCondition
  · exact (pow_le_pow_right₀ hΘ hc).trans hE.powerBound2
  · exact (pow_le_pow_right₀ hOneLeT5 hc).trans hE.threshold_le_half
  · exact hE.etaLe.trans (Real.rpow_le_rpow_of_exponent_le hΘ (neg_le_neg (Nat.cast_le.2 hc)))
  · exact (pow_le_pow_right₀ hG hc).trans hE.lambdaLower2

theorem HasLocalProductExpansion.congr_weights_preserving_y {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {P P' : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε : ℝ} (hP : P = P')
    (s : HasLocalProductExpansion w sc h η P q D R o ε) : ∃ s' : HasLocalProductExpansion w sc h η P' q D R o ε, s'.y = s.y := by
  subst hP
  exact ⟨s, rfl⟩

theorem HasUniformWeightApproximations.mono {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U U' zc : ℝ} (hU : U ≤ U')
    (hS : HasUniformWeightApproximations w sc h η m k₀ k₁ lo U' zc) : HasUniformWeightApproximations w sc h η m k₀ k₁ lo U zc := by
  intro P hP
  obtain ⟨h1, h2⟩ := hS P hP
  exact ⟨fun Q _ hlo hU' => h1 Q hlo (hU'.trans hU), fun q _ hz hU' => h2 q hz (hU'.trans hU)⟩

theorem dominance_of_smaller_upper {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : StructuralData w (Box q)} {lo U U' δ : ℝ}
    (hU : U' ≤ U) (h : PrimePowerApproximation.UniformStackApproximation sc p y lo U δ) : PrimePowerApproximation.UniformStackApproximation sc p y lo U' δ := by
  intro Q _ hQ hIntervalBounds J
  exact h Q hQ (fun α => ⟨(hIntervalBounds α).1, (hIntervalBounds α).2.trans hU⟩) J

theorem exists_dyadic_divisor_near_ratio {N : ℕ} {Y : ℝ} (hN : ∃ j : ℕ, N = 2 ^ j) (hY : 1 ≤ Y) (hYLeN : Y ≤ N) :
    ∃ d : ℕ, d ∣ N ∧ (∃ i : ℕ, d = 2 ^ i) ∧ Y * d ≤ N ∧ (N : ℝ) ≤ 2 * Y * d := by
  obtain ⟨j, rfl⟩ := hN
  classical
  have hYLePowJ : Y ≤ (2 : ℝ) ^ j := by exact_mod_cast hYLeN
  have hex : ∃ k : ℕ, Y ≤ (2 : ℝ) ^ k := ⟨j, hYLePowJ⟩
  set k := Nat.find hex with hk
  have hYLePowK : Y ≤ (2 : ℝ) ^ k := Nat.find_spec hex
  have hkj : k ≤ j := Nat.find_min' hex hYLePowJ
  have hPowLeTwoY : (2 : ℝ) ^ k ≤ 2 * Y := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hlt : ¬ Y ≤ (2 : ℝ) ^ k' := Nat.find_min hex (by omega)
      push_neg at hlt
      rw [hk', pow_succ]
      linarith
  have hsplit : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (j - k) : ℕ) : ℝ) := by
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' hkj]
  refine ⟨2 ^ (j - k), pow_dvd_pow 2 (Nat.sub_le j k), ⟨j - k, rfl⟩, ?_, ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hYLePowK (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hPowLeTwoY (by positivity)

theorem excess_weights_within_bounds {σ : Type} {P : σ → WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (hP : ∀ α, (P α).withinBounds m k₀ k₁) (α : σ) :
    (excessWeights θ P α).withinBounds m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP α
  refine ⟨fun k a b hab => tsub_le_tsub_right (h1 k hab) θ, fun j k => tsub_le_self.trans (h2 j k),
    fun j k hj => by simp [excessWeights, h3 j k hj], fun j k hJK => h4 j k ?_⟩
  intro h0
  apply hJK
  simp [excessWeights, h0]

theorem HasLocalProductExpansion.mono {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {D R o ε D' R' o' ε' : ℝ} (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o')
    (hε : ε ≤ ε') (s : HasLocalProductExpansion w sc h η P q D R o ε) : ∃ s' : HasLocalProductExpansion w sc h η P q D' R' o' ε', s'.y = s.y := by
  exact ⟨⟨s.ζ, s.good, s.y, pathApprox_mono s.rat hR hD ho, fun X hX =>
    (s.controlled_approx_of_same_point X hX).trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩, rfl⟩

theorem dominance_mono_upper_error {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ]
    {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {y : StructuralData w (Box q)} {lo U U' δ δ' : ℝ}
    (hU : U' ≤ U) (hδ : δ ≤ δ') (h : PrimePowerApproximation.UniformStackApproximation sc p y lo U δ) : PrimePowerApproximation.UniformStackApproximation sc p y lo U' δ' := by
  intro Q _ hQ hIntervalBounds J
  exact ZetaTheory.TransferCertificate.le_mono_error2 (h Q hQ (fun α => ⟨(hIntervalBounds α).1, (hIntervalBounds α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

theorem stage_transfer_bound_mono_exponent {σ Pl Rest : Type} [Fintype σ] [Fintype Pl] {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {a k c c' : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0} (hc : c ≤ c')
    (hΘ : 1 ≤ Θ) (hLamNonneg : 0 ≤ lam) (hε : 0 ≤ ε) (hϖ : 0 ≤ ϖ) (hh : 0 ≤ h) :
    stageTransferBound sc h η m k₀ k₁ e f A a k c Θ lam ε ϖ t ≤ stageTransferBound sc h η m k₀ k₁ e f A a k c' Θ lam ε ϖ t := by
  unfold stageTransferBound
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have ho : 0 ≤ o₁ sc := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    exact Real.rpow_nonneg hTPos.le _
  have hEtaRootNonneg : 0 ≤ η ^ (1 / 4 : ℝ) := by
    rcases le_or_gt 0 η with h0 | h0
    · exact Real.rpow_nonneg h0 _
    · rw [Real.rpow_def_of_neg h0]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).le <;> linarith [Real.pi_pos]
  have hs1 := Real.sqrt_nonneg ϖ
  have hSqrtONonneg := Real.sqrt_nonneg (o₁ sc)
  have hSqrtProdNonneg := Real.sqrt_nonneg (k * lam * h * ϖ)
  have ht : (0 : ℝ) ≤ t := t.2
  have hr : 0 ≤ sc.T ^ (-(1 / 300 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hm1 := mul_nonneg hLamNonneg (show 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) by linarith)
  have hMulNonneg := mul_nonneg (add_nonneg hLamNonneg hh) hr
  have hB : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
      (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by linarith
  have hPowMonoTheta : Θ ^ c ≤ Θ ^ c' := pow_le_pow_right₀ hΘ hc
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPowMonoTheta (Nat.cast_nonneg (Fintype.card σ))) hB
  linarith

theorem three_hundred_mul_delta_le_o_one {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {deltaR : ℝ} (h : deltaR ≤ (sc.T)⁻¹) : 300 * deltaR ≤ o₁ sc := by
  have hOneLeT5 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hPowerLowerBound : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
  have hTenLeT : (10 : ℝ) ≤ sc.T := hPowerLowerBound.trans hOneLeT5
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) hTenLeT
  have hOneLeT : 1 ≤ sc.T := le_trans (by norm_num) hTenLeT
  have hTLarge4 : (90000 : ℝ) ≤ sc.T :=
    (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5 ≤ 5000))).trans hOneLeT5
  have hsq : (300 : ℝ) ≤ Real.sqrt sc.T := by nlinarith only [Real.sq_sqrt hTPos.le, Real.sqrt_nonneg sc.T, hTLarge4]
  have h1 : (300 : ℝ) ≤ sc.T ^ ((242 : ℝ) / 243) := by
    rw [Real.sqrt_eq_rpow] at hsq
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  have h2 : o₁ sc = sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹ := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos]
    norm_num
  calc 300 * deltaR ≤ 300 * sc.T⁻¹ := by linarith only [h]
    _ ≤ sc.T ^ ((242 : ℝ) / 243) * sc.T⁻¹  := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hTPos.le)
    _ = o₁ sc := h2.symm
end ZetaTheory.WeightedStepFiberCompatibility
