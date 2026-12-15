/- Reading edition
Shows that admissible parameters with z between 100 and the scale bound produce tower
sandwich bounds for the frame built from the step data and the top scale index.
-/

module

public import P.Zeta.A.AdmissibleDefectScaleConsequences
public import P.Zeta.G.GoodModuliForGridIntervals
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.B.BoundedStepLogarithmicBands

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ParameterSetup

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem exists_exponents_for_tower_sandwich : ∀ c' : ℕ, ∃ threshold3 C₀ : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ, ∀ {B x bound12 Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50), 1 ≤ x → admissibleDefect ce c C₀ B x bound12 Θ sc h η M →
    100 ≤ z → z ≤ bound12 → sc.n * Real.log sc.Y ≤ z → ZetaTheory.TowerSandwichBounds c' sc (ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (MatrixExpBound.topScaleIndex η)) Θ z := by
  intro c'
  refine ⟨c', 3, fun ce hce => ⟨c' + 1, ?_⟩⟩
  intro B x bound12 Θ sc h η M z hh hη eta_le_one_div_fifty hx st hz hZBound hnz
  have hcc : c' ≤ c' + 1 := by omega
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) st.step.ge
  have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneLeTheta (by omega)) st.step.pow_le
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans st.scale9.hPowLeH
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := by nlinarith
  set g := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (MatrixExpBound.topScaleIndex η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hLogOnePointEightPos : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogOnePointEightLe : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hIndexDiffNonneg : (0 : ℤ) ≤ MatrixExpBound.topScaleIndex η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg hLogOnePointEightPos.le hη.le)
  have hKIntEq : ((g.K : ℕ) : ℤ) = MatrixExpBound.topScaleIndex η := by
    show (((MatrixExpBound.topScaleIndex η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg hIndexDiffNonneg, sub_zero]
  have hKRealEq : (g.K : ℝ) = ((MatrixExpBound.topScaleIndex η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, hKIntEq]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [hKRealEq]
    exact (Int.ceil_lt_add_one _).le
  have hKMulEtaLeLogAddEta : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hKLeTheta : (g.K : ℝ) ≤ Θ := by
    have hinv : η⁻¹ ≤ Θ := st.step.eta
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul hLogOnePointEightLe hinv (inv_nonneg.2 hη.le) (by norm_num)
    have h3 : (100 : ℝ) ≤ Θ := st.step.ge
    linarith
  have hExpFiftiethLeTenNinths : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  have hExpKEtaLeTwo : Real.exp (g.K * g.η) ≤ 2 := by
    show Real.exp ((g.K : ℝ) * η) ≤ 2
    have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 hKMulEtaLeLogAddEta
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 eta_le_one_div_fifty
    linarith
  have hInvPowSuccLeInvPow : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hcc)
  have hGConditions : ScaleConditions2 c' sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, hKLeTheta.trans hThetaLeT, hExpKEtaLeTwo.trans (by linarith [sc.hundred_le_T]), ?_, ?_, ?_, st.scale9.lowerBound4,
      fun P hP => ⟨(st.scale9.thin P hP).1, (st.scale9.thin P hP).2.trans ?_⟩, st.scale9.tauLe⟩
    · rw [st.scale9.eEq]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hce)
    · rw [hβ]
      exact st.scale9.hLowScale
    · rw [hβ]
      exact (pow_le_pow_right₀ hOneLeT hcc).trans st.scale9.hPowLeH
    · rw [hβ]
      exact (pow_le_pow_right₀ hOneLeHT hcc).trans st.scale9.lamLower
    · rw [hβ]
      exact (pow_le_pow_right₀ hOneLeHT hcc).trans st.scale9.lambdaLe
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hn : (sc.n : ℝ) ≤ z := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hNonzero
      rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
      have h1 := sc.ω.weightSum3
      rw [hNonzero, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ sc.Y := by
      have h1 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P hP
      exact le_trans h1 (sc.bounded2 P hP).2
    have hExpOneLeThree : Real.exp 1 ≤ 3 := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num)
      linarith [(abs_le.1 h1).2]
    have hOneLeLogY : 1 ≤ Real.log sc.Y := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  refine ⟨hGConditions, hz, hZBound.trans st.hScaleBoundLeTheta, (pow_le_pow_right₀ hOneLeTheta hcc).trans st.step.pow_le, hn, hnz, hKLeTheta, hExpKEtaLeTwo,
    ?_, ?_⟩
  · show η ≤ (z ^ 3)⁻¹
    have hZPos : (0 : ℝ) < z := by linarith
    have h1 : bound12 ^ (-((3 : ℕ) : ℝ)) = (bound12 ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by linarith [st.hScaleLower5]), Real.rpow_natCast]
    have h2 := st.etaLe
    rw [h1] at h2
    exact h2.trans (inv_anti₀ (pow_pos hZPos 3) (pow_le_pow_left₀ hZPos.le hZBound 3))
  · rw [hβ]
    exact (pow_le_pow_right₀ hOneLeHT hcc).trans st.scale9.scaleCondition

end ZetaTheory.SieveParams.Sieve.ParameterSetup
