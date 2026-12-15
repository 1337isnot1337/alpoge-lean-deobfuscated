/- Reading edition
Produces constants for which the stage hypotheses force the derived radius, displacement,
error, valuation and modulus parameters to satisfy the inequalities needed by the next
approximation step.
-/

module

public import P.Zeta.P.ParameterRegimeForProfileStage
public import P.Zeta.S.SumTypeAndProductReindexing
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.S.ScalePowerAndErrorInequalities
public import P.Zeta.D.DoubledIndexSquareRootEstimates
public import P.Zeta.F.FrameAndModulusSetup
public import P.Zeta.W.WideProfileSupportAndWeightIdentities
public import P.Zeta.G.GridProfileCapAndExcess
public import P.ZeroEstimates.V.VanishingWeightsWithWiderScale

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

set_option maxHeartbeats 800000 in
theorem exists_stage_parameter_bounds : ∀ (c₀ : ℕ) (CA : ℝ), ∃ (threshold3 : ℕ) (C : ℝ), 2 ≤ C ∧ CA ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) (k₀ : ℤ) (a b : σ → WeightSystem) (D R o e U δ δ₁ Condition const2 em : ℝ),
    satisfiesStageHypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ Condition const2 em →
    ∀ q' : σ → ℕ, (∀ i, q' i = 2 ^ (5 * sc.n)) →
    ∀ R₀ D₀ gramError ε : ℝ,
      R₀ = 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T →
      D₀ = N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) → gramError = Real.sqrt N' * o + 1 / sc.T → ε = e + 2 / sc.T →
    (1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o ∧ R ≤ sc.T ∧ (N' : ℝ) ≤ sc.T ∧
        N' * D ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧ R ^ 2 ≤ N') ∧
      (1 ≤ R₀ ∧ R₀ ≤ sc.T ∧ 0 ≤ D₀ ∧ D₀ ≤ h * sc.T ∧ 0 ≤ gramError ∧ gramError ≤ ((2 * Θ) ^ 10)⁻¹ ∧ 0 ≤ ε ∧ ε ≤ 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      D₀ - N' * ∑ i : σ, totalProfileMass sc.n (pairStep3 h η a (Sum.inr i)) *
          (Real.log (modulusPair σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      2 * N' * ∑ i : σ, Real.log (modulusPair σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) ≤ Condition ∧
      Real.sqrt N' * (e * Real.sqrt (Fintype.card σ)) + Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N', (2 / sc.T) ^ 2) ≤
        ε * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) ∧
      D₀ - N' * ∑ i : σ, totalProfileMass sc.n (pairStep3 h η a (Sum.inr i)) *
          (Real.log (modulusPair σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) +
        sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N' * (D - h * (∑ α, WeightSystem.wt (cappedProfile (a α) (1 / 2)) η m 0 (topScaleIndex η)) * (eq * Real.log 2)) +
          C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N' ∧
      gramError + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        (C * e + PrimePowerApproximation.lowDigitSum sc 9) * Real.sqrt (Fintype.card (σ × Fin N')) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        Real.sqrt (Fintype.card (σ × Fin N')) ∧
      N' * const2 + 2 * (2 * Θ) ^ 10 ≤ C * N' * (const2 + Θ ^ C) ∧ N' * em ≤ C * N' * em := by
  intro c₀ CA
  refine ⟨0, max CA 1000, le_trans (by norm_num) (le_max_right _ _), le_max_left _ _, fun ce _ =>
    ⟨max (2 * c₀ + 1) 10000, ?_⟩⟩
  intro c hc Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ Condition const2 em hH q' hq' R₀ D₀ gramError ε
    hR₀ hWeightBound22 hUpsilonDef hε
  subst hR₀ hWeightBound22 hUpsilonDef hε
  have hn := hH.n_eq
  subst hn
  haveI : Nonempty σ := hH.nonempty
  have hS := hH.step
  have hThousandLe : (1000 : ℝ) ≤ max CA 1000 := le_max_right _ _
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hTenThousand : 10000 ≤ c := le_trans (le_max_right _ _) hc
  have hTwoCZero : 2 * c₀ + 1 ≤ c := le_trans (le_max_left _ _) hc
  have hThetaPowLeT : Θ ^ 10000 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta hTenThousand).trans hS.pow_le
  have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneLeTheta (by norm_num)) hThetaPowLeT
  have hThetaCubeLeT : Θ * Θ ^ 2 ≤ sc.T := le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ hOneLeTheta (by norm_num)) hThetaPowLeT
  have hN1 : (1 : ℝ) ≤ N' := le_trans (one_le_pow₀ hOneLeTheta) hH.alphaSizeBound
  have hP :=
    ScaleInequalities2.scale_and_error_bounds hHundredLeT hHundredLeTheta hThetaPowLeT hN1 hH.hNLeTwoTheta hH.oNonneg hH.scaled_neg_pow_le_neg_pow
  clear hThetaPowLeT hTenThousand
  have hTEightLeH : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ hOneLeT (by omega : 8 ≤ c)).trans hH.scale9.hPowLeH
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hTEightLeH
  have hhPos : (0 : ℝ) < h := by linarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hLogHTLe : Real.log (h * sc.T) ≤ Θ := hS.hT
  have hLogHTNonneg : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hOneLeHT
  have hLogTLeTheta : Real.log sc.T ≤ Θ := (Real.log_le_log hTPos (le_mul_of_one_le_left hTPos.le hOneLeH)).trans hLogHTLe
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hOneLeLogT : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos]
    linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log ((h * sc.T) ^ 2) = 2 * Real.log (h * sc.T) := by
    rw [Real.log_pow]
    push_cast
    ring
  have hNLeTheta : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left sc.seven_le_scale_y.2.1 (Nat.cast_nonneg sc.n)
    linarith [hS.hSymm]
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hOneLeCardSigma : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have hCardLeTheta : (Fintype.card σ : ℝ) ≤ Θ := hS.names
  have hNPrimeNonneg : (0 : ℝ) ≤ N' := by linarith
  have hmn : (m : ℝ) ≤ sc.n := hH.mLeN
  have hEqLogLe : (eq : ℝ) * Real.log 2 ≤ Θ := hH.qCondition
  have he0 := hH.eNonneg2
  have he1 := hH.power_bound
  have hHField := hH.oNonneg
  have hSqrtNonneg : 0 ≤ Real.sqrt (N' : ℝ) := Real.sqrt_nonneg _
  have hOneLeSqrt : 1 ≤ Real.sqrt (N' : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN1
  have hSqrtLe10 : Real.sqrt (N' : ℝ) ≤ N' := by
    have h1 := Real.sq_sqrt hNPrimeNonneg
    have h2 := mul_le_mul_of_nonneg_left hOneLeSqrt hSqrtNonneg
    linarith
  have hThetaLeSq : Θ ≤ Θ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hThetaNonneg hOneLeTheta
  have hSqrtTwoLe : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have hSqrtTwoNonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hInvTNonneg : 0 ≤ 1 / sc.T := by positivity
  have hInvPowLeOne2 : ((2 * Θ) ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hOLeSqrtMul : o ≤ Real.sqrt N' * o := le_mul_of_one_le_left hHField hOneLeSqrt
  have hOLeOne : o ≤ 1 := by linarith [hP.2.2.1]
  have hSqrtLeTwoTheta : Real.sqrt ((m + 1) * Fintype.card σ) ≤ 2 * Θ := by
    have h1 := mul_le_mul (by linarith : (m : ℝ) + 1 ≤ Θ + 1) hCardLeTheta hCardNonneg (by linarith)
    have h2 : ((m : ℝ) + 1) * Fintype.card σ ≤ (2 * Θ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
  have hOneLeSqrt2 : 1 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
    have := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : (1 : ℝ) ≤ m + 1) hOneLeCardSigma)
    rwa [Real.sqrt_one] at this
  have hMainBound : 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T ≤
      80 * Θ ^ 2 * Real.sqrt N' := by
    have hX : 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 ≤ 8 * Θ := by linarith
    calc 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N' * (8 * Θ) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) hLogTLeTheta hLogTNonneg
            (mul_nonneg (by positivity) (by linarith))
      _ = 80 * Θ ^ 2 * Real.sqrt N' := by ring
  have hThetaPowBound : (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      3072 * Θ ^ 13 * Real.sqrt N' := by
    have h1 := SqrtCardBounds.sqrt_card_sum_le_scale (σ := σ) (N := N') hCardLeTheta hOneLeTheta
    have h2 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) _
    calc (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T
        ≤ (2 * Θ) ^ 11 * (3 / 2 * (Θ * Real.sqrt N')) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) hLogTLeTheta hLogTNonneg
            (mul_nonneg h2 (mul_nonneg (by norm_num) (mul_nonneg hThetaNonneg hSqrtNonneg)))
      _ = 3072 * Θ ^ 13 * Real.sqrt N' := by ring
  have hThetaThirteenLe : Θ ^ 2 * Real.sqrt N' ≤ Θ ^ 13 * Real.sqrt N' :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hSqrtNonneg
  have hBigSum : 2 * (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T) +
      (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      5000 * Θ ^ 13 * Real.sqrt N' := by linarith [mul_nonneg (pow_nonneg hThetaNonneg 13) hSqrtNonneg]
  have hEqLogNonneg : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have hTenLeEq : (10 : ℝ) ≤ eq := by
    have h1 : sc.T ^ 10 ≤ (2 : ℝ) ^ eq₂ * sc.T ^ 10 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ eq :=
      ((pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ sc.T) 10).trans h1).trans hH.twoPowEqTwoMulLe
    have h3 : 10 ≤ eq := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    exact_mod_cast h3
  have hSixLeLog : (6 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul hTenLeEq (le_of_lt Real.log_two_gt_d9) (by norm_num) (Nat.cast_nonneg eq)
    linarith
  have hRatioLeTwo : 10 / ((eq : ℝ) * Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hNLogSqLe : (sc.n : ℝ) * (eq * Real.log 2) ^ 2 ≤ Θ * Θ ^ 2 :=
    mul_le_mul hNLeTheta (pow_le_pow_left₀ hEqLogNonneg hEqLogLe 2) (sq_nonneg _) hThetaNonneg
  have hTwoBound2 : 2 / sc.T * ((sc.n : ℝ) * (eq * Real.log 2) ^ 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hTPos]
    linarith
  have hA : 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) ≤ 6 * sc.n := by
    have h1 : (2 * (c₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hTwoCZero) hLogHTNonneg).trans hH.logScaleLeN
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) hNNonneg
    linarith
  have hLogSumNonneg : 0 ≤ 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    positivity
  have hEtaSmall : η ≤ 1 / 10 ^ 4 := by
    have := hS.scaleEta_pos_le_one
    norm_num at this ⊢
    exact this
  have hW : ∀ i, 0 ≤ WeightSystem.wt (cappedProfile (a i) (1 / 2)) η m 0 (topScaleIndex η) ∧
      WeightSystem.wt (cappedProfile (a i) (1 / 2)) η m 0 (topScaleIndex η) ≤ m := fun i =>
    ZetaTheory.SieveParams.Sieve.top_window_weight_bounds hS.hEtaPos7 hEtaSmall fun j k => (min_le_left _ _).trans ((hH.hAWithin i).2.1 j k)
  have hMLeN : m ≤ sc.n := by exact_mod_cast hmn
  have hWeightEq : ∀ i, totalProfileMass sc.n (pairStep3 h η a (Sum.inr i)) =
      h * WeightSystem.wt (cappedProfile (a i) (1 / 2)) η m 0 (topScaleIndex η) := fun i =>
    ZetaTheory.SieveParams.Sieve.decreasing_sum_eq_wt hhPos hS.hEtaPos7 hMLeN (HalfThresholdStage.FifthWeights.cap_withinBounds (hH.hAWithin i) (1 / 2))
  have hlq : ∀ i, Real.log (modulusPair σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) : ℝ) = eq * Real.log 2 := fun i => by
    show Real.log ((2 ^ eq : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hLogQEq : ∀ i, Real.log (q' i : ℝ) = 5 * sc.n * Real.log 2 := fun i => by
    rw [hq' i, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hper : ∀ i, h * WeightSystem.wt (cappedProfile (a i) (1 / 2)) η m 0 (topScaleIndex η) * (eq * Real.log 2) - h * (6 * sc.n ^ 2) ≤
      h * WeightSystem.wt (cappedProfile (a i) (1 / 2)) η m 0 (topScaleIndex η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := fun i => by
    have a2 := mul_le_mul ((hW i).2.trans hmn) hA hLogSumNonneg hNNonneg
    have a3 := mul_le_mul_of_nonneg_left a2 hhPos.le
    linarith
  have hDiffBound : h * (∑ α, WeightSystem.wt (cappedProfile (a α) (1 / 2)) η m 0 (topScaleIndex η)) * (eq * Real.log 2) -
      Fintype.card σ * (h * (6 * sc.n ^ 2)) ≤
      ∑ i, h * WeightSystem.wt (cappedProfile (a i) (1 / 2)) η m 0 (topScaleIndex η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    exact this
  have hScaled5 := mul_le_mul_of_nonneg_left hDiffBound hNPrimeNonneg
  have hProdNonneg : 0 ≤ N' * (h * (∑ α, WeightSystem.wt (cappedProfile (a α) (1 / 2)) η m 0 (topScaleIndex η)) * (eq * Real.log 2)) :=
    mul_nonneg hNPrimeNonneg (mul_nonneg (mul_nonneg hhPos.le (Finset.sum_nonneg fun i _ => (hW i).1)) hEqLogNonneg)
  obtain ⟨auxSet, hTLower5, hAuxSpec, hTFinal⟩ := SqrtCardBounds.scale_power_chain_bounds hHundredLeT hThetaLeT hTEightLeH
  have hTFiveLog : sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 5) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left hLogHTLe (pow_nonneg hTPos.le 5)
    linarith
  have hTSixLog : sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 6) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left hLogHTLe (pow_nonneg hTPos.le 6)
    linarith
  have hLogHTNonneg3 : 0 ≤ Real.log ((h * sc.T) ^ 2) := Real.log_nonneg (one_le_pow₀ hOneLeHT)
  have hHTLarge : (10 ^ 18 : ℝ) ≤ h * sc.T := by
    have := pow_le_pow_left₀ (by norm_num) hHundredLeT 9
    norm_num at this
    linarith
  have hHTSq : 10 ^ 18 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
    mul_le_mul_of_nonneg_right hHTLarge (by positivity)
  have hHAux := hH.hNDLe3
  have hD0 := hH.D_nonneg
  have hCardMulLe : (Fintype.card σ : ℝ) * N' ≤ Θ * N' := mul_le_mul_of_nonneg_right hCardLeTheta hNPrimeNonneg
  have hOneLeCardN : (1 : ℝ) ≤ Fintype.card σ * N' := one_le_mul_of_one_le_of_one_le hOneLeCardSigma hN1
  have hPMul := mul_le_mul_of_nonneg_right hP.2.1 hhPos.le
  have hCardNSq : (Fintype.card σ : ℝ) * sc.n ^ 2 ≤ Θ ^ 4 := by
    have h1 := mul_le_mul hCardLeTheta (pow_le_pow_left₀ hNNonneg hNLeTheta 2) (sq_nonneg _) hThetaNonneg
    have h2 : Θ * Θ ^ 2 ≤ Θ ^ 4 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hOneLeTheta (by norm_num)
    linarith
  have hSixThetaFour : (N' : ℝ) * (Fintype.card σ * (h * (6 * sc.n ^ 2))) ≤ 6 * (Θ ^ 4 * N' * h) := by
    have := mul_le_mul_of_nonneg_left hCardNSq (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hNPrimeNonneg) hhPos.le)
    linarith
  have hCardNHNonneg : 0 ≤ 2 * ((Fintype.card σ : ℝ) * N') * h := mul_nonneg (by positivity) hhPos.le
  have hErrThetaCube : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤ 21 * (Θ * Θ ^ 2) := by
    have h1 := mul_le_mul he1 hNLogSqLe (mul_nonneg hNNonneg (sq_nonneg _)) (by norm_num)
    have h6 : (10 ^ 6 : ℝ) ≤ Θ * Θ ^ 2 := by
      have := mul_le_mul hHundredLeTheta (pow_le_pow_left₀ (by norm_num) hHundredLeTheta 2) (by norm_num) hThetaNonneg
      norm_num at this
      linarith
    linarith
  have hProdBound4 : 2 * ((Fintype.card σ : ℝ) * N') * h *
      (20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ 42 * (Θ ^ 4 * N' * h) := by
    have a1 := mul_le_mul_of_nonneg_left hErrThetaCube hCardNHNonneg
    have a2 : 2 * ((Fintype.card σ : ℝ) * N') * h * (21 * (Θ * Θ ^ 2)) ≤ 2 * (Θ * N') * h * (21 * (Θ * Θ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCardMulLe (by norm_num)) hhPos.le)
        (by positivity)
    linarith
  have hErrLe4 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤
      20 * e * (sc.n * (eq * Real.log 2) ^ 2) + 42 := by linarith
  have hErrMul := mul_le_mul_of_nonneg_left hErrLe4 hCardNHNonneg
  have hTSevenLeH : sc.T ^ 7 ≤ h := (pow_le_pow_right₀ hOneLeT (by norm_num)).trans hTEightLeH
  have hTSixLeTSeven : sc.T ^ 6 ≤ sc.T ^ 7 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hTermNonneg : 0 ≤ h * Fintype.card σ * N' * sc.n ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hhPos.le hCardNonneg) hNPrimeNonneg) (sq_nonneg _)
  have hETermNonneg : 0 ≤ h * Fintype.card σ * N' * (e * sc.n * (eq * Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hhPos.le hCardNonneg) hNPrimeNonneg) (mul_nonneg (mul_nonneg he0 hNNonneg) (sq_nonneg _))
  have hHLeMul : h ≤ h * (Fintype.card σ * N') := le_mul_of_one_le_right hhPos.le hOneLeCardN
  have hFinalBound : 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) ≤
      max CA 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right hThousandLe (mul_nonneg (mul_nonneg (mul_nonneg hhPos.le hCardNonneg) hNPrimeNonneg)
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg he0 hNNonneg) (sq_nonneg _))) zero_le_one))
  have hThetaSixteenLe : Θ ^ 16 ≤ Θ ^ (max CA 1000) := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeTheta (le_trans (by norm_num) hThousandLe : ((16 : ℕ) : ℝ) ≤ max CA 1000)
    rwa [Real.rpow_natCast] at this
  have hThetaMaxNonneg : 0 ≤ Θ ^ (max CA 1000) := Real.rpow_nonneg hThetaNonneg _
  have hTenFourLe : (10 ^ 4 : ℝ) ≤ Θ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hHundredLeTheta 2
    norm_num at this
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [hH.rLeTheta]
  · have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ hOneLeTheta
    have : (N' : ℝ) ≤ 50 * Θ ^ 4 * N' := le_mul_of_one_le_left hNPrimeNonneg (by linarith)
    linarith
  · linarith
  · have h1 := pow_le_pow_left₀ (by linarith [hH.hOneLeR]) hH.rLeTheta 2
    have h2 : Θ ^ 2 ≤ Θ ^ 25 := pow_le_pow_right₀ hOneLeTheta (by norm_num)
    linarith [hH.alphaSizeBound]
  · have h1 : 1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 := by linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hOneLeSqrt (by norm_num : (0 : ℝ) ≤ 10)) h1 zero_le_one
      (by positivity)
    have h3 := mul_le_mul h2 hOneLeLogT zero_le_one (mul_nonneg (by positivity) (by linarith))
    linarith
  · linarith [hP.1, hMainBound, hThetaThirteenLe, mul_nonneg (pow_nonneg hThetaNonneg 13) hSqrtNonneg]
  · have := mul_nonneg hNPrimeNonneg hD0
    have := mul_nonneg (pow_nonneg hTPos.le 5) hLogHTNonneg3
    linarith
  · linarith
  · exact add_nonneg (mul_nonneg hSqrtNonneg hHField) hInvTNonneg
  · exact hP.2.2.1
  · have : 0 ≤ 2 / sc.T := by positivity
    linarith
  · have : 2 / sc.T ≤ 1 / 50 := by
      rw [div_le_iff₀ hTPos]
      linarith
    linarith
  · linarith [hP.1, hBigSum]
  · exact hOneLeHT
  · simp only [hWeightEq, hlq, hLogQEq]
    rw [SqrtCardBounds.cast_card_sum_mul_eq]
    linarith
  · simp only [hlq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hH.hBlockEq5]
    have h1 := mul_le_mul hCardLeTheta hEqLogLe hEqLogNonneg hThetaNonneg
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * N')
    linarith [hP.2.2.2.2.2.2]
  · exact SqrtCardBounds.stack_error_le_doubled_error hTPos he0
  · simp only [hWeightEq, hlq, hLogQEq]
    rw [SqrtCardBounds.cast_card_sum_mul_eq]
    linarith
  · have hSqrtLe : Θ ^ 13 * Real.sqrt N' ≤ Θ ^ 13 * N' := mul_le_mul_of_nonneg_left hSqrtLe10 (pow_nonneg hThetaNonneg 13)
    have hScaleLe : 10 ^ 4 * (Θ ^ 13 * N') ≤ Θ ^ 2 * (Θ ^ 13 * N') :=
      mul_le_mul_of_nonneg_right hTenFourLe (mul_nonneg (pow_nonneg hThetaNonneg 13) hNPrimeNonneg)
    have hPowMono : Θ ^ 15 * N' ≤ Θ ^ 16 * N' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hNPrimeNonneg
    have hPowMaxLe : Θ ^ 16 * N' ≤ Θ ^ (max CA 1000) * N' := mul_le_mul_of_nonneg_right hThetaSixteenLe hNPrimeNonneg
    have hHundredLe : 100 ≤ Θ ^ 15 * N' :=
      le_trans (le_trans hHundredLeTheta (le_self_pow₀ hOneLeTheta (by norm_num))) (le_mul_of_one_le_right (pow_nonneg hThetaNonneg _) hN1)
    have hInvTLeOne : 1 / sc.T ≤ 1 := by
      rw [div_le_one hTPos]
      exact hOneLeT
    linarith
  · have : 1 / sc.T + 2 / sc.T + 2 * (1 / sc.T) = 5 / sc.T := by ring
    linarith [hP.2.2.2.1]
  · have hDigitSumEq : PrimePowerApproximation.lowDigitSum sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
    rw [hDigitSumEq]
    have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤
        max CA 1000 * e + sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h1 := mul_le_mul_of_nonneg_left (hSqrtTwoLe.trans (by linarith : (3 / 2 : ℝ) ≤ max CA 1000)) he0
      have h2 := mul_le_mul_of_nonneg_left hSqrtTwoLe (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.1]
    exact SqrtCardBounds.error_sum_le_sqrt_card hTPos key
  · have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤ 1 := by
      have h1 := mul_le_mul he1 hSqrtTwoLe hSqrtTwoNonneg (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hSqrtTwoLe (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.2.1]
    have := SqrtCardBounds.error_sum_le_sqrt_card (σ := σ) (N := N') hTPos key
    rwa [one_mul] at this
  · have h1 : 2048 * Θ ^ 10 ≤ Θ ^ 16 := by
      have h6 : (2048 : ℝ) ≤ Θ ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) hHundredLeTheta 6
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_right h6 (pow_nonneg hThetaNonneg 10)
      linarith [show Θ ^ 16 = Θ ^ 6 * Θ ^ 10 by ring]
    have h2 : (1 : ℝ) ≤ max CA 1000 * N' := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    have h3 := le_mul_of_one_le_left hThetaMaxNonneg h2
    have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg hNPrimeNonneg hH.hConstNonneg7)
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg hNPrimeNonneg hH.hEmNonneg)
    linarith

end ZetaTheory.DefectVanishesOn.StageAssembly
