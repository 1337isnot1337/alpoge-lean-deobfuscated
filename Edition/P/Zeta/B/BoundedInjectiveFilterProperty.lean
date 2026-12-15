/- Reading edition
For a bounded injective set of integer vectors, shows that the scaled filter family
attached to each allowed node satisfies the shifted filtration property, given explicit
logarithmic size constraints on the moduli.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.A.ActiveBandIndicesAndStepIdentity
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.T.TruncatedTableComparison
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.D.DigitTruncationEntropyAndShift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.LiftedBox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3 ZetaTheory.DefectVanishesOn ZetaTheory.ProjectiveLineShells

theorem filtered_of_bounded_injective (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ degree11 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, ZeroEstimates.crossEnergy sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.VanishingWeights sc q (a φ),
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet degree11 𝓔 N →
      (N : ℝ) * (degree11 : ℝ) ^ m * ((κ : ℝ) * m) ^ degree11 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : IntegralProjectivePoint, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) ((R : ℝ) / (twoFifths h : ℝ)) (PrimePowerApproximation.lowDigitSum sc 5) := by
  obtain ⟨baseBound, hCf⟩ := ZetaTheory.Filter.SquareGrid.exists_const_filtered_shift
  refine ⟨0, fun ce _ degree11 => ⟨baseBound + degree11 + 3, fun C hC => ⟨0, fun c _ => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS e q _ _ _ _ _ a _ _ 𝓔 hFormula _ v hv
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeH : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT) hS.scale9.hPowLeH
  have hThetaPos : (0 : ℝ) < Θ := by linarith [hS.theta_ge_hundred]
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith [hS.theta_ge_hundred])
  have hLogTLeTheta2 : Real.log sc.T ≤ Θ := by
    have := hS.hLogHTLeTheta
    rw [Real.log_mul (by linarith) (by linarith)] at this
    linarith [Real.log_nonneg hOneLeH]
  have hColsLeTheta : (degree11 : ℝ) ≤ Θ := le_trans (by exact_mod_cast (show degree11 ≤ C by omega)) hS.hThetaLower3
  have hThetaSqBound : Θ + 3 * (Θ * Real.log Θ) ≤ Θ ^ 2 := by
    have hs : Real.sqrt Θ ^ 2 = Θ := Real.sq_sqrt hThetaPos.le
    have hTenLeSqrt : 10 ≤ Real.sqrt Θ := by
      have := Real.sqrt_le_sqrt (show (10 : ℝ) ^ 2 ≤ Θ by linarith [hS.theta_ge_hundred])
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hLogLeSqrt : Real.log Θ ≤ 2 * Real.sqrt Θ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hThetaPos)
      rw [Real.log_sqrt hThetaPos.le] at h1
      linarith
    have a1 := mul_le_mul_of_nonneg_left hLogLeSqrt hThetaPos.le
    have a2 := mul_le_mul_of_nonneg_left hTenLeSqrt (mul_nonneg hThetaPos.le (Real.sqrt_nonneg Θ))
    have a3 : Θ * Real.sqrt Θ * Real.sqrt Θ = Θ ^ 2 := by rw [mul_assoc, ← sq, hs]; ring
    have hThetaLeMulSqrt : Θ ≤ Θ * Real.sqrt Θ := le_mul_of_one_le_right hThetaPos.le (by linarith)
    linarith
  have hLogProdBound : Real.log ((N : ℝ) * (degree11 : ℝ) ^ m * ((κ : ℝ) * m) ^ degree11) ≤ Θ ^ 2 := by
    rcases eq_or_ne ((N : ℝ) * (degree11 : ℝ) ^ m * ((κ : ℝ) * m) ^ degree11) 0 with h0 | h0
    · rw [h0, Real.log_zero]
      positivity
    · obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
      rw [Real.log_mul h12 h3, Real.log_mul h1 h2, Real.log_pow, Real.log_pow]
      have hCs : (degree11 : ℝ) ≠ 0 := fun hc => h2 (by rw [hc]; exact zero_pow (by have := hS.m_pos; omega))
      have hColsPos : (0 : ℝ) < degree11 := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hCs)
      have hLogLeLogTheta : Real.log degree11 ≤ Real.log Θ := Real.log_le_log hColsPos hColsLeTheta
      have hLogKappaM : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg κ) (Nat.cast_nonneg m) : (0 : ℝ) ≤ κ * m) with hz | hz
        · rw [← hz, Real.log_zero]
          linarith
        · calc Real.log ((κ : ℝ) * m) ≤ Real.log (Θ * Θ) :=
                Real.log_le_log hz (mul_le_mul hS.hKappaLeTheta hS.hmLeTheta2 (Nat.cast_nonneg _) hThetaPos.le)
            _ = 2 * Real.log Θ := by rw [Real.log_mul hThetaPos.ne' hThetaPos.ne']; ring
      have t1 := mul_le_mul_of_nonneg_left hLogLeLogTheta (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
      have t2 := mul_le_mul_of_nonneg_right hS.hmLeTheta2 hLogThetaNonneg
      have hColsMul := mul_le_mul_of_nonneg_left hLogKappaM (Nat.cast_nonneg degree11 : (0 : ℝ) ≤ degree11)
      have hMulLog := mul_le_mul_of_nonneg_right hColsLeTheta (show 0 ≤ 2 * Real.log Θ by linarith)
      linarith [hS.hNLeTwoTheta]
  have hLowDigitPos : 0 < PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_pos_of_pos hTPos _
  have hLowDigitLeOne : PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hlo : Real.log (PrimePowerApproximation.lowDigitSum sc 5)⁻¹ ≤ Θ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [Real.log_inv, Real.log_rpow hTPos]
    linarith [Real.log_nonneg hOneLeT]
  have hϖ : (twoFifths h : ℝ) = 2 / 5 * h := by
    unfold twoFifths
    exact Real.coe_toNNReal _ (by linarith)
  have hWidthPos : (0 : ℝ) < twoFifths h := by rw [hϖ]; linarith
  have hR : Θ ^ baseBound * (1 + Real.log (PrimePowerApproximation.lowDigitSum sc 5)⁻¹) ≤ (R : ℝ) / (twoFifths h : ℝ) := by
    calc Θ ^ baseBound * (1 + Real.log (PrimePowerApproximation.lowDigitSum sc 5)⁻¹) ≤ Θ ^ baseBound * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hS.theta_ge_hundred]) (pow_nonneg hThetaPos.le _)
      _ = Θ ^ (baseBound + 2) := by ring
      _ ≤ Θ ^ C := pow_le_pow_right₀ (by linarith [hS.theta_ge_hundred]) (by omega)
      _ ≤ (R : ℝ) / (twoFifths h : ℝ) := by
          rw [le_div_iff₀ hWidthPos]
          linarith [hS.radiusLower]
  exact hCf w 𝓔 Θ _ hS.theta_ge_hundred hS.hKappaLeTheta hS.hmLeTheta2 hFormula.2.2 hLogProdBound (PrimePowerApproximation.lowDigitSum sc 5) hLowDigitPos hLowDigitLeOne _ hR v hv

end ZetaTheory.Base.LiftedBox
