/- Reading edition
Shows that a uniform dyadic range bound for a prime weighting persists when the
threshold ζ increases, and that a scale environment at exponent c yields one at any
smaller exponent c' with 2c' + 10 ≤ c, together with the matching size bounds.
-/

module

public import P.Zeta.S.SharedIntervalScaleEnvironment

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.EnvironmentLowering

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

theorem uniform_box_bound_mono {ω : PrimeWeights2} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.InDyadicRange Y ζ) (hζ : ζ ≤ ζ') : ω.InDyadicRange Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Y)

theorem environment_downgrade_bounds {c c' : ℕ} (hc : 2 * c' + 10 ≤ c) {Θ : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {M : ℕ}
    (hE : ScaleBounds7 c Θ sc h η M) {t : ℝ≥0} (ht : sc.T ^ c ≤ (t : ℝ)) (htLeH : (t : ℝ) ≤ h) :
    ScaleBounds7 c' Θ sc h η M ∧ sc.T ^ c' ≤ (t : ℝ) ∧ ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ ∧
      sc.e ≤ (sc.T ^ c')⁻¹ ∧ sc.T ^ 10 ≤ (t : ℝ) ∧ 1 ≤ t := by
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hE.prime_power_scale_of_bounds.1
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hcc : c' ≤ c := by omega
  have hTenLeC : 10 ≤ c := by omega
  have hTPowLePowC : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hcc
  have hOneLeTPow : 1 ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hOneLeH : 1 ≤ h := hOneLeTPow.trans hE.threshold_le_half
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hOneLeG : 1 ≤ sc.G := hOneLeT.trans sc.threshold_le_half
  have hΘ : 1 ≤ Θ := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have he := Real.exp_one_lt_d9
      norm_num at he
      have hThreeLeT : (3 : ℝ) ≤ sc.T :=
        le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT
      exact le_of_lt (lt_of_lt_of_le (he.trans (by norm_num)) hThreeLeT)
    have hOneLeLogT : (1 : ℝ) ≤ Real.log sc.T :=
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos 1) h3
    exact hOneLeLogT.trans hE.log_square_le_of_size
  have hInvPowLe : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) hTPowLePowC
  have hcR : -(c : ℝ) ≤ -(c' : ℝ) := by
    have : (c' : ℝ) ≤ c := by exact_mod_cast hcc
    linarith
  have hReducedParams : ScaleBounds7 c' Θ sc h η M :=
    { prime_power_scale_of_bounds := hE.prime_power_scale_of_bounds
      power_bound := hE.power_bound.trans hInvPowLe
      hLowScale := hE.hLowScale
      lamLower := (pow_le_pow_right₀ hOneLeHT hcc).trans hE.lamLower
      lambdaLe := (pow_le_pow_right₀ hOneLeHT hcc).trans hE.lambdaLe
      lowerBound4 := hE.lowerBound4
      thin := uniform_box_bound_mono hE.thin hInvPowLe
      tauLe := hE.tauLe
      scaleCondition := (pow_le_pow_right₀ hOneLeHT hcc).trans hE.scaleCondition
      powerBound2 := (pow_le_pow_right₀ hΘ hcc).trans hE.powerBound2
      threshold_le_half := hTPowLePowC.trans hE.threshold_le_half
      hMLePow := hE.hMLePow
      etaPos := hE.etaPos
      etaLe := hE.etaLe.trans (Real.rpow_le_rpow_of_exponent_le hΘ hcR)
      log_square_le_of_size := hE.log_square_le_of_size
      nLe := hE.nLe
      secondUpperBound := hE.secondUpperBound
      rpowEq := hE.rpowEq
      lambdaLower2 := (pow_le_pow_right₀ hOneLeG hcc).trans hE.lambdaLower2 }
  refine ⟨hReducedParams, hTPowLePowC.trans ht, ?_, hE.power_bound.trans hInvPowLe, (pow_le_pow_right₀ hOneLeT hTenLeC).trans ht, ?_⟩
  · have htNonneg : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have hTNonneg : (0 : ℝ) ≤ sc.T := zero_le_one.trans hOneLeT
    have hGNonneg : (0 : ℝ) ≤ sc.G := zero_le_one.trans hOneLeG
    have hm1 : 1 ≤ max (h * sc.T) sc.G := hOneLeHT.trans (le_max_left _ _)
    have hProductLeMaxSq : (t : ℝ) * sc.G * sc.T ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
      calc (t : ℝ) * sc.G * sc.T = ((t : ℝ) * sc.T) * sc.G := by ring
        _ ≤ (h * sc.T) * sc.G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htLeH hTNonneg) hGNonneg
        _ ≤ max (h * sc.T) sc.G * max (h * sc.T) sc.G :=
          mul_le_mul (le_max_left _ _) (le_max_right _ _) hGNonneg (zero_le_one.trans hm1)
    have hProductPowLeMaxPow : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ max (h * sc.T) sc.G ^ c :=
      calc ((t : ℝ) * sc.G * sc.T) ^ c'
          ≤ (max (h * sc.T) sc.G * max (h * sc.T) sc.G) ^ c' :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg htNonneg hGNonneg) hTNonneg) hProductLeMaxSq c'
        _ = max (h * sc.T) sc.G ^ (2 * c') := by rw [← sq, ← pow_mul]
        _ ≤ max (h * sc.T) sc.G ^ c := pow_le_pow_right₀ hm1 (by omega)
    refine hProductPowLeMaxPow.trans ?_
    rcases max_cases (h * sc.T) sc.G with ⟨hMaxEq4, _⟩ | ⟨hMaxEq4, _⟩
    · rw [hMaxEq4]; exact hE.lambdaLe
    · rw [hMaxEq4]; exact hE.lambdaLower2
  · have h1t : (1 : ℝ) ≤ t := hOneLeTPow.trans ht
    exact_mod_cast h1t

end ZetaTheory.WeightedStepFiberCompatibility.EnvironmentLowering
