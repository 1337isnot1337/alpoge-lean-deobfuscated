/- Reading edition
Derives prime power bounds for local cover scales, generation exponents, and error ratios
from the numerical hypotheses on the cover.
-/

module
public import P.Zeta.G.GluedChainSetupStructure
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.I.IndependentRecursiveModulusSetupExistence
public import P.ZeroEstimates.S.ScalingAndApproximationCongruence
public import P.ZeroEstimates.G.GaloisConjugateBasisBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.LocalStageChainConstruction.CoverPrimePowerBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_generated_comparable (E : ZeroDensityData2 L) :
    (100 : ℝ) ≤ E.Z ∧ (5 : ℝ) ≤ (E.P : ℝ) ∧ (E.P : ℝ) ≤ E.Z ∧ 1 ≤ Fintype.card E.w.D ∧
      (Fintype.card E.w.D : ℝ) ≤ E.Z ∧ E.w.supportedSet ^ 4 ≤ E.Z := by
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hFiveLeP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
  have hOneLeCardD : 1 ≤ Fintype.card E.w.D := ZeroEstimates.Field.Quantitative2.Setup2.one_le_card_index E.w
  have hCardDLeBound : (Fintype.card E.w.D : ℝ) ≤ E.w.supportedSet := ZeroEstimates.Field.Quantitative2.Setup2.card_index_le_scale E.w
  have hOneLeBound : (1 : ℝ) ≤ E.w.supportedSet := le_trans (by exact_mod_cast hOneLeCardD) hCardDLeBound
  have hEData := E.scale_le_S
  refine ⟨hDataZ, hFiveLeP, ?_, hOneLeCardD, ?_, ?_⟩
  · exact le_trans (le_self_pow₀ (by linarith) (by omega)) E.pow_le
  · exact hCardDLeBound.trans (le_trans (le_self_pow₀ hOneLeBound (by norm_num)) hEData)
  · exact le_trans (pow_le_pow_right₀ hOneLeBound (by norm_num)) hEData

theorem width_params_exist (E : ZeroDensityData2 L) (hcR : 1 ≤ E.depth6) :
    1 ≤ E.g.β ∧ E.sc.T ≤ E.g.β * E.sc.T ∧ E.g.β ≤ E.g.β * E.sc.T ∧ E.g.β * E.sc.T ≤ E.sc.lo ∧
      (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo ∧ E.g.β⁻¹ ≤ E.sc.τ ∧ E.sc.Y ≤ 2 * E.sc.lo := by
  obtain ⟨⟨⟨-, hInvBetaLe⟩, -, -, hScaleCondition, hBetaTLowerCutoff, -, -, -, hThresholdBound⟩, -⟩ := E.width_params_exist
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeBeta3 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hOneLeT5) hScaleCondition
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  refine ⟨hOneLeBeta3, le_mul_of_one_le_left (by linarith) hOneLeBeta3, le_mul_of_one_le_right (by linarith) hOneLeT5,
    le_trans (le_self_pow₀ hOneLeBetaT (by omega)) hBetaTLowerCutoff, hBetaTLowerCutoff, hInvBetaLe, hThresholdBound⟩

theorem exponent_and_lower_scale_bounds (E : ZeroDensityData2 L) (hcR : 1 ≤ E.depth6) :
    1 ≤ E.υ ∧ (E.υ : ℝ) ≤ E.Z / 5 + 1 ∧ E.sc.lo ≤ (E.P : ℝ) ^ E.υ ∧ 100 ≤ E.sc.lo := by
  obtain ⟨hDataZ, hFiveLeP, -, -, -, -⟩ := exists_generated_comparable E
  obtain ⟨-, hTLeBetaT, -, hWidthBound3, -, -, -⟩ := width_params_exist E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hHundredLeT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hHundredLeLo : 100 ≤ E.sc.lo := by linarith
  have hLoLeSq : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have hLoSqLePPow : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.hLoLower
  have hPPowUpsilonLePLoSq : ((E.P : ℕ) : ℝ) ^ E.υ ≤ (E.P : ℕ) * E.sc.lo ^ 2 := E.hLoUpper
  have hOneLeUpsilon : 1 ≤ E.υ := by
    rcases Nat.eq_zero_or_pos E.υ with h | h
    · exfalso
      rw [h, pow_zero] at hLoSqLePPow
      nlinarith
    · exact h
  have hOneLeLogP2 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have hUpsilonLogPLe : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.sqrt E.Z := by
    have h1 : Real.log ((E.P : ℝ) ^ E.υ) ≤ Real.log ((E.P : ℝ) * E.sc.lo ^ 2) :=
      Real.log_le_log (pow_pos hP0 _) hPPowUpsilonLePLoSq
    rw [Real.log_pow, Real.log_mul hP0.ne' (by positivity), Real.log_pow] at h1
    have := E.hLoPrimeBound
    push_cast at h1
    linarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ E.Z)
  have hTenLeSqrtZ : 10 ≤ Real.sqrt E.Z := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hDataZ
  refine ⟨hOneLeUpsilon, ?_, hLoLeSq.trans hLoSqLePPow, hHundredLeLo⟩
  have hUpsilonSubOneNonneg : (0 : ℝ) ≤ (E.υ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ E.υ := by exact_mod_cast hOneLeUpsilon
    linarith
  have h2 : ((E.υ : ℝ) - 1) * 1 ≤ ((E.υ : ℝ) - 1) * Real.log (E.P : ℝ) :=
    mul_le_mul_of_nonneg_left hOneLeLogP2 hUpsilonSubOneNonneg
  have h3 : 2 * Real.sqrt E.Z ≤ E.Z / 5 := by nlinarith
  nlinarith

theorem scaleY_between_lo_and_prime_pow (E : ZeroDensityData2 L) (hcR : 1 ≤ E.depth6) :
    E.sc.lo ≤ E.sc.Y ∧ E.sc.Y ≤ (E.P : ℝ) ^ (E.υ + 1) := by
  obtain ⟨-, hFiveLeP, -, -, -, -⟩ := exists_generated_comparable E
  obtain ⟨-, -, -, -, -, -, hThresholdBound⟩ := width_params_exist E hcR
  obtain ⟨-, -, hLoLeP2, -⟩ := exponent_and_lower_scale_bounds E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P', hP'⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.weightSum3
      rw [h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact (E.sc.bounded2 P' hP').1.trans (E.sc.bounded2 P' hP').2
  · rw [pow_succ]
    have h2 : ((E.P : ℝ)) ^ E.υ * 2 ≤ (E.P : ℝ) ^ E.υ * (E.P : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_pos hP0 _).le
    linarith

theorem scale_le_prime_pow_ceil (E : ZeroDensityData2 L) : E.Z ≤ (E.P : ℝ) ^ ⌈E.Z⌉₊ := by
  obtain ⟨-, hFiveLeP, -, -, -, -⟩ := exists_generated_comparable E
  have h1 : E.Z ≤ (⌈E.Z⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈E.Z⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈E.Z⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

theorem cover_exponents_le_ceil_powers (E : ZeroDensityData2 L) (hcR : 1 ≤ E.depth6) {m r : ℕ} (hMLeZ3 : (m : ℝ) ≤ E.Z) (hRLeZCube : (r : ℝ) ≤ E.Z ^ 3) :
    4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 ≤ ⌈E.Z ^ 5⌉₊ ∧
      3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ ≤ ⌈E.Z ^ 2⌉₊ := by
  obtain ⟨hDataZ, -, -, -, -, -⟩ := exists_generated_comparable E
  obtain ⟨-, hZBound, -, -⟩ := exponent_and_lower_scale_bounds E hcR
  have hZFifthLeCeil : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have hZAux7 : E.Z ^ 2 ≤ (⌈E.Z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilZSqLt : (⌈E.Z ^ 2⌉₊ : ℝ) < E.Z ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hCeilZLt : (⌈E.Z⌉₊ : ℝ) < E.Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have hUpsilonNonneg : (0 : ℝ) ≤ E.υ := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hUpsilonMulRLe : (E.υ : ℝ) * r ≤ (E.Z / 5 + 1) * E.Z ^ 3 := mul_le_mul hZBound hRLeZCube hr0 (by positivity)
  have hUpsilonSuccMulMLe : ((E.υ : ℝ) + 1) * m ≤ (E.Z / 5 + 2) * E.Z := mul_le_mul (by linarith) hMLeZ3 hm0 (by positivity)
  have hCubeBound : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
  have hZPowFiveEq : E.Z ^ 5 = E.Z ^ 3 * E.Z * E.Z := by ring
  have hZ2 : E.Z ^ 2 * 100 ≤ E.Z ^ 3 := by nlinarith
  have hZCubeMulHundredLe : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_left hDataZ hCubeBound
  have hZFourthMulHundredLe : E.Z ^ 3 * E.Z * 100 ≤ E.Z ^ 3 * E.Z * E.Z :=
    mul_le_mul_of_nonneg_left hDataZ (by positivity)
  refine ⟨?_, ?_⟩
  · have : (4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by
      nlinarith
    exact_mod_cast this
  · have : (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ : ℝ) ≤ ⌈E.Z ^ 2⌉₊ := by
      nlinarith
    exact_mod_cast this

theorem card_mul_log_bound (E : ZeroDensityData2 L) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ E.Z ^ 3 + 2) {k q : ℕ}
    (hk : (k : ℝ) ≤ 3 * E.Z ^ 5) (hQNonneg2 : 0 < q) (hq : (q : ℝ) ≤ (E.P : ℝ) ^ k) :
    a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 12 := by
  obtain ⟨hDataZ, hFiveLeP, hInterpBound, -, hInterpLower, -⟩ := exists_generated_comparable E
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast hQNonneg2
  have hLogQBound : Real.log q ≤ k * Real.log (E.P : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hq
  have hLogPLeZ : Real.log (E.P : ℝ) ≤ E.Z := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hk' : (k : ℝ) * Real.log (E.P : ℝ) ≤ 3 * E.Z ^ 5 * E.Z :=
    mul_le_mul hk hLogPLeZ hLogPNonneg (by positivity)
  have hCubeBound : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans hDataZ (le_self_pow₀ (by linarith) (by norm_num)))
  calc a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ (2 * E.Z ^ 3) * E.Z * (3 * E.Z ^ 5 * E.Z) := by
        gcongr
        · linarith
        · linarith
    _ = 6 * E.Z ^ 10 := by ring
    _ ≤ E.Z ^ 2 * E.Z ^ 10 := by gcongr; nlinarith
    _ = E.Z ^ 12 := by ring

theorem quartic_le_prime_pow (E : ZeroDensityData2 L) : 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by
  obtain ⟨hDataZ, hFiveLeP, -, -, -, -⟩ := exists_generated_comparable E
  have h1 := scale_le_prime_pow_ceil E
  calc 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ 3 * ((E.P : ℝ) ^ ⌈E.Z⌉₊) ^ 4 := by
        gcongr
        · calc (125 : ℝ) = 5 ^ 3 := by norm_num
            _ ≤ (E.P : ℝ) ^ 3 := by gcongr
    _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by ring

theorem scaled_power_ratio_le_tau_div_eight (E : ZeroDensityData2 L) (hcR : 1 ≤ E.depth6) {m r : ℕ} (hMLeZ3 : (m : ℝ) ≤ E.Z)
    (hRLeZCube : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ E.sc.Y) :
    4 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * x ^ m / Q ≤ E.sc.τ / 8 := by
  obtain ⟨hDataZ, hFiveLeP, -, -, hInterpLower, -⟩ := exists_generated_comparable E
  obtain ⟨hOneLeBeta3, hTLeBetaT, hBetaScale, hWidthBound3, -, hInvBetaLe, -⟩ := width_params_exist E hcR
  obtain ⟨-, -, hLoLeP2, -⟩ := exponent_and_lower_scale_bounds E hcR
  obtain ⟨-, hY⟩ := scaleY_between_lo_and_prime_pow E hcR
  obtain ⟨-, hN2⟩ := cover_exponents_le_ceil_powers E hcR hMLeZ3 hRLeZCube
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have hQPos : 0 < Q := lt_of_lt_of_le (pow_pos hP0 _) hQ
  have hBetaPos5 : 0 < E.g.β := by linarith
  have hA : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) ≤ 125 * E.Z ^ 4 := by
    have h1 : ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
      have hCubeBound : 1 ≤ E.Z ^ 3 := by nlinarith
      gcongr
      linarith
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
  have hxm : x ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hx0 (hx.trans hY) m
  have hBetaLePPowUpsilon : E.g.β ≤ (E.P : ℝ) ^ E.υ := hBetaScale.trans (hWidthBound3.trans hLoLeP2)
  have key : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β ≤ Q := by
    calc 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β
        ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) * (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
          gcongr
          exact hA.trans (quartic_le_prime_pow E)
      _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ) := by ring
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 hN2
      _ ≤ Q := hQ
  rw [div_le_iff₀ hQPos]
  have h2 : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m ≤ E.g.β⁻¹ * Q := by
    rw [le_inv_mul_iff₀ hBetaPos5]
    linarith
  have h3 : E.g.β⁻¹ * Q ≤ E.sc.τ * Q := mul_le_mul_of_nonneg_right hInvBetaLe hQPos.le
  nlinarith

theorem scale_power_mul_width_pow_le (E : ZeroDensityData2 L) (hcR : 1 ≤ E.depth6) {c m r : ℕ} (hc : c ≤ E.depth6) (hMLeZ3 : (m : ℝ) ≤ E.Z)
    (hRLeZCube : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) :
    E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ Q := by
  obtain ⟨hDataZ, hFiveLeP, -, -, -, -⟩ := exists_generated_comparable E
  obtain ⟨hOneLeBeta3, -, -, -, hBetaTLowerCutoff, -, -⟩ := width_params_exist E hcR
  obtain ⟨-, -, hLoLeP2, hHundredLeLo⟩ := exponent_and_lower_scale_bounds E hcR
  obtain ⟨hX, hY⟩ := scaleY_between_lo_and_prime_pow E hcR
  obtain ⟨-, hN2⟩ := cover_exponents_le_ceil_powers E hcR hMLeZ3 hRLeZCube
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  calc E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
        gcongr
        · rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
        · exact (pow_le_pow_right₀ hOneLeBetaT hc).trans (hBetaTLowerCutoff.trans hLoLeP2)
    _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
    _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ Q := hQ

theorem prime_power_scale_and_error_bounds (E : ZeroDensityData2 L) (hcR : 1 ≤ E.depth6) {c r : ℕ} (hc : c ≤ E.depth6) (hRLeZCube : (r : ℝ) ≤ E.Z ^ 3)
    (hT : E.Z ^ 12 ≤ E.sc.T) :
    E.sc.T ^ c ≤ (E.P : ℝ) ^ E.υ ∧
      8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) / (E.P : ℝ) ^ E.υ ≤ E.sc.τ ∧
      E.w.supportedSet ^ 4 * (E.P : ℝ) ≤ (E.P : ℝ) ^ E.υ := by
  obtain ⟨hDataZ, hFiveLeP, hInterpBound, -, hInterpLower, hLastBound⟩ := exists_generated_comparable E
  obtain ⟨hOneLeBeta3, hTLeBetaT, hBetaScale, hWidthBound3, hBetaTLowerCutoff, hInvBetaLe, -⟩ := width_params_exist E hcR
  obtain ⟨-, -, hLoLeP2, hHundredLeLo⟩ := exponent_and_lower_scale_bounds E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  have hLoSqLePPow : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.hLoLower
  have hZ2 : E.Z * E.Z ≤ E.Z ^ 12 := by
    rw [← pow_two]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc E.sc.T ^ c ≤ (E.g.β * E.sc.T) ^ c := by gcongr
      _ ≤ (E.g.β * E.sc.T) ^ E.depth6 := pow_le_pow_right₀ hOneLeBetaT hc
      _ ≤ (E.P : ℝ) ^ E.υ := hBetaTLowerCutoff.trans hLoLeP2
  · have hu0 : 0 < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
    have hBetaPos5 : 0 < E.g.β := by linarith
    have hA : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
      have hCubeBound : 1 ≤ E.Z ^ 3 := by nlinarith
      have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ 8 * (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : 8 * (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have : E.Z ^ 12 = E.Z ^ 4 * E.Z ^ 8 := by ring
        have hSixteenLeZPowEight : 16 ≤ E.Z ^ 8 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ E.Z) (by norm_num : 1 ≤ 8)]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
      linarith
    rw [div_le_iff₀ hu0]
    have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.P : ℝ) ^ E.υ := by
      calc 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.g.β * E.sc.T) * (E.g.β * E.sc.T) := by
            nlinarith
        _ = (E.g.β * E.sc.T) ^ 2 := by ring
        _ ≤ E.sc.lo ^ 2 := by gcongr
        _ ≤ _ := hLoSqLePPow
    have h2 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.g.β⁻¹ * (E.P : ℝ) ^ E.υ := by
      rw [le_inv_mul_iff₀ hBetaPos5]; linarith
    have h3 : E.g.β⁻¹ * (E.P : ℝ) ^ E.υ ≤ E.sc.τ * (E.P : ℝ) ^ E.υ := mul_le_mul_of_nonneg_right hInvBetaLe hu0.le
    linarith
  · have h1 : E.w.supportedSet ^ 4 * (E.P : ℝ) ≤ E.Z * E.Z := mul_le_mul hLastBound hInterpBound hP0.le (by linarith)
    linarith

end ZetaTheory.LocalStageChainConstruction.CoverPrimePowerBounds

end
