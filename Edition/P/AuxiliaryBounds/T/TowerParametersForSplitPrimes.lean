/- Reading edition
Packages the scale parameters, prime products and moduli used in the tower assembly, and
shows such packages exist for split primes in a polynomial range with ℓ ≤ D·log m.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.U.UnboundedGaloisLimitData
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.E.ExponentialGridParameterSelection
public import P.ZeroEstimates.P.PrimeSubproductsNearTarget
public import P.ZeroEstimates.P.ParameterScalingInequalities
public import P.AuxiliaryBounds.W.WitnessConstantSelection
public import P.AuxiliaryBounds.P.PrimeWeightingVanishingLifts
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.ZeroEstimates.L.LogPowerEventualLinearBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure TowerAssemblyParams (w : Setup2 L) (c c' growthExponent3 cH m : ℕ) (q₀ : Nat.Primes) where
  sc : InfiniteDepthScaling
  sc₁ : InfiniteDepthScaling
  g : ExtendedGridPoint
  Lp : ℕ
  ℓ : ℝ
  T' : ℝ
  Qs : Finset Nat.Primes
  N₀ : ℕ
  e : ℕ → ℕ
  v₁ : ℕ
  targetModulus : ℕ → ℕ
  commonModulus : ℕ
  n_eq : sc.n = 2 * m
  n₁ : sc₁.n = 1
  ω₁ : sc₁.ω = sc.ω
  T₁ : sc₁.T = sc.T
  e₁ : sc₁.e = sc.e
  τ₁ : sc₁.τ = sc.τ
  G₁ : sc₁.G = sc.G
  lo₁ : sc₁.lo = sc.lo
  Y₁ : sc₁.Y = sc.Y
  hNZeroEq : N₀ = ∏ Q ∈ Qs, (Q : ℕ)
  hModulusProduct : ∀ n, targetModulus n = w.m0 * N₀ * 2 ^ e n * v₁
  hLastEq3 : commonModulus = targetModulus (2 * m)
  hPos28 : ∀ n, 0 < targetModulus n
  hVOneEq : v₁ = ⌈sc.T ^ growthExponent3⌉₊
  hPowerLower5 : ∀ n ≤ 2 * m, sc.T ^ growthExponent3 * (q₀ : ℝ) ^ (((n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤ 2 ^ e n
  hEMono2 : ∀ n ≤ 2 * m, e n ≤ e (2 * m)
  hLogLe26 : ∀ n ≤ 2 * m,
    Real.log (w.m0 * 2 ^ e n * v₁) ≤ ((n : ℝ) + 1) * Real.log q₀ / (Fintype.card w.D : ℝ) + (2 * growthExponent3 + 3) * ℓ
  hCPrimeLeM : c' ≤ m
  hTwoLeEll : 2 ≤ ℓ
  bound_spec : sc.Y ≤ 4 * sc.lo
  hScaleValid : w.HasBalancedWitness c' sc g
  scale_le_S : w.supportedSet ≤ ℓ
  hLogYLeEll : Real.log sc.Y ≤ ℓ
  hEllLeM3 : ℓ ≤ m
  hEllPowLeM2 : ℓ ^ c ≤ m
  etaLe2 : g.η ≤ ((m : ℝ) ^ c')⁻¹
  hParameterBound7 : (m : ℝ) ^ c' ≤ Real.exp (Lp * g.η)
  hBetaEtaBound : 4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η)
  hTPowBound5 : (m : ℝ) ^ c' ≤ sc.T
  hProductLeModulus : sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ commonModulus
  hLogModulusLeMEllSq : Real.log commonModulus ≤ m * ℓ ^ 2
  hFamilyLowerBounds : ∀ n ≤ 2 * m, sc.Y * (g.β * sc.T) ^ c' ≤ targetModulus n ∧ Real.exp (ℓ ^ c) ≤ targetModulus n
  hGrowthScaleValid : w.HasBalancedWitness growthExponent3 sc g
  inv_T_le_eta : sc.T⁻¹ ≤ g.η
  hqZeroSplit : (q₀ : ℕ) ∈ splitPrimes L
  hLogQBound5 : (q₀ : ℝ) ≤ sc.T
  K_le_two_L : g.K ≤ 2 * Lp
  hExpLEtaBound : Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T)
  hExpRange : q₀ * (1 - 6 / (m : ℝ)) ≤ Real.exp (Lp * g.η) ∧ Real.exp (Lp * g.η) ≤ q₀ * (1 - 4 / (m : ℝ))
  hQGood : ∀ Q ∈ Qs, Good L Q
  hQRange5 : ∀ Q ∈ Qs, ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 < Q ∧ (Q : ℝ) ≤ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2
  hPowCardLe : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w.D ≤ sc.T
  hNZeroLower : sc.Y ^ (2 * m) * (g.β * sc.T) ^ (growthExponent3 * (2 * m + 2)) ≤ N₀
  hCardMLe : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ sc.T
  hMPowLeBeta : (m : ℝ) ^ (c' * growthExponent3) ≤ g.β
  hDepthExpressionBound : 2 * (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * Real.log commonModulus +
      (m : ℝ) ^ c' * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c +
      (m : ℝ) ^ c' * m * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) * ℓ ^ c ≤ sc.G
  depth_le : c * (m * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  hProdLe10 : 2 * ((m : ℝ) ^ 2 * (g.β * Real.exp (Lp * g.η) * (m : ℝ) ^ c)) ≤ g.β * sc.T
  hTBound6 : sc.T ≤ T'
  hInvTPrimeLeE : T'⁻¹ ≤ sc.e
  hValidScale7 : w.HasWitnessAtScale cH sc g T'
  hBetaTPrimePowLeG : (g.β * T') ^ cH ≤ sc.G
  hTauUpper3 : sc.τ ≤ (T' ^ cH)⁻¹
  hInvBetaLeTau2 : g.β⁻¹ ≤ sc.τ
  hProductLeModulus2 : sc.Y ^ (2 * m) * (g.β * T') ^ cH ≤ commonModulus
  hModulusLower : ∀ n ≤ 2 * m, sc.Y * (g.β * T') ^ cH ≤ targetModulus n
  hLogQLe13 : Real.log q₀ ≤ Lp * g.η + 7 / m
  hEtaLeInv : g.η ≤ (m : ℝ)⁻¹
  hLogTLeL : Real.log sc.T ≤ ℓ
  hLogBetaLe2 : Real.log (g.β * sc.T) ≤ ℓ
  hTwoLeExpLEta : 2 ≤ Real.exp (Lp * g.η)
  hCLarge3 : 32 * c * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2

set_option maxHeartbeats 800000 in
theorem exists_towerParams_log_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : HasUnboundedLimitData L)
    (c c' growthExponent3 cH : ℕ) (hc : 1 ≤ c) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ B : ℕ, ∃ D : ℝ, ∀ᶠ m : ℕ in Filter.atTop, ∀ q₀ : Nat.Primes,
      (q₀ : ℕ) ∈ splitPrimes L → (m : ℝ) ^ (2 * A - 1) ≤ q₀ → (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * B) →
      ∃ (w : Setup2 L) (P : TowerAssemblyParams w c c' growthExponent3 cH m q₀), P.ℓ ≤ D * Real.log m := by
  obtain ⟨fieldDegree, hFieldDegreeEq⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have hOneLeFieldDegree : 1 ≤ fieldDegree := hFieldDegreeEq ▸ Module.finrank_pos; obtain ⟨sumExponent, hSumExponentEq⟩ : ∃ n : ℕ, n = c' + growthExponent3 + 1 := ⟨_, rfl⟩
  obtain ⟨powerBound, hPowerBoundEq⟩ : ∃ n : ℕ, n = 4 * (sumExponent + 1) + sumExponent * cH + c' * growthExponent3 + c' + growthExponent3 := ⟨_, rfl⟩
  obtain ⟨W, hWEq⟩ : ∃ n : ℕ, n = (powerBound + sumExponent) * (c' + growthExponent3 + cH) := ⟨_, rfl⟩
  obtain ⟨globalExponent, hBg⟩ : ∃ n : ℕ, n = W + powerBound + c + c' + 5 := ⟨_, rfl⟩
  obtain ⟨zetaExponent, hZetaExponentEq⟩ : ∃ n : ℕ, n = sumExponent * cH + sumExponent := ⟨_, rfl⟩
  obtain ⟨degreeSuccExponent, hDegreeSuccExponentEq⟩ : ∃ n : ℕ, n = zetaExponent * (fieldDegree + 1) := ⟨_, rfl⟩
  obtain ⟨tripleDegreeExponent, hz3⟩ : ∃ n : ℕ, n = zetaExponent * (3 * fieldDegree) := ⟨_, rfl⟩
  obtain ⟨fourDegreeSuccExponent, hFourDegreeSuccExponentEq⟩ : ∃ n : ℕ, n = zetaExponent * (4 * fieldDegree + 1) := ⟨_, rfl⟩
  have hDegreeSuccLeFourDegreeSucc : degreeSuccExponent ≤ fourDegreeSuccExponent := by rw [hDegreeSuccExponentEq, hFourDegreeSuccExponentEq]; exact Nat.mul_le_mul_left _ (by omega)
  have hTripleDegreeLeFourDegreeSucc : tripleDegreeExponent ≤ fourDegreeSuccExponent := by rw [hz3, hFourDegreeSuccExponentEq]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨maxExponent, hMaxExponentEq⟩ : ∃ n : ℕ, n = (globalExponent + sumExponent) * 20 + fourDegreeSuccExponent + 1 := ⟨_, rfl⟩
  have hBoundSuccMulCPrimeLeW : (powerBound + 1) * c' ≤ W := by rw [hWEq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hBoundSuccMulAuxLeW : (powerBound + 1) * growthExponent3 ≤ W := by rw [hWEq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hExponentSumMulCHLeW : (powerBound + sumExponent) * cH ≤ W := by rw [hWEq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hA1 : 1 ≤ sumExponent := by omega
  obtain ⟨yExponent, C, hYExponentAux, hYExponentEstimate⟩ :=
    exists_prime_weighting_vanishing_lift L (A := (maxExponent : ℝ)) (by exact_mod_cast (by omega : 0 < maxExponent))
  obtain ⟨w, hWitness⟩ := hW C; obtain ⟨ceilYExponent, hBt⟩ : ∃ n : ℕ, n = ⌈yExponent⌉₊ := ⟨_, rfl⟩
  obtain ⟨Z₀, hZThreshold⟩ := exists_prime_product_between L
  refine ⟨c + c' + 3, by omega, fun B => ?_⟩
  obtain ⟨tExponent, hTExponentEq⟩ : ∃ n : ℕ, n = (4 * B + 5) * fieldDegree + 2 * B + c + c' + 8 := ⟨_, rfl⟩
  obtain ⟨p1, hp1⟩ : ∃ n : ℕ, n = tExponent * (powerBound + 1) := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ n : ℕ, n = tExponent * (ceilYExponent + 1 + W) := ⟨_, rfl⟩
  obtain ⟨logExponent, hLogExponentEq⟩ : ∃ n : ℕ, n = p1 + p2 + tExponent + 4 * B + 2 * growthExponent3 + 20 := ⟨_, rfl⟩
  refine ⟨logExponent, ?_⟩
  have hMPowTendsto : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ tExponent) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by omega : tExponent ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hMPowTendsto.eventually (hYExponentEstimate w hWitness), eventually_mul_log_pow_le_self (logExponent : ℝ) c,
    Filter.eventually_ge_atTop (200 + 8 * c + c' + fieldDegree + ⌈w.supportedSet ^ 10⌉₊ + ⌈C⌉₊ + ⌈Z₀⌉₊ + 8 * w.m0 +
      ⌈Real.exp w.supportedSet⌉₊)] with m hxm hlc hmN
  intro q₀ hsplit hMPowLeQ hQLeMPow
  have hTwoHundredLeM : (200 : ℝ) ≤ m := by exact_mod_cast (by omega : 200 ≤ m)
  have hEightCLeM : 8 * (c : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * c ≤ m)
  have hCPrimeLeM2 : c' ≤ m := by omega
  have hdm : (fieldDegree : ℝ) ≤ m := by exact_mod_cast (by omega : fieldDegree ≤ m)
  have hConstPowTenLeM : w.supportedSet ^ 10 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈w.supportedSet ^ 10⌉₊ ≤ m))
  have hCLeM : C ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈C⌉₊ ≤ m))
  have hZThresholdLeM : Z₀ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Z₀⌉₊ ≤ m))
  have hExpConstLeM : Real.exp w.supportedSet ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp w.supportedSet⌉₊ ≤ m))
  have hEightMZeroLeM : 8 * (w.m0 : ℝ) ≤ m := by exact_mod_cast (by omega : 8 * w.m0 ≤ m)
  have hu1 : (1 : ℝ) ≤ m := by linarith only [hTwoHundredLeM]
  have hu0 : (0 : ℝ) < m := by linarith only [hTwoHundredLeM]
  have hOneLeMPow : ∀ n : ℕ, (1 : ℝ) ≤ (m : ℝ) ^ n := fun n => one_le_pow₀ hu1
  have hMPowPos : ∀ n : ℕ, (0 : ℝ) < (m : ℝ) ^ n := fun n => pow_pos hu0 n
  have hMPowMono : ∀ i j : ℕ, i ≤ j → (m : ℝ) ^ i ≤ (m : ℝ) ^ j := fun i j h => pow_le_pow_right₀ hu1 h
  have hOneLeLogM : 1 ≤ Real.log m := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hTwoHundredLeM])
  have hFourLeM : (4 : ℝ) ≤ m := by linarith only [hTwoHundredLeM]
  have hFourMSqLeMFourth : 4 * (m : ℝ) * m ≤ (m : ℝ) ^ 4 := ParameterBounds5.four_mul_sq_le_pow_four hFourLeM
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (m : ℝ) ^ tExponent := ⟨_, rfl⟩
  rw [← hT] at hxm
  have hOneLeT : 1 ≤ T := by rw [hT]; exact hOneLeMPow tExponent
  have hTPos2 : 0 < T := by linarith only [hOneLeT]
  have hTPowMono : ∀ i j : ℕ, i ≤ j → T ^ i ≤ T ^ j := fun i j h => pow_le_pow_right₀ hOneLeT h
  have hTPowPos : ∀ n : ℕ, 0 < T ^ n := fun n => pow_pos hTPos2 n
  have hOneLeTPow3 : ∀ n : ℕ, 1 ≤ T ^ n := fun n => one_le_pow₀ hOneLeT
  have hMPowLeT : ∀ n : ℕ, n ≤ tExponent → (m : ℝ) ^ n ≤ T := fun n h => by rw [hT]; exact hMPowMono n tExponent h
  have hMLeT : (m : ℝ) ≤ T := by have := hMPowLeT 1 (by omega); rwa [pow_one] at this
  have hTwoHundredLeT : 200 ≤ T := by linarith only [hTwoHundredLeM, hMLeT]
  have hTLeTPow : ∀ n : ℕ, 1 ≤ n → T ≤ T ^ n := fun n h => by have := hTPowMono 1 n h; rwa [pow_one] at this
  have hMCubeLeT : (m : ℝ) ^ 3 ≤ T := hMPowLeT 3 (by omega); have hMFourthLeT : (m : ℝ) ^ 4 ≤ T := hMPowLeT 4 (by omega)
  have hQPos : (0 : ℝ) < q₀ := by exact_mod_cast q₀.2.pos
  have hOneLeQ : (1 : ℝ) ≤ q₀ := by exact_mod_cast q₀.2.one_lt.le
  have hQLeT : (q₀ : ℝ) ≤ T := hQLeMPow.trans (hMPowLeT _ (by omega))
  have hMPowLeQ2 : (m : ℝ) ^ (c + c' + 4) ≤ ((q₀ : ℕ) : ℝ) := (hMPowMono _ _ (by omega)).trans hMPowLeQ
  have hLogQNonneg : 0 ≤ Real.log q₀ := Real.log_nonneg hOneLeQ
  have hLogQLeMulLogM : Real.log q₀ ≤ ((2 * B : ℕ) : ℝ) * Real.log m := by
    have := Real.log_le_log hQPos hQLeMPow; rwa [Real.log_pow] at this
  have hFiftyMPowLeT : 50 * (m : ℝ) ^ (c' + 1) ≤ T := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (50 : ℝ) ≤ m) (hMPowPos (c' + 1)).le
    have h2 : (m : ℝ) * (m : ℝ) ^ (c' + 1) = (m : ℝ) ^ (c' + 2) := by ring
    have h3 := hMPowLeT (c' + 2) (by omega)
    linarith only [h1, h2, h3]
  obtain ⟨η, Lp, K, hEta, hEtaBound, hEtaAux, hLpProperty, hLpBound, hLpAux, hFourth, hExpLpEtaBound, hKParam, hVrBound, hTwoLeVr, hKL, htop, hTopAux,
    hLogBound34⟩ := exists_exponential_grid_parameters c c' hTwoHundredLeM hFiftyMPowLeT hMPowLeQ2
  have hExpLpEtaPos : 0 < Real.exp (Lp * η) := Real.exp_pos _
  have hExpLpEtaLeQ : Real.exp (Lp * η) ≤ q₀ :=
    hExpLpEtaBound.trans (mul_le_of_le_one_right hQPos.le (by have h := one_div_pos.2 hTPos2; linarith only [h]))
  have hExpLpEtaLeT : Real.exp (Lp * η) ≤ T := hExpLpEtaLeQ.trans hQLeT
  have hExpLpEtaLeTwiceMPow : Real.exp (Lp * η) ≤ 2 * (m : ℝ) ^ (2 * B) := by linarith only [hExpLpEtaLeQ, hQLeMPow, hMPowPos (2 * B)]
  obtain ⟨hExpKEtaEstimate, hKEstimate⟩ := ParameterBounds5.poly_and_log_bounds_le (E := Real.exp (K * η)) (K := (K : ℝ)) hTwoHundredLeM hQPos hQLeMPow
    (hMPowLeT _ (by omega)) (hMPowLeT _ (by omega)) hTopAux hLogBound34
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = (logExponent : ℝ) * Real.log m := ⟨_, rfl⟩
  have hNMulLogMLeEll : ∀ N : ℕ, N ≤ logExponent → (N : ℝ) * Real.log m ≤ ℓ := fun N h => by
    rw [hℓ]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by linarith only [hOneLeLogM])
  have hNLeEll : ∀ N : ℕ, N ≤ logExponent → (N : ℝ) ≤ ℓ := fun N h =>
    (le_mul_of_one_le_right (Nat.cast_nonneg N) hOneLeLogM).trans (hNMulLogMLeEll N h)
  have hTwoLeEll2 : 2 ≤ ℓ := by have := hNLeEll 2 (by omega); push_cast at this; linarith only [this]
  have hOneLeEll : 1 ≤ ℓ := by linarith only [hTwoLeEll2]
  have hEllNonneg : 0 ≤ ℓ := by linarith only [hOneLeEll]
  have hEllPowLeM : ℓ ^ c ≤ m := by rw [hℓ]; exact hlc
  have hEllLePow : ℓ ≤ ℓ ^ c := le_self_pow₀ hOneLeEll (by omega); have hEllLeM : ℓ ≤ m := hEllLePow.trans hEllPowLeM
  have hTwiceAuxAddElevenLeEll : (2 * growthExponent3 + 11 : ℝ) ≤ ℓ := by
    have := hNLeEll (2 * growthExponent3 + 11) (by omega); push_cast at this; linarith only [this]
  have hLogMLeEll : Real.log m ≤ ℓ := by have := hNMulLogMLeEll 1 (by omega); rwa [Nat.cast_one, one_mul] at this
  have hLogQLeEll : Real.log q₀ ≤ ℓ := hLogQLeMulLogM.trans (hNMulLogMLeEll _ (by omega))
  have hLogTPowLeEll : ∀ j : ℕ, tExponent * j ≤ logExponent → Real.log (T ^ j) ≤ ℓ := fun j hj => by
    rw [hT, ← pow_mul, Real.log_pow]; exact hNMulLogMLeEll _ hj
  have hLogTLeEll : Real.log T ≤ ℓ := by have := hLogTPowLeEll 1 (by omega); rwa [pow_one] at this
  have hLogTPowMulTLeEll : Real.log (T ^ powerBound * T) ≤ ℓ := by rw [← pow_succ]; exact hLogTPowLeEll _ (by omega)
  have hMEllSqLeMCube : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := ParameterBounds5.mul_sq_le_pow_three hEllNonneg hEllLeM
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = (T ^ zetaExponent)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (hOneLeTPow3 zetaExponent)
  have hNegTPowLeZeta : T ^ (-((maxExponent : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [hζ, ← hFieldDegreeEq]; exact ParameterBounds5.rpow_neg_div_le_inv_pow hOneLeT hOneLeFieldDegree (by omega)
  obtain ⟨w', ω, coordY, hWPrime, hOmega, hWPrimeAux, hTPowLeY, hYUpper, hYAux, hOmegaAux, hΛ⟩ := hxm ζ hNegTPowLeZeta hζ1
  rw [Real.rpow_natCast] at hTPowLeY
  rw [← hFieldDegreeEq] at hΛ
  have hYW : T ^ W ≤ (coordY : ℝ) := (hTPowMono W maxExponent (by omega)).trans hTPowLeY; have hOneLeTPowW : 1 ≤ T ^ W := hOneLeTPow3 W
  have hOneLeY : (1 : ℝ) ≤ coordY := hOneLeTPowW.trans hYW
  obtain ⟨hWBound, hBoxBound, hBoxAux⟩ := ParameterBounds5.doubled_pow_scale_bounds (W := W) (ceilYExponent := ceilYExponent) (by linarith only [hTwoHundredLeT]) hOneLeY hYUpper
    (by rw [hBt]; exact Nat.le_ceil yExponent)
  have hOneLeTwiceY : (1 : ℝ) ≤ 2 * coordY := by linarith only [hOneLeY]
  have hLogTwiceYMulTPowLeEll : Real.log (2 * (coordY : ℝ) * T ^ W) ≤ ℓ :=
    (Real.log_le_log hWBound hBoxBound).trans (hLogTPowLeEll _ (by omega))
  have hLogTwiceYLeEll : Real.log (2 * (coordY : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [hOneLeTwiceY]) hBoxAux).trans hLogTwiceYMulTPowLeEll
  have hTPowLeLambda : T ^ ((globalExponent + sumExponent) * 20) ≤ ω.Λ := by
    rw [hζ, inv_pow, ← pow_mul, ← hDegreeSuccExponentEq] at hΛ
    exact ParameterBounds5.pow_le_of_inv_pow_mul_div_le hOneLeT hYExponentAux (hCLeM.trans hMLeT) (by omega) hTPowLeY hΛ
  have hTwiceMLogTwiceYLeT : ((2 * m : ℕ) : ℝ) * Real.log (2 * (coordY : ℝ)) ≤ T := by
    push_cast; exact ParameterBounds5.two_mul_le_of_cube_le (by linarith only [hTwoHundredLeM]) (hLogTwiceYLeEll.trans hEllLeM) hMCubeLeT
  have hTPowWLeTPowGlobal : T ^ W ≤ T ^ globalExponent := hTPowMono _ _ (by omega)
  have hTPowWLeLambda : T ^ W ≤ ω.Λ := (hTPowMono _ _ (by omega)).trans hTPowLeLambda
  have hPrimeConstPowTenLeT : w'.supportedSet ^ 10 ≤ T := by rw [hOmega]; exact hConstPowTenLeM.trans hMLeT
  rw [hζ] at hYAux
  obtain ⟨sc, sc₁, g, hScaleData, hScaleAux2, hTLarge, hELeInvPow, hScaleTau, hScaleTauAux, hScaleLo, hScaleY, hScaleYAux, hCOne, hOneLeTPow, hOneAux, hScaleExtra, hScaleRest,
    hScaleOneLo, hInvNLeScale, hParamEq6, hLpEq, hKEq2, hScaleAux, hApply⟩ := WitnessConstants.exists_witness_constants (powerBound := powerBound) (globalExponent := globalExponent) (W := W) (zetaExponent := zetaExponent) w' ω hTwoHundredLeT hA1
    (by omega) (by omega) (by omega) (by omega : 1 ≤ m) hOmegaAux hTwiceMLogTwiceYLeT
    (by linarith only [hLogTwiceYLeEll, hEllLeM, hMLeT]) hTPowLeLambda hEta hEtaBound hKEstimate hExpKEtaEstimate hYW hTPowWLeLambda hYAux hPrimeConstPowTenLeT
  have hP1 : (T ^ powerBound * T) ^ c' ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact hTPowMono _ _ hBoundSuccMulCPrimeLeW
  have hP2 : (T ^ powerBound * T) ^ growthExponent3 ≤ T ^ W := by rw [← pow_succ, ← pow_mul]; exact hTPowMono _ _ hBoundSuccMulAuxLeW
  have hProdPowLe : (T ^ powerBound * T ^ sumExponent) ^ cH ≤ T ^ W := by rw [← pow_add, ← pow_mul]; exact hTPowMono _ _ hExponentSumMulCHLeW
  have hTLePow : T ≤ T ^ sumExponent := hTLeTPow sumExponent hA1
  have hIteratedPowLe : (T ^ sumExponent) ^ cH ≤ T ^ powerBound := by rw [← pow_mul]; exact hTPowMono _ _ (by omega)
  have hPowScaleProp : w'.HasWitnessAtScale cH sc g (T ^ sumExponent) :=
    hScaleAux cH (T ^ sumExponent) hTLePow hIteratedPowLe hProdPowLe
      (by rw [← pow_mul]; exact inv_anti₀ (hTPowPos _) (hTPowMono _ _ (by omega)))
  obtain ⟨Z, hZDef⟩ : ∃ Z : ℝ, Z = ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨hBoundLeZ, hAuxBound⟩ := ParameterBounds5.sq_scale_bounds hFourLeM hOneLeQ hQLeMPow
  rw [← hZDef] at hBoundLeZ hAuxBound
  have hMLeZ : (m : ℝ) ≤ Z := by
    have := hMPowMono 1 4 (by omega); rw [pow_one] at this; exact this.trans hBoundLeZ
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (2 * (coordY : ℝ) * T ^ W) ^ (2 * m + 2) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeTwiceY hOneLeTPowW)
  have hLogXLe : Real.log X ≤ (2 * m + 2) * ℓ := by
    rw [hX, Real.log_pow]; push_cast
    exact mul_le_mul_of_nonneg_left hLogTwiceYMulTPowLeEll (by positivity)
  have hLogXLeZ : Real.log X ≤ Z := ParameterBounds5.le_of_linear_bound_of_pow_four_le hFourLeM hEllLeM hLogXLe hBoundLeZ
  obtain ⟨Qs, hQs, hQsBound2, hNX⟩ := hZThreshold Z X (hZThresholdLeM.trans hMLeZ) hX1 hLogXLeZ
  obtain ⟨N₀, hN₀⟩ : ∃ n : ℕ, n = ∏ Q ∈ Qs, (Q : ℕ) := ⟨_, rfl⟩
  rw [← hN₀] at hQsBound2 hNX
  have hN0Pos : 0 < N₀ := by rw [hN₀]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hN0PosReal : (0 : ℝ) < N₀ := by exact_mod_cast hN0Pos
  obtain ⟨hN0Prop, hNZeroBound, hXNondeg, hExpLeN0⟩ :=
    ParameterBounds5.products_and_exp_le_of_pow_le (N := (N₀ : ℝ)) hOneLeT hOneLeY (by rw [← hX]; exact hQsBound2)
  have hExpLeN0_2 : Real.exp (ℓ ^ c) ≤ N₀ := hExpLeN0 _ hEllPowLeM
  have hcard : (Fintype.card w'.D : ℝ) = fieldDegree := by exact_mod_cast w'.card_index_eq_finrank2.trans hFieldDegreeEq.symm
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w'.D := by rw [hcard]; exact_mod_cast hOneLeFieldDegree
  have hOneLeM0 : (1 : ℝ) ≤ w'.m0 := by exact_mod_cast w'.reduction8.hMZeroPos3
  have hLogEightM0Le : Real.log (8 * (w'.m0 : ℝ)) ≤ ℓ :=
    (Real.log_le_log (by linarith only [hOneLeM0]) (by rw [hWPrimeAux]; exact hEightMZeroLeM)).trans hLogMLeEll
  obtain ⟨e, v₁, targetModulus, hv₁, hProduct, hModulusAux, huAux, hExponentAux, hLogQFamilyLe, hN0Le, hExtra⟩ :=
    ParameterBounds5.exists_dyadic_modulus_seq (a := growthExponent3) hOneLeCardD hOneLeT hOneLeQ w'.reduction8.hMZeroPos3 hN0Pos hLogEightM0Le hLogTLeEll
  obtain ⟨commonModulus, hNDef⟩ : ∃ n : ℕ, n = targetModulus (2 * m) := ⟨_, rfl⟩
  have hN0LeN : (N₀ : ℝ) ≤ commonModulus := by rw [hNDef]; exact hN0Le _
  have hOneLeN : (1 : ℝ) ≤ commonModulus := (by exact_mod_cast hN0Pos : (1 : ℝ) ≤ N₀).trans hN0LeN
  have hLogNLe : Real.log commonModulus ≤ m * ℓ ^ 2 := by
    have hV1Pos : (0 : ℝ) < v₁ := by rw [hv₁]; exact_mod_cast Nat.ceil_pos.2 (hTPowPos growthExponent3)
    have hProdPos : (0 : ℝ) < (w'.m0 : ℝ) * 2 ^ e (2 * m) * v₁ :=
      mul_pos (mul_pos (by linarith only [hOneLeM0]) (by positivity)) hV1Pos
    have h3 := hLogQFamilyLe (2 * m)
    push_cast at h3
    rw [hNDef, hExtra]
    exact ParameterBounds5.log_prod_le_mul_sq hN0PosReal hProdPos (by linarith only [hBoundLeZ, hMPowPos 4]) hX1 hOneLeCardD hNX hAuxBound
      (by rw [Real.log_pow]; exact hNMulLogMLeEll _ (by omega)) hLogXLe hLogQNonneg hLogQLeEll hu1 h3 hTwiceAuxAddElevenLeEll
  have hLogNNonneg : 0 ≤ Real.log commonModulus := Real.log_nonneg hOneLeN
  have hLogNLeT : Real.log commonModulus ≤ T := (hLogNLe.trans hMEllSqLeMCube).trans hMCubeLeT
  have hCardMulLeT : (Fintype.card w'.D : ℝ) * (m * ℓ ^ 2) ≤ T := by
    rw [hcard]
    have h1 := mul_le_mul hdm hMEllSqLeMCube (by positivity) hu0.le
    have h2 : (m : ℝ) * (m : ℝ) ^ 3 = (m : ℝ) ^ 4 := by ring
    linarith only [h1, h2, hMFourthLeT]
  have hPowCardLeT : (4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ^ Fintype.card w'.D ≤ T := by
    rw [← hZDef, w'.card_index_eq_finrank2, ← hFieldDegreeEq]
    calc (4 * Z) ^ fieldDegree ≤ ((m : ℝ) ^ (4 * B + 5)) ^ fieldDegree :=
          pow_le_pow_left₀ (by linarith only [hBoundLeZ, hMPowPos 4]) hAuxBound fieldDegree
      _ = (m : ℝ) ^ ((4 * B + 5) * fieldDegree) := by rw [← pow_mul]
      _ ≤ T := hMPowLeT _ (by omega)
  have hThirtyTwoLe : 32 * (c : ℝ) * m ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    rw [← hZDef]
    have := mul_le_mul_of_nonneg_right hEightCLeM hu0.le
    linarith only [this, hFourMSqLeMFourth, hBoundLeZ]
  have hParamLeEll : w.supportedSet ≤ ℓ := by
    calc w.supportedSet = Real.log (Real.exp w.supportedSet) := (Real.log_exp _).symm
      _ ≤ Real.log m := Real.log_le_log (Real.exp_pos _) hExpConstLeM
      _ ≤ ℓ := hLogMLeEll
  have hPowNonneg : ∀ j : ℕ, 0 ≤ (T ^ powerBound * T) ^ j := fun j => (pow_pos (mul_pos (hTPowPos powerBound) hTPos2) j).le
  have hProdPowNonneg : 0 ≤ (T ^ powerBound * T ^ sumExponent) ^ cH := (pow_pos (mul_pos (hTPowPos powerBound) (hTPowPos sumExponent)) cH).le
  refine ⟨w', {
      sc := sc, sc₁ := sc₁, g := g, Lp := Lp, ℓ := ℓ, T' := T ^ sumExponent, Qs := Qs, N₀ := N₀, e := e,
      v₁ := v₁, targetModulus := targetModulus, commonModulus := commonModulus,
      n_eq := hScaleAux2, n₁ := hCOne, ω₁ := hScaleYAux.trans hScaleData.symm, T₁ := hOneLeTPow.trans hTLarge.symm,
      e₁ := hOneAux.trans hELeInvPow.symm, τ₁ := hScaleExtra.trans hScaleTau.symm, G₁ := hScaleRest.trans hScaleTauAux.symm,
      lo₁ := hScaleOneLo.trans hScaleLo.symm, Y₁ := hInvNLeScale.trans hScaleY.symm,
      hNZeroEq := hN₀, hModulusProduct := hProduct, hLastEq3 := hNDef, hPos28 := hModulusAux, hVOneEq := by rw [hTLarge]; exact hv₁,
      hPowerLower5 := fun n _ => by rw [hTLarge]; exact huAux n, hEMono2 := fun n hn => hExponentAux hn,
      hLogLe26 := fun n _ => hLogQFamilyLe n, hCPrimeLeM := hCPrimeLeM2, hTwoLeEll := hTwoLeEll2,
      bound_spec := by rw [hScaleY, hScaleLo]; linarith only [hOneLeY], hScaleValid := hApply c' (by omega) hP1,
      scale_le_S := by rw [hOmega]; exact hParamLeEll, hLogYLeEll := by rw [hScaleY]; exact hLogTwiceYLeEll, hEllLeM3 := hEllLeM, hEllPowLeM2 := hEllPowLeM,
      etaLe2 := by rw [hLpEq]; exact hEtaAux, hParameterBound7 := by rw [hLpEq]; exact hVrBound,
      hBetaEtaBound := by
        rw [hParamEq6, hLpEq, hKEq2]
        calc 4 * ((m : ℝ) ^ 2 * (T ^ powerBound * Real.exp (Lp * η) * (m : ℝ) ^ c)) =
              T ^ powerBound * (4 * (m : ℝ) ^ (c + 2) * Real.exp (Lp * η)) := by ring
          _ ≤ T ^ powerBound * Real.exp (K * η) := mul_le_mul_of_nonneg_left htop (hTPowPos powerBound).le,
      hTPowBound5 := by rw [hTLarge]; exact hMPowLeT c' (by omega),
      hProductLeModulus := by rw [hScaleY, hParamEq6, hTLarge]; exact (hNZeroBound _ (hPowNonneg c') hP1).trans hN0LeN, hLogModulusLeMEllSq := hLogNLe,
      hFamilyLowerBounds := fun n _ => by
        rw [hScaleY, hParamEq6, hTLarge]
        exact ⟨(hXNondeg _ (hPowNonneg c') hP1).trans (hN0Le n), hExpLeN0_2.trans (hN0Le n)⟩,
      hGrowthScaleValid := hApply growthExponent3 (by omega) hP2, inv_T_le_eta := by rw [hTLarge, hLpEq]; exact hLpBound, hqZeroSplit := hsplit,
      hLogQBound5 := by rw [hTLarge]; exact hQLeT, K_le_two_L := by rw [hKEq2]; exact hKL, hExpLEtaBound := by rw [hLpEq, hTLarge]; exact hExpLpEtaBound,
      hExpRange := by rw [hLpEq]; exact ⟨hLpAux, hFourth⟩, hQGood := fun Q hQ => (hQs Q hQ).1,
      hQRange5 := fun Q hQ => by rw [← hZDef]; exact ⟨(hQs Q hQ).2.1, (hQs Q hQ).2.2⟩,
      hPowCardLe := by rw [hTLarge]; exact hPowCardLeT,
      hNZeroLower := by
        rw [hScaleY, hParamEq6, hTLarge, pow_mul (T ^ powerBound * T) growthExponent3]
        exact hN0Prop _ (pow_nonneg (hPowNonneg growthExponent3) _) (pow_le_pow_left₀ (hPowNonneg growthExponent3) hP2 _),
      hCardMLe := by rw [hTLarge]; exact hCardMulLeT,
      hMPowLeBeta := by
        rw [hParamEq6]; exact (pow_le_pow_left₀ hu0.le hMLeT _).trans (hTPowMono _ _ (by omega)),
      hDepthExpressionBound := by
        rw [hParamEq6, hLpEq, hScaleTauAux]
        exact (polynomial_terms_le_T_pow hu0.le hMLeT (by linarith only [hTwoHundredLeT]) hExpLpEtaPos.le hExpLpEtaLeT hLogNNonneg hLogNLeT hEllNonneg
          (hEllPowLeM.trans hMLeT)).trans (hTPowMono _ globalExponent (by omega)),
      depth_le := by
        rw [hParamEq6, hLpEq, hTLarge]
        exact c_mul_term_le_beta_T (a := 2 * B) (by have h := (Nat.cast_nonneg c : (0 : ℝ) ≤ c); linarith only [hEightCLeM, h]) hu0 (hTPowPos powerBound).le hExpLpEtaPos.le hExpLpEtaLeTwiceMPow (hMPowLeT _ (by omega)),
      hProdLe10 := by
        rw [hParamEq6, hLpEq, hTLarge]
        exact ParameterBounds5.scaled_error_le_mul_of_pow_le hFourLeM (hTPowPos powerBound).le hExpLpEtaPos.le hExpLpEtaLeTwiceMPow (hMPowLeT _ (by omega)),
      hTBound6 := by rw [hTLarge]; exact hTLePow, hInvTPrimeLeE := by rw [hELeInvPow], hValidScale7 := hPowScaleProp,
      hBetaTPrimePowLeG := by rw [hParamEq6, hScaleTauAux]; exact hProdPowLe.trans hTPowWLeTPowGlobal,
      hTauUpper3 := by rw [hScaleTau]; exact inv_anti₀ (pow_pos (hTPowPos sumExponent) cH) hIteratedPowLe, hInvBetaLeTau2 := by rw [hParamEq6, hScaleTau],
      hProductLeModulus2 := by rw [hScaleY, hParamEq6]; exact (hNZeroBound _ hProdPowNonneg hProdPowLe).trans hN0LeN,
      hModulusLower := fun n _ => by rw [hScaleY, hParamEq6]; exact (hXNondeg _ hProdPowNonneg hProdPowLe).trans (hN0Le n),
      hLogQLe13 := by rw [hLpEq]; exact hKParam, hEtaLeInv := by rw [hLpEq]; exact hLpProperty,
      hLogTLeL := by rw [hTLarge]; exact hLogTLeEll, hLogBetaLe2 := by rw [hParamEq6, hTLarge]; exact hLogTPowMulTLeEll,
      hTwoLeExpLEta := by rw [hLpEq]; exact hTwoLeVr,
      hCLarge3 := hThirtyTwoLe }, hℓ.le⟩

end ZeroEstimates.Field.Quantitative2
