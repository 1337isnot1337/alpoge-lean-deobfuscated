/- Reading edition
Proves that the moduli-domination condition is monotone, gives two comparisons between low
digit-sum levels, and derives controlled approximation of combined families from a band
approximant hypothesis.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.U.UniformProfileFilter
public import P.Zeta.W.WindowCongruenceAndInterpolation
public import P.Zeta.T.TruncatedDominatedFilter
public import P.Zeta.F.FilterParameterMonotonicity
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem isModuliDominated_mono2 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : isModuliDominated K Q) (hK : K' ≤ K) :
    isModuliDominated K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem div_le_level_three {sc : InfiniteDepthScaling} {x ϖ : ℝ} (hx : x ≤ sc.T ^ (1 / 2 : ℝ)) (hϖ : sc.T ≤ ϖ) :
    x / ϖ ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : 0 < sc.T := by linarith
  have h1 : x / ϖ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by
    rcases le_or_gt x 0 with h0 | h0
    · have : x / ϖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      exact this.trans (by positivity)
    · calc x / ϖ ≤ x / sc.T := div_le_div_of_nonneg_left h0.le hTPos4 hϖ
        _ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by gcongr
  have h2 : sc.T ^ (1 / 2 : ℝ) / sc.T = sc.T ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one hTPos4.ne']
  rw [h2] at h1
  refine h1.trans ?_
  unfold PrimePowerApproximation.lowDigitSum
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem ten_mul_level_three_le_four {sc : InfiniteDepthScaling} (hT : (10 : ℝ) ^ 41 ≤ sc.T) : 10 * PrimePowerApproximation.lowDigitSum sc 3 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
  have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hPowerLowerBound : (10 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have e1 : ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) = (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (10 : ℝ) ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
        _ ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (10 : ℝ) ≤ ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) := e1 ▸ e2
      _ ≤ sc.T ^ (2 / 81 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  unfold PrimePowerApproximation.lowDigitSum
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ (2 / 81 : ℝ) := by
    rw [← Real.rpow_add hTPos4]
    norm_num
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_left hPowerLowerBound (by positivity)

theorem exists_controlled_approx_of_band (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (κ m : ℕ), 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (𝒥 : Set ℝ), MeasurableSet 𝒥 → 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ)) →
    ∀ J : ∀ i, w.VanishingWeights sc (Q i) (ZeroEstimates.Cone.prefixProfile sc.n (𝒥.indicator fun _ => (1 : ℝ≥0))),
      TransferCertificate.ControlledApprox (combineNodes ϖ R fun v => placeModFamily (κ := κ) J v)
        (StructuralData.smul ((5 * m : ℕ) : ℝ≥0) (StructuralData.stack fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData))
        (PrimePowerApproximation.lowDigitSum sc 4) := by
  obtain ⟨-, c₁, hcOne⟩ := exists_controlled_approx_of_profile
  obtain ⟨c₂, htu⟩ := UniformProfileFilter.exists_uniform_profile_filter
  obtain ⟨c₃, hra⟩ := UniformProfileFilter.exists_truncated_dominated_filter
  refine ⟨0, max (max c₁ c₂) (max c₃ 40), ?_⟩
  intro w sc g hScaleBound Θ hΘ hThetaLeT κ m hm hmLeTheta hKappaLe ϖ R hTLeVarpi hVarpiBound hRLower hRLeGFourth Q _ hQ hLogTheta 𝒥 hJMeas hSetBound2 J
  unfold TransferCertificate.ControlledApprox
  intro X hX
  have hc₁ : c₁ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc₃ : c₃ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hFortyLeMax : 40 ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ hOneLeTheta h).trans hThetaLeT
  have hTPowLeBeta : sc.T ^ (max (max c₁ c₂) (max c₃ 40)) ≤ g.β := hScaleBound.width_params_exist.2.2.2.1
  have hHundredLeBeta : (100 : ℝ) ≤ g.β := le_trans hHundredLeT (le_trans (le_self_pow₀ hOneLeT (by omega)) hTPowLeBeta)
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hQBetaTPow : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → isModuliDominated ((g.β * sc.T) ^ c') Q :=
    fun c' h => isModuliDominated_mono2 hQ (pow_le_pow_right₀ hOneLeBetaT h)
  have hScaleSub := hScaleBound.prime_power_scale_of_bounds
  have hlo : (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) ≤ sc.lo := hScaleBound.width_params_exist.2.2.2.2.1
  have hOneLeVarpi : (1 : ℝ≥0) ≤ ϖ := by
    have : (1 : ℝ) ≤ ϖ := by linarith
    exact_mod_cast this
  have hS := hcOne w sc g (ScaleBounds7.mono hScaleBound hc₁) Θ hΘ (hThetaPowLeT c₁ hc₁) κ m hm hmLeTheta hKappaLe ϖ R hTLeVarpi hVarpiBound hRLower hRLeGFourth Q
    (hQBetaTPow c₁ hc₁) hLogTheta _ J X hX
  have hU := htu w sc g (ScaleBounds7.mono hScaleBound hc₂) Θ hΘ (hThetaPowLeT c₂ hc₂) κ m hmLeTheta hKappaLe Q _ J X hX
  obtain ⟨hA, hA'⟩ := hra w sc g (ScaleBounds7.mono hScaleBound hc₃) Θ hΘ (hThetaPowLeT c₃ hc₃) κ m hm hmLeTheta hKappaLe ϖ R hTLeVarpi hVarpiBound
    hRLower hRLeGFourth Q (hQBetaTPow c₃ hc₃) hLogTheta _ J X hX
  have hprime : ∀ P ∈ sc.ω.S, (m : ℝ) < ((P : ℕ) : ℝ) ∧
      (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    obtain ⟨hPProp, hPrimeBound10⟩ := sc.bounded2 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    refine ⟨?_, ?_, hPrimeBound10⟩
    · have h1 : (m : ℝ) ≤ sc.T := hmLeTheta.trans ((le_self_pow₀ hOneLeTheta (by omega)).trans hThetaLeT)
      have h2 : sc.T < g.β * sc.T := by nlinarith
      have h3 : g.β * sc.T ≤ (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) := le_self_pow₀ hOneLeBetaT (by omega)
      have h4 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hPProp
      linarith
    · calc (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log sc.Y := by
            gcongr
            all_goals exact_mod_cast hPrimeBound10
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := hScaleSub.2.1
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos4]
      linarith [sc.power_bound, (div_le_one hTPos4).mpr hOneLeT, show 1 / sc.T ≤ 1 from (div_le_one hTPos4).mpr hOneLeT]
    exact sc.tauBound2.trans (pow_le_one₀ (div_nonneg sc.tPowInvPos.le hTPos4.le) he)
  have hExistsE : ∀ P ∈ sc.ω.S, ∃ E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      Bounds5 sc.τ E (fun α o => ((X o α).val : ℤ)) := by
    intro P hP
    have hPrimeBound10 := (hprime P hP).2.2
    have hQP : ∀ α : CoordIndex2 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q α.2 := by
      intro α
      have hh := (J α.2).hat
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPrimeBound10 _
      linarith
    have hQPos : ∀ α : CoordIndex2 κ m, (0 : ℝ) < Q α.2 := fun α => by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨E, hEFirst, hESecond⟩ := exists_reduction_close (q := fun α : CoordIndex2 κ m => Q α.2)
      (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) (fun α => by
        have h1 := hQP α
        have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α.2 := by nlinarith [hQPos α, sc.tauPos]
        exact_mod_cast h2)
    refine ⟨E, hEFirst, fun α => (hESecond α).trans ?_⟩
    rw [div_le_iff₀ (hQPos α)]
    push_cast
    nlinarith [hQP α, hQPos α, sc.tauPos]
  have hPrimeDist : sc.ω.ForMostGoodPrimes (1 / 8 + 1 / 8) fun P =>
      dist (w.A.restrictValue P ((combineNodes ϖ R fun v => placeModFamily (κ := κ) J v).Y X))
        (w.A.restrictValue P ((StructuralData.smul ((5 * m : ℕ) : ℝ≥0)
          (StructuralData.stack fun α : CoordIndex2 κ m => (J α.2).toRationalApproximantFamily.toStructuralData)).Y X)) ≤ 3 * PrimePowerApproximation.lowDigitSum sc 3 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hS hU) le_rfl ?_
    rintro P hP ⟨hPs, hPCond⟩
    obtain ⟨hmLtPReal, hPrimeProp, -⟩ := hprime P hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    obtain ⟨E, hE⟩ := hExistsE P hP
    have h1 := hPs h7 E hE
    have h2 := hPCond h7 E hE
    have hmLtP : m < (P : ℕ) := by exact_mod_cast hmLtPReal
    have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.pos)
    have h3 := (UniformProfileFilter.dist_fibreInterp_cone_le w sc h7 hmLtP hOneLeVarpi hJMeas hSetBound2 E hE.1).trans
      (div_le_level_three ?_ hTLeVarpi)
    · have h13 := (dist_triangle _ _ _).trans (add_le_add h1 h3)
      have := (dist_triangle_right _ _ _).trans (add_le_add h13 h2)
      linarith
    · rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have hThetaTenLeT : Θ ^ 10 ≤ sc.T := hThetaPowLeT 10 (by omega)
      have hThetaFifthLeSqrtT : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Θ ^ 5 = Real.sqrt ((Θ ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hThetaTenLeT)
      have hL : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
        hPrimeProp.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
      have hnLogPNonneg : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := by positivity
      have hk : (κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ Θ * (2 * Θ) * Θ ^ 2 := by
        have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have h2 : (m : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by positivity) hmLeTheta 2
        gcongr
      have hThetaProdLeFifth : Θ * (2 * Θ) * Θ ^ 2 ≤ Θ ^ 5 := by
        have : 0 ≤ Θ ^ 4 := by positivity
        nlinarith
      have hSqrtTMulSelf : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
        rw [← Real.rpow_add hTPos4]
        norm_num
      calc (κ : ℝ) * (((m : ℝ) + 1) * (m : ℝ) ^ 2 * sc.n * Real.log ((P : ℕ) : ℝ))
          = ((κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
        _ ≤ Θ ^ 5 * sc.T ^ (1 / 2 : ℝ) := by
            apply mul_le_mul (hk.trans hThetaProdLeFifth) hL hnLogPNonneg (by positivity)
        _ ≤ sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) := by gcongr
        _ = sc.T := hSqrtTMulSelf
  have hG : (100 : ℝ) ≤ sc.G := hHundredLeT.trans sc.threshold_le_half
  have hOneLeG : (1 : ℝ) ≤ sc.G := by linarith
  have hLambdaPos : 0 < sc.ω.Λ := sc.ω.lambda_pos2
  obtain ⟨S, hSEq⟩ : ∃ S : ℝ, S = sc.G ^ 10 + 2 := ⟨_, rfl⟩
  obtain ⟨N, hNEq⟩ : ∃ N : ℝ, N = sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T)) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hSEq]; positivity
  have hNPos : 0 < N := by rw [hNEq]; positivity
  have hSLeThreeGTen : S ≤ 3 * sc.G ^ 10 := by
    have : (1 : ℝ) ≤ sc.G ^ 10 := one_le_pow₀ hOneLeG
    linarith
  have hN' : N ≤ 36002 * sc.G ^ 21 := by
    have e : N = 2 * sc.G ^ 10 + 4000 * S ^ 2 * sc.T := by
      rw [hNEq]
      field_simp
      ring
    have hGTenLeGPow21 : sc.G ^ 10 ≤ sc.G ^ 21 := pow_le_pow_right₀ hOneLeG (by norm_num)
    have hS2 : S ^ 2 ≤ (3 * sc.G ^ 10) ^ 2 := pow_le_pow_left₀ hS0.le hSLeThreeGTen 2
    have h1 : 4000 * S ^ 2 * sc.T ≤ 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G := by
      gcongr
      exact sc.threshold_le_half
    have h2 : 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G = 36000 * sc.G ^ 21 := by ring
    rw [e]
    linarith
  have hSNTSqLeLambda : 32 * S * N * sc.T ^ 2 ≤ sc.ω.Λ := by
    have h1 : 32 * S * N * sc.T ^ 2 ≤ 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 := by
      gcongr
      exact sc.threshold_le_half
    have h2 : 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 = 3456192 * sc.G ^ 33 := by ring
    have h3 : (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 40 := by
      have h7 : (3456192 : ℝ) ≤ sc.G ^ 7 :=
        calc (3456192 : ℝ) ≤ 100 ^ 7 := by norm_num
          _ ≤ sc.G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
      calc (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 7 * sc.G ^ 33 := by gcongr
        _ = sc.G ^ 40 := by ring
    have h4 : sc.G ^ 40 ≤ sc.G ^ (max (max c₁ c₂) (max c₃ 40)) := pow_le_pow_right₀ hOneLeG hFortyLeMax
    have h5 := hScaleBound.lambdaLe
    linarith
  have hK0 : 0 < 4 * N / sc.ω.Λ := by positivity
  have hGTenAddLeS : sc.G ^ 10 + 2 * (1 / sc.T) ≤ S := by
    have : 1 / sc.T ≤ 1 := (div_le_one hTPos4).mpr hOneLeT
    rw [hSEq]
    linarith
  have hε : 1 / 8 + 1 / 8 + (sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T))) /
      (4 * N / sc.ω.Λ * sc.ω.Λ) < 1 := by
    rw [← hNEq]
    have e : N / (4 * N / sc.ω.Λ * sc.ω.Λ) = 1 / 4 := by
      field_simp
    rw [e]
    norm_num
  have hfin := ZeroEstimates.Setup2.dist_le_of_reductions_close w hA hA' (δ := 1 / sc.T) (S := S) (K := 4 * N / sc.ω.Λ)
    (by positivity) hGTenAddLeS hGTenAddLeS hK0 sc.ω hPrimeDist hε
  have hsq : Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ 1 / sc.T := by
    have h1 : 8 * S * (4 * N / sc.ω.Λ) ≤ (1 / sc.T) ^ 2 := by
      calc 8 * S * (4 * N / sc.ω.Λ) = 32 * S * N / sc.ω.Λ := by ring
        _ ≤ 32 * S * N / (32 * S * N * sc.T ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hSNTSqLeLambda
        _ = (1 / sc.T) ^ 2 := by
            field_simp
    calc Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ Real.sqrt ((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  have hTenPow41LeT : (10 : ℝ) ^ 41 ≤ sc.T := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hScaleSub.1
  have hLowDigitSumLower : (409 : ℝ) / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
    refine div_le_level_three ?_ le_rfl
    rw [← Real.sqrt_eq_rpow]
    calc (409 : ℝ) = Real.sqrt (409 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by
          have : (409 : ℝ) ^ 2 ≤ 10 ^ 41 := by norm_num
          linarith)
  have hPowerLowerBound := ten_mul_level_three_le_four hTenPow41LeT
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hErrorSumEq : 2 * (100 / sc.T + 100 / sc.T + 4 * (1 / sc.T)) + 1 / sc.T = 409 / sc.T := by
    field_simp
    ring
  linarith

end ZetaTheory.Filter
