/- Reading edition
Under a layered correlation hypothesis, constructs nonnegative test functions decomposed
around a target with small L² mass whose prime shift correlation is bounded by a main mass
product plus explicit errors.
-/

module

public import P.Zeta.L.LogDerivativePairingDefinitions
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.Zeta.B.BlockSumFourierDifferenceBounds
public import P.Zeta.A.AssembledProfileCorrelationBound
public import P.Zeta.S.StepApproximationTargetError
public import P.Zeta.W.WindowedBlockProfileBounds
public import P.Zeta.B.BinScaleAndProfileSumBounds
public import P.Zeta.F.FourierIntegralVariationBounds

@[expose] public section

namespace ZetaTheory

open Complex MeasureTheory TargetApprox

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem exists_test_function_prime_correlation_bound (hq : layeredCorrelationBound sh) (hFieldResult : ZeroEstimates.isShareSystem sh) (γ : ℝ) (ψ : G → ℂ)
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m : ℕ) (β : ℝ), 4 ≤ m → 0 < β → β ≤ 1 / (4 * m) →
      ∃ (K0 : ℕ) (A C1 : ℝ), ∀ ε δ tLower : ℝ, 0 < ε → ε < 1 / 8 → 0 < δ →
        ∃ T ≥ tLower, ∃ F hMulBound6 errorB : G → ℝ → ℝ,
          IsBoundedVariationSupported T F ∧ (∀ τ u, 0 ≤ F τ u) ∧
          ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 ≤ C0 * (2 * ε * T) ∧
          (∀ τ u, F τ u = target γ ψ (2 * ε * T) T τ u + hMulBound6 τ u + errorB τ u) ∧
          (∀ τ, IntervalIntegrable (hMulBound6 τ) volume 0 T ∧ IntervalIntegrable (errorB τ) volume 0 T) ∧
          (∀ τ t, ‖truncFourier T (hMulBound6 τ) t‖ ≤ C0 * m * logScaleBound (2 * ε * T) T * β ∧
            (t ≠ 0 → ‖truncFourier T (hMulBound6 τ) t‖ ≤ C0 * m * logScaleBound (2 * ε * T) T / |t|)) ∧
          (∀ τ t, ‖truncFourier T (errorB τ) t‖ ≤ C0 * (1 + |γ|) * logScaleBound (2 * ε * T) T / m ∧
            (t ≠ 0 → ‖truncFourier T (errorB τ) t‖ ≤ C0 * (1 + |γ|) * logScaleBound (2 * ε * T) T / |t|)) ∧
          primeShiftCorrelation sh K0 T (expHalfTwist F) ≤
            dampedMass T (expHalfTwist F) * mass2 T (expHalfTwist F) / Fintype.card G +
              A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
                  δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  refine ⟨1100 * ((Fintype.card G : ℝ) + 1), by positivity, ?_⟩
  intro m β hm hBeta hBetaBound
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hFourLeM : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hBetaLeSixteenth : β ≤ 1 / 16 := by
    refine hBetaBound.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨c1, hc1, C1, K0, hQuantitativeBound⟩ := hq β hBeta (by linarith)
  refine ⟨K0, 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1), C1, ?_⟩
  intro ε δ tLower hε hEpsBound hδ
  obtain ⟨T, hMaxLeT, η, hη, hEtaBound, φ, hPhi, hPhiBound, hPhiAux, hQ⟩ :=
    hQuantitativeBound ε hε (by linarith) δ hδ (max tLower (1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2))
  have hThresholdLeT : tLower ≤ T := le_trans (le_max_left _ _) hMaxLeT
  have hEpsExprLeT : 1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2 ≤ T := le_trans (le_max_right _ _) hMaxLeT
  have hLogInvEpsAddOneNonneg : 0 ≤ Real.log (1 / ε + 1) := Real.log_nonneg (by
    have : 0 < 1 / ε := by positivity
    linarith)
  have hInvTwoEpsPos : 0 < 1 / (2 * ε) := by positivity
  have hTwoLeT : 2 ≤ T := by linarith
  have hTPos : 0 < T := by linarith
  have hu0 : 1 ≤ 2 * ε * T := by
    have h1 : 1 / (2 * ε) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hFourLogLeT : 4 * Real.log (1 / ε + 1) ≤ T := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / (m : ℝ) := ⟨_, rfl⟩
  have hDeltaPos : 0 < Δ := by rw [hΔ]; positivity
  have hDeltaLeQuarter : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have hFourBetaLe : 4 * β ≤ Δ := by
    rw [hΔ]
    have h1 : β ≤ 1 / (4 * m) := hBetaBound
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hm0]
    linarith
  have hMEq : (m : ℝ) = 1 / Δ := by rw [hΔ, one_div_one_div]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊T / Δ⌋₊ - 1 := ⟨_, rfl⟩
  have hOneLeFloorTDivDelta : 1 ≤ ⌊T / Δ⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ hDeltaPos]
    linarith
  have hRT : (R : ℝ) * Δ ≤ T := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub hOneLeFloorTDivDelta]; ring
    have h2 : (⌊T / Δ⌋₊ : ℝ) * Δ ≤ T := by
      have := Nat.floor_le (show 0 ≤ T / Δ by positivity)
      rwa [le_div_iff₀ hDeltaPos] at this
    nlinarith
  have hTR : T ≤ ((R : ℝ) + 2) * Δ := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub hOneLeFloorTDivDelta]; ring
    have h2 := Nat.lt_floor_add_one (T / Δ)
    rw [div_lt_iff₀ hDeltaPos] at h2
    nlinarith
  have hM1 : 1 ≤ logScaleBound (2 * ε * T) T := by
    unfold logScaleBound
    have h5 : (5 : ℝ) ≤ 1 + T / (2 * ε * T) := by
      rw [show T / (2 * ε * T) = 1 / (2 * ε) by field_simp]
      rw [le_div_iff₀ (by positivity)] at *
      have : 4 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hl : 1 ≤ Real.log (1 + T / (2 * ε * T)) := by
      have hOneLeLogFive : (1 : ℝ) ≤ Real.log 5 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      exact hOneLeLogFive.trans (Real.log_le_log (by norm_num) h5)
    nlinarith
  have hKey := fun τ : G => TargetApprox.fourier_blockSum_sub_stepApprox_le hψ (u0 := 2 * ε * T) (T := T) (Δ := Δ) (β := β)
    (R := R) τ hu0 hDeltaPos hDeltaLeQuarter hBeta hRT hTR hM1
    (TargetApprox.binBlockFn φ η β ε T Δ τ) (TargetApprox.binCoeff φ η β ε T Δ γ ψ τ)
    (fun r => TargetApprox.profileSum η β (TargetApprox.binProfile φ ε T Δ τ r))
    (fun r => div_nonneg
      (intervalIntegral.integral_nonneg (by nlinarith) fun u _ =>
        ((TargetApprox.target_measurable_bounds_support_integral hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) hTPos.le τ).2.1 u).1)
      (intervalIntegral.integral_nonneg (by linarith) fun u _ =>
        ((TargetApprox.windowedBlock_bounds_and_variation hη hEtaBound hFourBetaLe (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (hPhi _ _ _ _).1) (fun k hk => hPhiBound _ _ _ _ hk)).2.1 u).1))
    (fun r => (TargetApprox.windowedBlock_bounds_and_variation hη hEtaBound hFourBetaLe (by linarith) (by positivity)
          (fun k => (hPhi _ _ _ _).1) (fun k hk => hPhiBound _ _ _ _ hk)).1)
    (fun r => (TargetApprox.windowedBlock_bounds_and_variation hη hEtaBound hFourBetaLe (by linarith) (by positivity)
          (fun k => (hPhi _ _ _ _).1) (fun k hk => hPhiBound _ _ _ _ hk)).2.1)
    (fun r => (TargetApprox.windowedBlock_bounds_and_variation hη hEtaBound hFourBetaLe (by linarith) (by positivity)
          (fun k => (hPhi _ _ _ _).1) (fun k hk => hPhiBound _ _ _ _ hk)).2.2.1)
    (fun r => (TargetApprox.windowedBlock_bounds_and_variation hη hEtaBound hFourBetaLe (by linarith) (by positivity)
          (fun k => (hPhi _ _ _ _).1) (fun k hk => hPhiBound _ _ _ _ hk)).2.2.2.2.1)
    (fun r => (TargetApprox.windowedBlock_bounds_and_variation hη hEtaBound hFourBetaLe (by linarith) (by positivity)
          (fun k => (hPhi _ _ _ _).1) (fun k hk => hPhiBound _ _ _ _ hk)).2.2.2.2.2.1)
    (fun r => (TargetApprox.windowedBlock_bounds_and_variation hη hEtaBound hFourBetaLe (by linarith) (by positivity)
          (fun k => (hPhi _ _ _ _).1) (fun k hk => hPhiBound _ _ _ _ hk)).2.2.2.2.2.2.1)
    (fun r hr => by
      have hRDeltaLeT : (r : ℝ) * Δ ≤ T := by
        have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
        nlinarith
      obtain ⟨-, -, -, -, -, hPhiEstimate, -, -⟩ := TargetApprox.binScale_and_profileSum_bounds (φ := φ) (c1 := c1) hη hEtaBound
        hBetaLeSixteenth hε hEpsBound hc1 hDeltaPos hu0 hFourLogLeT hPhi hPhiAux hRDeltaLeT τ
      have hEstimateAtRDelta := (TargetApprox.windowedBlock_bounds_and_variation hη hEtaBound hFourBetaLe (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (hPhi τ ⌊(r : ℝ) * Δ⌋₊ (TargetApprox.binScale ε T Δ r) k).1)
          (fun k hk => hPhiBound τ ⌊(r : ℝ) * Δ⌋₊ (TargetApprox.binScale ε T Δ r) k hk)).2.2.2.2.2.1
      have hI : 0 < ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, TargetApprox.binBlockFn φ η β ε T Δ τ r u :=
        lt_of_lt_of_le (by positivity) hEstimateAtRDelta
      show (TargetApprox.binCoeff φ η β ε T Δ γ ψ τ r) * _ = _
      unfold TargetApprox.binCoeff
      exact div_mul_cancel₀ _ hI.ne')
  have hStep := fun τ : G => TargetApprox.stepApprox_sub_target_bounds hψ (γ := γ) hu0 hDeltaPos (by linarith) hRT hTR τ
  have hTauEstimate := fun τ : G => TargetApprox.target_measurable_bounds_support_integral hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) hTPos.le τ
  refine ⟨T, hThresholdLeT, binApproximant φ η β ε T Δ γ ψ R,
    fun τ u => binApproximant φ η β ε T Δ γ ψ R τ u - TargetApprox.targetBinAvg γ ψ (2 * ε * T) T Δ R τ u,
    fun τ u => TargetApprox.targetBinAvg γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨h1, h2, h3, -⟩ := hKey τ
    exact ⟨h1, h2, h3⟩
  · intro τ u
    exact ((hKey τ).2.2.2.1 u).1
  · calc ∑ τ : G, ∫ u in (0 : ℝ)..T, binApproximant φ η β ε T Δ γ ψ R τ u ^ 2 ≤ ∑ τ : G, 512 * (2 * ε * T) :=
          Finset.sum_le_sum fun τ _ => (hKey τ).2.2.2.2.1
      _ = (Fintype.card G : ℝ) * (512 * (2 * ε * T)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1100 * ((Fintype.card G : ℝ) + 1) * (2 * ε * T) := by nlinarith
  · intro τ u
    ring
  · intro τ
    have hPointwiseBounds : ∀ u, 0 ≤ binApproximant φ η β ε T Δ γ ψ R τ u ∧ binApproximant φ η β ε T Δ γ ψ R τ u ≤ 16 :=
      fun u => (hKey τ).2.2.2.1 u
    have hKeyLeft := (hKey τ).1
    obtain ⟨hMeasurable4, hPb, -, -, -⟩ := hStep τ
    have htm := (hTauEstimate τ).1
    have hMeas8 : Measurable (fun u => binApproximant φ η β ε T Δ γ ψ R τ u - TargetApprox.targetBinAvg γ ψ (2 * ε * T) T Δ R τ u) := by
      have : (fun u => binApproximant φ η β ε T Δ γ ψ R τ u - TargetApprox.targetBinAvg γ ψ (2 * ε * T) T Δ R τ u) =
          fun u => binApproximant φ η β ε T Δ γ ψ R τ u - target γ ψ (2 * ε * T) T τ u -
            (TargetApprox.targetBinAvg γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u) := by
        funext u; ring
      rw [this]
      exact (hKeyLeft.sub htm).sub hMeasurable4
    constructor
    · refine TargetApprox.interval_integrable_of_measurable_abs_le hMeas8 (K := 22) (fun u => ?_) 0 T
      obtain ⟨hFirstLower, h1b⟩ := hPointwiseBounds u
      obtain ⟨hPbLower, h2b⟩ := abs_le.1 (hPb u)
      obtain ⟨h3a, hThirdUpper⟩ := (hTauEstimate τ).2.1 u
      have h4 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      rw [abs_le]
      constructor <;> linarith
    · exact TargetApprox.interval_integrable_of_measurable_abs_le hMeasurable4 hPb 0 T
  · intro τ t
    obtain ⟨-, -, -, -, -, hKeyAux2, hKeyFinal⟩ := hKey τ
    have hAuxTermNonneg : 0 ≤ logScaleBound (2 * ε * T) T := by linarith
    have hC : (128 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Fintype.card G := by positivity
      nlinarith
    have hmM : 0 ≤ (m : ℝ) * logScaleBound (2 * ε * T) T := by positivity
    constructor
    · refine (hKeyAux2 t).trans ?_
      rw [← hMEq]
      have := mul_le_mul_of_nonneg_right hC (mul_nonneg hmM hBeta.le)
      nlinarith
    · intro ht
      refine (hKeyFinal t ht).trans ?_
      rw [← hMEq]
      have hC' : (208 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
        have : (0 : ℝ) ≤ Fintype.card G := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right hC' hmM
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      nlinarith
  · intro τ t
    obtain ⟨hMeasurable4, hPb, hPi, hPProp2, hStepFinal⟩ := hStep τ
    have hγ : 0 ≤ |γ| := abs_nonneg γ
    have hM := hM1
    have hcard : (0 : ℝ) ≤ Fintype.card G := by positivity
    constructor
    · refine (TargetApprox.norm_fourierIntegral_le_l1 hTPos.le
        (TargetApprox.interval_integrable_of_measurable_abs_le hMeasurable4 hPb 0 T) t).trans ?_
      refine hPi.trans ?_
      rw [show 1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logScaleBound (2 * ε * T) T / (m : ℝ) =
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logScaleBound (2 * ε * T) T) by
        rw [hΔ]; ring]
      have h1 : 8 * (1 + |γ|) * Δ * (1 + logScaleBound (2 * ε * T) T) ≤
          16 * (1 + |γ|) * (Δ * logScaleBound (2 * ε * T) T) := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 8 * (1 + |γ|) * Δ by positivity)
        nlinarith
      have h2 : 16 * (1 + |γ|) * (Δ * logScaleBound (2 * ε * T) T) ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logScaleBound (2 * ε * T) T) := by
        have : 0 ≤ (1 + |γ|) * (Δ * logScaleBound (2 * ε * T) T) := by positivity
        nlinarith
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    · intro ht
      refine (TargetApprox.norm_fourierIntegral_le_bv_div hTPos.le hMeasurable4 hPProp2 (fun u _ => hPb u) ht).trans ?_
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      have h1 : 2 * (2 * 4 + (eVariationOn (fun u => TargetApprox.targetBinAvg γ ψ (2 * ε * T) T Δ R τ u -
          target γ ψ (2 * ε * T) T τ u) (Set.Icc 0 T)).toReal) ≤
          96 * (1 + |γ|) * logScaleBound (2 * ε * T) T := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 20 * (1 + |γ|) by positivity)
        nlinarith
      have h2 : 96 * (1 + |γ|) * logScaleBound (2 * ε * T) T ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logScaleBound (2 * ε * T) T := by
        have : 0 ≤ (1 + |γ|) * logScaleBound (2 * ε * T) T := by positivity
        nlinarith
      exact h1.trans h2
  · exact TargetApprox.assembledProfile_correlation_bound (m := m) hm hΔ hη hEtaBound hBetaBound hRT hψ hε hEpsBound hc1 hδ hu0 hFourLogLeT hPhi hPhiBound hPhiAux hQ
      (fun τ u => (hKey τ).2.2.2.1 u)

end ZetaTheory
