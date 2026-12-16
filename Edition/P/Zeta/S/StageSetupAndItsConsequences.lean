/- Reading edition
Packages the standing hypotheses of one approximation stage as a structure and derives the
scale largeness, tower sandwich, frame existence and regime conditions it implies.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.B.BoundedStepLogarithmicBands
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

structure StageSetup (ce c : ℕ) (Θ B x : ℝ) (sc : InfiniteDepthScaling) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ)
    (P : τ → WeightSystem) (E : τ → ℕ) (U : ℝ) : Prop where
  scale9 : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h
  n_eq : sc.n = n
  step : BandScaleBounds c Θ sc h η M
  nonempty : Nonempty τ
  card_le : (Fintype.card τ : ℝ) ≤ 2 * Θ
  alphaSizeBound : Θ ^ 25 ≤ N
  hNLeTwoTheta : (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  mLeN : (m : ℝ) ≤ n
  hPWithinBounds : ∀ α, (P α).withinBounds m 0 (topScaleIndex η)
  E_le_of_singletons : ∀ α, E α ≤ e
  hProductLeTwoPowE : ∀ α, sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ E α
  hELogTwoLeTheta : e * Real.log 2 ≤ Θ
  etaLeInvLogCube : η ≤ (e * Real.log 2) ^ (-3 : ℝ)
  logScaleLeN : c * Real.log (h * sc.T) ≤ n
  hULower8 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U

namespace SetupAux

theorem seven_le_Y_and_one_le_log_Y (sc : InfiniteDepthScaling) : (7 : ℝ) ≤ sc.Y ∧ 1 ≤ Real.log sc.Y := by
  have hY : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra hNonzero
      rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
      have h1 := sc.ω.weightSum3
      rw [hNonzero, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.primeGe P₀ hP₀
    exact h7.trans (sc.bounded2 P₀ hP₀).2
  refine ⟨hY, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem exists_two_pow_between_self_and_twice {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ j < X := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

theorem initial_grid_parameter_bounds {h η Θ : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (hΘ : 100 ≤ Θ) (hImage2 : η⁻¹ ≤ Θ) :
    (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)).β = h ∧
      ((GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)).K : ℝ) ≤ Θ ∧
      Real.exp ((GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)).K * (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)).η)
        ≤ 2 := by
  set g := GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hLogOnePointEightPos : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have hLogOnePointEightLe : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hIndexSubZeroNonneg : (0 : ℤ) ≤ topScaleIndex η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg hLogOnePointEightPos.le hη.le)
  have hKIntEq : ((g.K : ℕ) : ℤ) = topScaleIndex η := by
    show (((topScaleIndex η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg hIndexSubZeroNonneg, sub_zero]
  have hKRealEq : (g.K : ℝ) = ((topScaleIndex η : ℤ) : ℝ) := by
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
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul hLogOnePointEightLe hImage2 (inv_nonneg.2 hη.le) (by norm_num)
    linarith
  have hExpFiftiethLeTenNinths : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  refine ⟨hβ, hKLeTheta, ?_⟩
  show Real.exp ((g.K : ℝ) * η) ≤ 2
  have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 hKMulEtaLeLogAddEta
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
  have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 eta_le_one_div_fifty
  linarith

theorem prime_power_scale_of_bounds {ce c : ℕ} {Θ B x : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → WeightSystem} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : StageSetup ce c Θ B x sc h η n m τ M N e P E U) : PrimePowerApproximation.isAdmissible2 sc := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneLeTheta8 : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowCLeT : Θ ^ c ≤ sc.T := H.step.pow_le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
    rw [h1]
    have h2 : ((10 : ℝ) ^ 2) ^ 2500 ≤ Θ ^ 2500 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
    exact h2.trans ((pow_le_pow_right₀ hOneLeTheta8 hc).trans hThetaPowCLeT)
  · have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta8 (by omega)).trans hThetaPowCLeT
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact H.step.hSymm.trans h2
  · rw [H.scale9.eEq, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hce)

theorem mid {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → WeightSystem} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (hce : c₀ ≤ ce)
    (hc : 2 * c₀ + 3000 ≤ c) (H : StageSetup ce c Θ B x sc h η n m τ M N e P E U) :
    ZetaTheory.TowerSandwichBounds c₀ sc (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)) (2 * Θ) (e * Real.log 2) := by
  have hcc : c₀ ≤ c := by omega
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have hOneLeTheta8 : (1 : ℝ) ≤ Θ := by linarith
  have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneLeTheta8 (by omega)) H.step.pow_le
  have hHLe2 : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT5).trans H.scale9.hPowLeH
  have hOneLeHT5 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  obtain ⟨hβ, hKLeTheta, hGridEstimate⟩ := initial_grid_parameter_bounds hh hη eta_le_one_div_fifty hΘ H.step.eta
  set g := GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η) with hg
  have hInvTPowCLeInvTPowCZero : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hcc)
  have hGridParams : ScaleConditions2 c₀ sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, hKLeTheta.trans hThetaLeT, hGridEstimate.trans (by linarith [sc.hundred_le_T]), ?_, ?_, ?_, H.scale9.lowerBound4,
      fun Q hQ => ⟨(H.scale9.thin Q hQ).1, (H.scale9.thin Q hQ).2.trans ?_⟩, H.scale9.tauLe⟩
    · rw [H.scale9.eEq]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hce)
    · rw [hβ]
      exact H.scale9.hLowScale
    · rw [hβ]
      exact (pow_le_pow_right₀ hOneLeT5 hcc).trans H.scale9.hPowLeH
    · rw [hβ]
      exact (pow_le_pow_right₀ hOneLeHT5 hcc).trans H.scale9.lamLower
    · rw [hβ]
      exact (pow_le_pow_right₀ hOneLeHT5 hcc).trans H.scale9.lambdaLe
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨hYLower5, hYBound2⟩ := seven_le_Y_and_one_le_log_Y sc
  have hYPos : 0 < sc.Y := by linarith
  have hOneLeLogHT : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : (100 : ℝ) ≤ h * sc.T := by nlinarith [sc.hundred_le_T]
    linarith
  obtain ⟨α₀⟩ := H.nonempty
  have hz : 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := H.hProductLeTwoPowE α₀
    have h2 : (2 : ℝ) ^ E α₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (H.E_le_of_singletons α₀)
    have h3 := Real.log_le_log (mul_pos (pow_pos hYPos _) (pow_pos (by linarith) _)) (h1.trans h2)
    rw [Real.log_mul (pow_pos hYPos _).ne' (pow_pos (by linarith) _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3
    linarith
  have hHundredLeCMulLogHT : (100 : ℝ) ≤ c * Real.log (h * sc.T) := by
    have : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by omega)
    nlinarith
  have hNRealNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hNLeNMulLogY : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  have hTwoThetaLeThetaSq : 2 * Θ ≤ Θ ^ 2 := by nlinarith
  refine ⟨hGridParams, by nlinarith, H.hELogTwoLeTheta.trans (by linarith), ?_, by nlinarith, by nlinarith, by linarith, hGridEstimate,
    ?_, ?_⟩
  · calc (2 * Θ) ^ c₀ ≤ (Θ ^ 2) ^ c₀ := pow_le_pow_left₀ (by linarith) hTwoThetaLeThetaSq c₀
      _ = Θ ^ (2 * c₀) := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneLeTheta8 (by omega)
      _ ≤ sc.T := H.step.pow_le
  · show η ≤ ((e * Real.log 2) ^ 3)⁻¹
    have h1 := H.etaLeInvLogCube
    have hEMulLogTwoNonneg : (0 : ℝ) ≤ e * Real.log 2 := by nlinarith
    rwa [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hEMulLogTwoNonneg, Real.rpow_natCast] at h1
  · rw [hβ]
    exact (pow_le_pow_right₀ hOneLeHT5 hcc).trans H.scale9.scaleCondition

theorem exists_frame_of_stageSetup {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → WeightSystem} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50)
    (hc : 2 * c₀ + 3000 ≤ c) (H : StageSetup ce c Θ B x sc h η n m τ M N e P E U) :
    ∃ Ω : τ → ℕ, ZetaTheory.Frame c₀ sc (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)) (2 * Θ) (e * Real.log 2) N
      (fun α => (P α).toBoundedStep h η) (fun α => 2 ^ E α) Ω := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have hHLe2 : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT5).trans H.scale9.hPowLeH
  have hOneLeHT5 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hTLeHT : sc.T ≤ h * sc.T := by nlinarith
  obtain ⟨hYLower5, -⟩ := seven_le_Y_and_one_le_log_Y sc
  have hOneLeY : (1 : ℝ) ≤ sc.Y := by linarith
  have hβ : (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)).β = h := (initial_grid_parameter_bounds hh hη eta_le_one_div_fifty hΘ H.step.eta).1
  have hq : ∀ α, sc.Y ^ sc.n * (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ E α := by
    intro α
    have h1 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hOneLeY (by omega)
    have h2 : (h * sc.T) ^ c₀ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT5 (by omega)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (H.hProductLeTwoPowE α)
  have hHTPowCLeTwoPowE : ∀ α, (h * sc.T) ^ c ≤ (2 : ℝ) ^ E α := fun α =>
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hOneLeY)).trans (H.hProductLeTwoPowE α)
  have htwo : 2 * sc.T ^ c₀ ≤ (h * sc.T) ^ c := by
    have h0 : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc 2 * sc.T ^ c₀ ≤ sc.T * sc.T ^ c₀ := by nlinarith [sc.hundred_le_T]
      _ = sc.T ^ (c₀ + 1) := by ring
      _ ≤ (h * sc.T) ^ (c₀ + 1) := pow_le_pow_left₀ (by linarith) hTLeHT _
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT5 (by omega)
  obtain ⟨k, hOneLeK, hTwoPowKBound⟩ := exists_two_pow_between_self_and_twice (one_le_pow₀ hOneLeT5 : (1 : ℝ) ≤ sc.T ^ c₀)
  have hKLeE : ∀ α, k ≤ E α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((hTwoPowKBound.trans htwo).trans (hHTPowCLeTwoPowE α))
  have hsplit : ∀ α, ((2 ^ E α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (E α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (hKLeE α)]
  refine ⟨fun α => 2 ^ (E α - k), H.card_le, ?_, ?_,
    fun α => (GridBandApproximation.bounded_step_band_properties (P α) (H.hPWithinBounds α) hh hη eta_le_one_div_fifty).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · have hTwoPowTwentyLeThetaFifth : (2 : ℝ) ^ 20 ≤ Θ ^ 5 :=
      calc (2 : ℝ) ^ 20 = 16 ^ 5 := by norm_num
        _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (2 * Θ) ^ 20 = 2 ^ 20 * Θ ^ 20 := mul_pow _ _ _
      _ ≤ Θ ^ 5 * Θ ^ 20 := mul_le_mul_of_nonneg_right hTwoPowTwentyLeThetaFifth (by positivity)
      _ = Θ ^ 25 := by ring
      _ ≤ N := H.alphaSizeBound
  · exact H.hNLeTwoTheta.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num))
  · rw [hβ]
    push_cast
    exact hq α
  · push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.E_le_of_singletons α) (Real.log_nonneg (by norm_num))
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hOneLeK (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hTwoPowKBound (by positivity)

theorem scaled_square_parameters_of_bounds {ce c : ℕ} {Θ B x : ℝ} {sc : InfiniteDepthScaling} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → WeightSystem} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : StageSetup ce c Θ B x sc h η n m τ M N e P E U) : ApproxRegime ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hHLe2 : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT5).trans H.scale9.hPowLeH
  have hOneLeHT5 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have hTLeHT : sc.T ≤ h * sc.T := by nlinarith
  have hTFourthLeH : sc.T ^ 4 ≤ h := (pow_le_pow_right₀ hOneLeT5 (by omega)).trans H.scale9.hPowLeH
  have hTenPowNineLeT : (10 : ℝ) ^ 9 ≤ sc.T :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 9 ≤ 5000)).trans (prime_power_scale_of_bounds hce hc H).1
  refine ⟨?_, hTenPowNineLeT, ?_, ?_, le_rfl, (div_le_one (by linarith)).2 hOneLeT5, ⟨sc.ω, ?_⟩⟩
  · have : (100 : ℝ) ≤ h * sc.T := by linarith [sc.hundred_le_T]
    nlinarith
  · nlinarith
  · calc sc.T ^ 8 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
      _ = (sc.T ^ 4 * sc.T) ^ 2 := by ring
      _ ≤ (h * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hTFourthLeH (by linarith)) 2
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ hOneLeHT5 (by omega)).trans H.scale9.lambdaLe

end SetupAux

theorem stage_setup_consequences : ∀ c₀ : ℕ, ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → WeightSystem)
      (E : τ → ℕ) (U : ℝ) (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50),
    StageSetup ce c Θ B x sc h η n m τ M N e P E U →
    PrimePowerApproximation.isAdmissible2 sc ∧ ZetaTheory.TowerSandwichBounds c₀ sc (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)) (2 * Θ) (e * Real.log 2) ∧
      (∃ Ω : τ → ℕ, ZetaTheory.Frame c₀ sc (GridBandApproximation.shiftedGrid hh hη eta_le_one_div_fifty 0 (topScaleIndex η)) (2 * Θ) (e * Real.log 2) N
        (fun α => (P α).toBoundedStep h η) (fun α => 2 ^ E α) Ω) ∧
      ApproxRegime ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  intro c₀
  refine ⟨c₀ + 20, fun ce hce => ⟨2 * c₀ + 3000, fun c hc => ?_⟩⟩
  intro Θ B x _ sc h η n m τ _ M N e P E U hh hη eta_le_one_div_fifty H
  exact ⟨SetupAux.prime_power_scale_of_bounds (by omega) (by omega) H, SetupAux.mid hh hη eta_le_one_div_fifty (by omega) hc H,
    SetupAux.exists_frame_of_stageSetup hh hη eta_le_one_div_fifty hc H, SetupAux.scaled_square_parameters_of_bounds (by omega) (by omega) H⟩

end ZetaTheory.DefectVanishesOn.StageAssembly
