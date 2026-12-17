/- Reading edition
Shows casting a vanishing weights family along a profile equality keeps its structural
data, and assembles hypotheses so the 5r cut-out of the single node family is approximated
by an r-scaled stack of linear decay profile approximants, with error a negative power of
Theta. Warning: `BlockIndex3`, `ScaleConditions2`, `SaturationEstimates` and
`bandIndicatorProfile2` are shared names, `threshold_le_half` states a lower bound, and
plain names `hUSub3` and `hThetaLeT` state the wrong bound.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.ParameterMonotonicity
public import P.Zeta.S.ScalingCommutesWithProjections
public import P.Zeta.R.RampProfileStructuralLemmas
public import P.Zeta.P.ProfileHalvingApproximation
public import P.Zeta.T.ThetaPowerErrorAbsorption
public import P.Zeta.S.StackedEnergyEstimates
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.B.BandApproximantsToVanishingWeights

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.SaturationEstimates
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

theorem cast_family_eq {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.VanishingWeights sc q a) : (cast (congrArg (fun c => w.VanishingWeights sc q c) h) J).toRationalApproximantFamily.toStructuralData = J.toRationalApproximantFamily.toStructuralData := by
  subst h
  rfl

theorem saturated_profile_shift_approx (hTS : BlockIndex3.MainApproximation) (hRH2 : ZeroEstimates.BandApproximantExists) (hExistsConst : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.VanishingWeights sc q (bandIndicatorProfile2 g f)) (J' : ∀ l : Fin (r + 1), w.VanishingWeights sc q' (shiftedRampProfile g f r l)),
      TransferCertificate.ControlledApprox (singleWeightNodeFamily r 0 J q' ϖ R)
        (StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun α : Unit × Fin (r + 1) => (J' α.2).toRationalApproximantFamily.toStructuralData))
        (Θ ^ (-(A : ℝ)))) :
    ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g →
    GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → PrimePowerApproximation.isAdmissible2 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.VanishingWeights sc q (bandIndicatorProfile2 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.VanishingWeights sc q' (linearDecayProfile g U r l)),
      TransferCertificate.ControlledApprox (TransferCertificate.cutOutInWeight (5 * r : ℝ≥0) (singleWeightNodeFamily r 0 J q' ϖ R))
        (StructuralData.smul (r : ℝ≥0) (StructuralData.stack fun α : Unit × Fin (r + 1) => (J' α.2).toRationalApproximantFamily.toStructuralData))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨baseThreshold, hF⟩ := hExistsConst
  obtain ⟨hBalanced, hR⟩ := RampProfileFacts.halving_profile_approx hRH2
  refine ⟨max (max baseThreshold hBalanced) 2, ?_⟩
  intro ce hce A
  obtain ⟨C₁, c₁, h1⟩ := hF ce (by omega) (A + 1)
  obtain ⟨cR, hREstimate⟩ := hR ce (by omega)
  obtain ⟨cF, hFEstimate⟩ := WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hRH2 ce
  obtain ⟨cE, hE⟩ := RampProfileFacts.error_terms_le_theta_pow A
  refine ⟨max C₁ 1, max (max (max c₁ cR) (max cF cE)) 11, ?_⟩
  intro w sc g hApply hScaleAux hG hScaleOk hGPowLeLambda he Θ r hr1 hrn hRLeTheta hΘ hThetaLeT hNormY hLogBetaTLe hη ϖ i₀ hi₀ hK hϖ U n' hRLeNPrime hUSub3 hU
    R hR1 hRLeGPowFour q q' _ _ hQPrimePowTwo hqScaledLe hLogSumLe hq' J J'
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT.trans sc.threshold_le_half
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hTLeBeta : sc.T ≤ g.β := le_trans (le_self_pow₀ hOneLeT (by omega)) hScaleAux.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hY : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [RampProfileFacts.seven_le_scale_y sc]) _
  have hPowBoundForK : ∀ k, k ≤ max (max (max c₁ cR) (max cF cE)) 11 →
      (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ max (max (max c₁ cR) (max cF cE)) 11 :=
    fun k hk => pow_le_pow_right₀ hOneLeBetaMulT hk
  have hOneLeMaxPowR : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast le_max_right C₁ 1)
  have hScaledPowLeQPrime : ∀ k, k ≤ max (max (max c₁ cR) (max cF cE)) 11 → sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q' := by
    intro k hk
    have hScaledPowLeMaxPow : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤
        sc.Y ^ sc.n * (g.β * sc.T) ^ max (max (max c₁ cR) (max cF cE)) 11 :=
      mul_le_mul_of_nonneg_left (hPowBoundForK k hk) hY
    have h2' := le_mul_of_one_le_left
      (mul_nonneg hY (pow_nonneg (by linarith : (0 : ℝ) ≤ g.β * sc.T) (max (max (max c₁ cR) (max cF cE)) 11))) hOneLeMaxPowR
    rw [mul_assoc] at hq'
    linarith
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hThousandthPowLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hLogQPrimeLeT : Real.log q' ≤ sc.T := by linarith
  have hQLe10 : (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := r)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have hQPrimeMulTPowNonneg : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hTPos.le _)
    calc (q' : ℝ) * sc.T ^ 10 = (q' * sc.T ^ 10) * 1 := by ring
      _ ≤ (q' * sc.T ^ 10) * (3 ^ r * (r + 1)) := mul_le_mul_of_nonneg_left h3 hQPrimeMulTPowNonneg
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hqScaledLe
  have hf_le : ∀ i, (fun i => if i ∈ U then n' else 0) i ≤ sc.n := by
    intro i
    dsimp only
    split_ifs <;> omega
  have hSupport10 : ∀ i, (fun i => if i ∈ U then n' else 0) i ≠ 0 →
      i < g.K ∧ g.schemeTensor i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
    intro i hi
    dsimp only at hi
    by_cases h : i ∈ U
    · exact hU i h
    · simp [h] at hi
  have hst : ∀ l : ℕ, IsDecreasingProfile sc.n (shiftedRampProfile g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => RampProfileFacts.is_decreasing_profile_mono3 (RampProfileFacts.rampProfile_decreasing_indicator g U n' r l) hUSub3
  have hle : ∀ l : ℕ, ∀ j μ, shiftedRampProfile g (fun i => if i ∈ U then n' else 0) r l j μ ≤ 1 :=
    fun l => RampProfileFacts.rampProfile_le_one_all g _ hr1 l
  have hon : ∀ l : ℕ, g.IsBandConstant (shiftedRampProfile g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => RampProfileFacts.rampProfile_bandConstant g _ r l
  have hInvBetaLeTau : g.β⁻¹ ≤ sc.τ := hApply.1.2
  have hWideScaleF : GridParameters cF sc g sc.T := RampProfileFacts.wide_scale_parameters_antitone (by omega) hScaleAux
  have hBetaTPowCFLeG : (g.β * sc.T) ^ cF ≤ sc.G := (hPowBoundForK cF (by omega)).trans hG
  have hFamilyAtQPrime : ∀ l : Fin (r + 1), w.VanishingWeights sc q' (shiftedRampProfile g (fun i => if i ∈ U then n' else 0) r l) := fun l =>
    (hFEstimate w sc g hWideScaleF hBetaTPowCFLeG he hInvBetaLeTau _ q' (hst l) (hon l) (hle l) (hScaledPowLeQPrime cF (by omega)) hLogQPrimeLeT).some
  have hVanish10 : ∀ l : Fin (r + 1),
      w.VanishingWeights sc q' (fun j μ => shiftedRampProfile g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := fun l =>
    (hFEstimate w sc g hWideScaleF hBetaTPowCFLeG he hInvBetaLeTau _ q' (RampProfileFacts.is_decreasing_profile_tsub _ (hst l)) (RampProfileFacts.bandConstant_sub_const _ (hon l))
      (fun j μ => tsub_le_self.trans (hle l j μ)) (hScaledPowLeQPrime cF (by omega)) hLogQPrimeLeT).some
  have hi₀' : ⌈(C₁ : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    have hl : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
    have hC : (C₁ : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left C₁ 1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl) g.etaPos.le
  have hQLower4 : (C₁ : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c₁ ≤ q' := by
    have hC : (C₁ : ℝ) ^ r ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left C₁ 1) r
    have hb : 0 ≤ (g.β * sc.T) ^ c₁ := pow_nonneg (by linarith) _
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hY) (hPowBoundForK c₁ (by omega)) hb
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)).trans hq'
  have hA := h1 w sc g (RampProfileFacts.harmonicBalance_mono (by omega) hApply) (RampProfileFacts.wide_scale_parameters_antitone (by omega) hScaleAux)
    ((hPowBoundForK c₁ (by omega)).trans hG) hScaleOk ((pow_le_pow_right₀ hOneLeG (by omega)).trans hGPowLeLambda) he Θ r hr1 hrn hRLeTheta hΘ
    ((pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaLeT) hNormY hLogBetaTLe hη ϖ i₀ hi₀' hK hϖ
    (fun i => if i ∈ U then n' else 0) hf_le hSupport10 R hR1 hRLeGPowFour q q' hqScaledLe hLogSumLe hQLower4 J hFamilyAtQPrime
  have hControl6 := TransferCertificate.ControlledApprox.cutOutInWeight (5 * r : ℝ≥0) hA
  have hB := RampProfileFacts.approxShift_smul_commute (w := w) (10 * r : ℝ≥0) (1 / 2)
    (StructuralData.stack fun α : Unit × Fin (r + 1) => (hFamilyAtQPrime α.2).toRationalApproximantFamily.toStructuralData)
  rw [show (10 * r : ℝ≥0) * (1 / 2) = 5 * r by apply NNReal.eq; push_cast; ring] at hB
  have hScaleConditionsAtHalving : ScaleConditions2 hBalanced sc g := RampProfileFacts.harmonicBalance_mono (by omega) hApply
  have hWideScaleR : GridParameters cR sc g sc.T := RampProfileFacts.wide_scale_parameters_antitone (by omega) hScaleAux
  have hBetaTPowCRLeG : (g.β * sc.T) ^ cR ≤ sc.G := (hPowBoundForK cR (by omega)).trans hG
  have hTransferForLevels : ∀ l : Fin (r + 1),
      TransferCertificate.ControlledApprox (TransferCertificate.cutOutInWeight (1 / 2) (hFamilyAtQPrime l).toRationalApproximantFamily.toStructuralData) (hVanish10 l).toRationalApproximantFamily.toStructuralData (PrimePowerApproximation.lowDigitSum sc 4) := fun l =>
    hREstimate w sc g hScaleConditionsAtHalving hWideScaleR hBetaTPowCRLeG hScaleOk he _ n' hUSub3 (RampProfileFacts.rampProfile_decreasing_indicator g U n' r l) (hle l) (hon l) i₀ _
      (RampProfileFacts.window_le_K g hK) (RampProfileFacts.exp_window_le_two g sc.hundred_le_T) (RampProfileFacts.rampProfile_support_window g U n' r l i₀ ϖ hϖ hU)
      q q' hQPrimePowTwo hQLe10 hLogSumLe (hScaledPowLeQPrime cR (by omega)) (hFamilyAtQPrime l) (hVanish10 l)
  have hLowFourNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := Real.rpow_nonneg hTPos.le _
  have hC := StackedEnergy.stack_threshold_controlled_approx (θ := 1 / 2) hLowFourNonneg (fun α : Unit × Fin (r + 1) => hFamilyAtQPrime α.2)
    (fun α => hVanish10 α.2) (fun α => hTransferForLevels α.2)
  have hC' := TransferCertificate.ControlledApprox.smul (10 * r : ℝ≥0) hC
  have hLevelEqTenSmul : ∀ l : Fin (r + 1), linearDecayProfile g U r l =
      (10 : ℝ≥0) • (fun j μ => shiftedRampProfile g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := by
    intro l
    rw [RampProfileFacts.rampProfile_sub_half_eq g U hr1 hRLeNPrime l, smul_smul]
    norm_num
  have hD := StackedEnergy.controlledApprox_smul_stack (10 : ℝ≥0) (fun α : Unit × Fin (r + 1) => hVanish10 α.2)
    (fun α => cast (congrArg (fun b => w.VanishingWeights sc q' b) (hLevelEqTenSmul α.2)) (J' α.2))
  have hD' := TransferCertificate.ControlledApprox.smul (r : ℝ≥0) hD
  have hStack : (StructuralData.stack fun α : Unit × Fin (r + 1) =>
      (cast (congrArg (fun b => w.VanishingWeights sc q' b) (hLevelEqTenSmul α.2)) (J' α.2)).toRationalApproximantFamily.toStructuralData) =
      StructuralData.stack fun α : Unit × Fin (r + 1) => (J' α.2).toRationalApproximantFamily.toStructuralData := by
    congr 1
    funext α
    exact cast_family_eq (hLevelEqTenSmul α.2) (J' α.2)
  intro X hX
  have e1 := hControl6 X hX
  have e2 := hB X hX
  have hCAtX := hC' X hX
  have hDAtX := hD' X hX
  rw [hStack] at hDAtX
  have hd : (StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun α : Unit × Fin (r + 1) => (hVanish10 α.2).toRationalApproximantFamily.toStructuralData)).Y X =
      (StructuralData.smul (r : ℝ≥0) (StructuralData.smul 10 (StructuralData.stack fun α : Unit × Fin (r + 1) => (hVanish10 α.2).toRationalApproximantFamily.toStructuralData))).Y X := by
    show (10 * r : ℝ≥0) • _ = (r : ℝ≥0) • (10 : ℝ≥0) • _
    rw [smul_smul, mul_comm]
  rw [← hd] at hDAtX
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = ((r + 1 : ℕ) : ℝ) := by simp
  rw [hcard] at hCAtX hDAtX
  have hEEstimate := hE sc ce (by omega) he Θ r hRLeTheta hΘ ((pow_le_pow_right₀ hOneLeTheta (by omega)).trans hThetaLeT)
  have hDistTriangleFour := dist_triangle4 ((TransferCertificate.cutOutInWeight (5 * r : ℝ≥0) (singleWeightNodeFamily r 0 J q' ϖ R)).Y X)
    ((TransferCertificate.cutOutInWeight (5 * r : ℝ≥0) (StructuralData.smul (10 * r : ℝ≥0)
      (StructuralData.stack fun α : Unit × Fin (r + 1) => (hFamilyAtQPrime α.2).toRationalApproximantFamily.toStructuralData))).Y X)
    ((StructuralData.smul (10 * r : ℝ≥0) (TransferCertificate.cutOutInWeight (1 / 2)
      (StructuralData.stack fun α : Unit × Fin (r + 1) => (hFamilyAtQPrime α.2).toRationalApproximantFamily.toStructuralData))).Y X)
    ((StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun α : Unit × Fin (r + 1) => (hVanish10 α.2).toRationalApproximantFamily.toStructuralData)).Y X)
  have hDistTriangle := dist_triangle ((TransferCertificate.cutOutInWeight (5 * r : ℝ≥0) (singleWeightNodeFamily r 0 J q' ϖ R)).Y X)
    ((StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun α : Unit × Fin (r + 1) => (hVanish10 α.2).toRationalApproximantFamily.toStructuralData)).Y X)
    ((StructuralData.smul (r : ℝ≥0) (StructuralData.stack fun α : Unit × Fin (r + 1) => (J' α.2).toRationalApproximantFamily.toStructuralData)).Y X)
  linarith

end ZetaTheory.Full2.SaturationEstimates
