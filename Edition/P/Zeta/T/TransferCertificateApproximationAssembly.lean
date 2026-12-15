/- Reading edition
Proves real power-comparison helpers and combines main approximation and band-approximant
existence hypotheses to obtain arbitrary inverse-power controlled approximation bounds for
graded families under scaling, balance, and parameter inequalities.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
import P.Zeta.S.SaturatedEvalTangentDistance
import P.Zeta.P.ProfileShiftApproximation
import P.Zeta.S.SaturatedEvalNodeInterpolation
import P.Zeta.R.RampProfileTangentIdentity
import P.Zeta.P.ProjectiveNodeInterpolation
import P.Zeta.C.ControlledApproximationStability
import P.Zeta.F.FilteredShiftedRadiusMonotone
import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem pow_le_rpow_inv_of_pow_le {Θ T m : ℝ} {c k : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hm : 0 < m) (hk : (k : ℝ) * m ≤ c) :
    Θ ^ k ≤ T ^ (1 / m) := by
  have hThetaPos : 0 ≤ Θ := by linarith
  have h1 : Θ ^ ((k : ℝ) * m) ≤ T := by
    calc Θ ^ ((k : ℝ) * m) ≤ Θ ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hΘ hk
      _ = Θ ^ c := Real.rpow_natCast Θ c
      _ ≤ T := hT
  calc Θ ^ k = (Θ ^ ((k : ℝ) * m)) ^ (1 / m) := by
        rw [← Real.rpow_mul hThetaPos, mul_assoc, mul_one_div_cancel hm.ne', mul_one, Real.rpow_natCast]
    _ ≤ T ^ (1 / m) := Real.rpow_le_rpow (Real.rpow_nonneg hThetaPos _) h1 (one_div_pos.mpr hm).le

theorem rpow_neg_third_pow_le {T : ℝ} (hT : 1 ≤ T) {j : ℕ} (hj : j ≤ 7) :
    T ^ (-((1 / 3 : ℝ) ^ j)) ≤ T ^ (-(1 / 2187 : ℝ)) := by
  apply Real.rpow_le_rpow_of_exponent_le hT
  have h1 : (1 / 3 : ℝ) ^ 7 ≤ (1 / 3) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
  have hThirdPowSeven : (1 / 3 : ℝ) ^ 7 = 1 / 2187 := by norm_num
  rw [neg_le_neg_iff]
  linarith

theorem full2 (hTS : BlockIndex3.MainApproximation) (hRH2 : ZeroEstimates.BandApproximantExists) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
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
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hc₀⟩ := SaturationEstimates.saturatedEval_dist_tangent_bound hTS hRH2
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C, c₁, hCSpec, hCOneSpec⟩ := hc₀ ce hce (A + 1)
  refine ⟨C, c₁ + 3000 * (A + 10), ?_⟩
  intro w sc g hBalance hValid hValidAux hScaleOk hGPowLeLambda he Θ r hr1 hrn hRAux2 hΘ hThetaLeT hNormY hNormYAux hη ϖ i₀ hi₀ hVarpiAux hϖ f hFAux hf R hRLower
    hRLeGFourth q q' _ _ hqScaledLe hlq hLinearBound2 J J'
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hHundredLeT
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by norm_num) hHundredLeT
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hThetaPos : 0 < Θ := lt_of_lt_of_le (by norm_num) hΘ
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT.trans sc.threshold_le_half
  have hc1 : c₁ ≤ c₁ + 3000 * (A + 10) := by omega
  have hThetaSqLeTRpow : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine pow_le_rpow_inv_of_pow_le (m := 1000) hOneLeTheta hThetaLeT (by norm_num) ?_
    have : ((2 * 1000 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * 1000 ≤ c₁ + 3000 * (A + 10) by omega)
    push_cast at this ⊢
    linarith only [this]
  have hHundredThetaLeThetaSq : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hΘ hThetaPos.le
  have hu : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := by
    have h := pow_le_rpow_inv_of_pow_le (m := 2187) (k := A + 5) hOneLeTheta hThetaLeT (by norm_num) (by
      have : (((A + 5) * 2187 : ℕ) : ℝ) ≤ ((c₁ + 3000 * (A + 10) : ℕ) : ℝ) := by
        exact_mod_cast (show (A + 5) * 2187 ≤ c₁ + 3000 * (A + 10) by omega)
      push_cast at this ⊢
      linarith only [this])
    rw [Real.rpow_neg hTPos.le, ← mul_inv, ← pow_add]
    exact inv_anti₀ (pow_pos hThetaPos _) h
  have hLowDigitSumBound : ∀ j ≤ 7, PrimePowerApproximation.lowDigitSum sc j ≤ sc.T ^ (-(1 / 2187 : ℝ)) := fun j hj => rpow_neg_third_pow_le hOneLeT hj
  have hx0 : 0 ≤ (Θ ^ A)⁻¹ := inv_nonneg.2 (pow_nonneg hThetaPos.le _)
  have hx1 : (Θ ^ A)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeTheta)
  have h5 : (Θ ^ 5)⁻¹ ≤ 1 / 10 ^ 10 := by
    rw [one_div]
    refine inv_anti₀ (by norm_num) ?_
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
  have hu' : sc.T ^ (-(1 / 2187 : ℝ)) ≤ (Θ ^ A)⁻¹ / 10 ^ 10 := by
    calc _ ≤ (Θ ^ A)⁻¹ * (Θ ^ 5)⁻¹ := hu
      _ ≤ (Θ ^ A)⁻¹ * (1 / 10 ^ 10) := mul_le_mul_of_nonneg_left h5 hx0
      _ = (Θ ^ A)⁻¹ / 10 ^ 10 := by ring
  have hxA : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast]
  have hThetaInvSucc : Θ ^ (-((A + 1 : ℕ) : ℝ)) ≤ (Θ ^ A)⁻¹ / 100 := by
    rw [Real.rpow_neg hThetaPos.le, Real.rpow_natCast, pow_succ, mul_inv]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hΘ
    calc (Θ ^ A)⁻¹ * Θ⁻¹ ≤ (Θ ^ A)⁻¹ * (1 / 100) := mul_le_mul_of_nonneg_left this hx0
      _ = (Θ ^ A)⁻¹ / 100 := by ring
  have hW' := hValid
  obtain ⟨_, hExpLeT, hTPowLeBeta, hBetaLeLo, _, _, _, _⟩ := hW'
  have hBetaPos : 0 < g.β := g.betaPos
  have hβ : sc.T ^ 2 ≤ g.β := (pow_le_pow_right₀ hOneLeT (by omega)).trans hTPowLeBeta
  have hHundredTLeSq : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hHundredLeT hTPos.le
  have hBetaScale : g.β ≤ g.β * sc.T := le_mul_of_one_le_right hBetaPos.le hOneLeT
  have hTenLeBetaT : 10 ≤ g.β * sc.T := by linarith only [hBetaScale, hβ, hHundredTLeSq, hHundredLeT]
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by linarith only [hTenLeBetaT]
  have hBetaTLePow : g.β * sc.T ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := le_self_pow₀ hOneLeBetaT (by omega)
  have hSevenLeLo : (7 : ℝ) ≤ sc.lo := by linarith only [hBetaLeLo, hBetaTLePow, hTenLeBetaT]
  have hI0LeK : i₀ ≤ g.K := by omega
  have hOneLeExpIndexEta : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.etaPos.le)
  have hExpLeT2 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hI0LeK) g.etaPos.le)) hExpLeT
  have hBetaLeMulExp : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right hBetaPos.le hOneLeExpIndexEta
  have hMulExpLeBetaT : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hExpLeT2 hBetaPos.le
  have hTLeVarpi : sc.T ≤ (ϖ : ℝ) := by rw [hϖ]; linarith only [hBetaLeMulExp, hβ, hHundredTLeSq, hHundredLeT]
  have hVarpiLeG : (ϖ : ℝ) ≤ sc.G := by rw [hϖ]; linarith only [hMulExpLeBetaT, hBetaTLePow, hValidAux, hOneLeBetaT]
  have hVarpiPos3 : (0 : ℝ) < ϖ := by linarith only [hTLeVarpi, hTPos]
  have hVarpiPosNat : 0 < ϖ := by exact_mod_cast hVarpiPos3
  have hGSqLeDiv : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ hVarpiPos3, mul_comm]; exact hRLower
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeQAux : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hLogQPrimeNonneg : 0 ≤ Real.log q' := Real.log_nonneg hOneLeQAux
  have hLogQBound : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, hLogQPrimeNonneg]
  have hLogQPrimeBound : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith only [hlq, hLogQNonneg]
  have hQLower : (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 ≤ (q : ℝ) := by
    calc (3 : ℝ) ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 10 = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ (q : ℝ) := hqScaledLe
  have hTauQPrime : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have hC : (1 : ℝ) ≤ (C : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hCSpec)
    have h2 : 10 * sc.T * g.β ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
      have : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := pow_le_pow_right₀ hOneLeBetaT (by omega)
      have hTenBetaTLeSq : 10 * (g.β * sc.T) ≤ (g.β * sc.T) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hTenLeBetaT (by linarith only [hOneLeBetaT])
      linarith only [hTenBetaTLeSq, this]
    have h3 : 10 * sc.Y ^ sc.n * sc.T * g.β ≤ q' := by
      rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
      · have a1 := mul_le_mul_of_nonneg_left h2 hY
        have a2 : sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) ≤
            (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ (c₁ + 3000 * (A + 10)) := by
          rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg hY (pow_nonneg (by linarith) _)) hC
        linarith only [a1, a2, hLinearBound2]
      · linarith only [mul_neg_of_neg_of_pos hY (mul_pos hTPos hBetaPos), hOneLeQAux]
    have hBetaNe : g.β ≠ 0 := hBetaPos.ne'
    calc 10 * sc.Y ^ sc.n * sc.T = g.β⁻¹ * (10 * sc.Y ^ sc.n * sc.T * g.β) := by
          rw [inv_mul_eq_div, mul_div_assoc, div_self hBetaNe, mul_one]
      _ ≤ g.β⁻¹ * q' := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hBetaPos.le)
      _ ≤ sc.τ * q' := mul_le_mul_of_nonneg_right hBalance.1.2 (by linarith only [hOneLeQAux])
  set tPow := sc.T ^ (1 / 1000 : ℝ)
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ tPow := by
    rw [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]; push_cast; linarith only [hThetaSqLeTRpow, hHundredThetaLeThetaSq, hΘ, hRAux2]
  have hThreeLe : ((3 : ℕ) : ℝ) ≤ tPow := by rw [Nat.cast_ofNat]; linarith only [hThetaSqLeTRpow, hHundredThetaLeThetaSq, hΘ]
  have hc3 : ∀ i : Fin 3, (nodeWeight (nodeChoices i) : ℝ) + r + (rootNodeWeight 0 (nodeChoices i) : ℝ) ≤ tPow := by
    intro i; fin_cases i <;> simp [nodeChoices, nodeWeight, rootNodeWeight] <;> linarith only [hThetaSqLeTRpow, hHundredThetaLeThetaSq, hΘ, hRAux2]
  have hEntriesBound : ∀ (i : Fin 3) (u : ℤ), nodeChoices i = some u → |u| ≤ 2 := by
    intro i u h; fin_cases i <;> simp [nodeChoices] at h <;> subst h <;> norm_num
  have hBaseConfig : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  have hTripleBounds : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith only [hThetaSqLeTRpow, hHundredThetaLeThetaSq, hΘ]
    · simp <;> linarith only [hThetaSqLeTRpow, hHundredThetaLeThetaSq, hΘ]
    · simp <;> linarith only [hThetaSqLeTRpow, hHundredThetaLeThetaSq, hΘ]
  have hGPowLeLam : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ hOneLeG (by omega)) hGPowLeLambda
  have hFieldAt := fun i : Fin 3 => ZetaTheory.SieveParams.FilteredShiftedMono.filteredShifted_mono_radius
    (GradedFlag.pushed_family_witt_filtered (Q := fun _ : Unit × Fin (r + 1) => q) (Q' := fun _ : Unit × Fin (r + 1) => q')
      (g := fun _ => bandIndicatorProfile2 g f) hScaleOk (nodeChoices i) (hEntriesBound i) (rootNodeWeight 0 (nodeChoices i)) (nodeWeight (nodeChoices i)) (hc3 i)
      (fun _ => J) (fun _ => hTauQPrime) (fun _ => hlq) hcard) hGSqLeDiv
  have hTenThirdsLe : ((10 * r / 3 : ℝ≥0) : ℝ) ≤ tPow := by push_cast; linarith only [hThetaSqLeTRpow, hHundredThetaLeThetaSq, hΘ, hRAux2]
  have hDigitFiveSmall : PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 / 100 := by linarith only [hLowDigitSumBound 5 (by norm_num), hu', hx1]
  have hMain := hCOneSpec w sc g hBalance (ZeroEstimates.WideScale.wide_scale_parameters_antitone hValid hc1)
    ((pow_le_pow_right₀ hOneLeBetaT hc1).trans hValidAux) hScaleOk ((pow_le_pow_right₀ hOneLeG hc1).trans hGPowLeLambda) he Θ r hr1 hrn hRAux2 hΘ
    ((pow_le_pow_right₀ hOneLeTheta hc1).trans hThetaLeT) hNormY hNormYAux hη ϖ i₀ hi₀ hVarpiAux hϖ f hFAux hf
  have hKeyBound := GradedFlag.interpolated_family_combined (Φ := Unit) (r := r) hScaleOk three_injective (by norm_num) hThreeLe hBaseConfig hTripleBounds ϖ hTLeVarpi hVarpiLeG R
    hRLeGFourth hGPowLeLam nodeChoices hEntriesBound (fun i => nodeWeight (nodeChoices i)) (fun i => rootNodeWeight 0 (nodeChoices i)) hc3
    (g := fun _ _ => bandIndicatorProfile2 g f) (fun _ _ => J.toBoundedStep) (fun _ _ => J.le_one) hcard (Q := fun _ _ => q)
    (fun _ _ => hLogQBound) (fun _ _ => J) q' (fun _ _ => hQLower) hTauQPrime hDigitFiveSmall hFieldAt (10 * r / 3 : ℝ≥0) hTenThirdsLe
    (a' := fun α => shiftedRampProfile g f r α.2) (fun α => (J' α.2).toBoundedStep) (fun α => (J' α.2).le_one) (fun α => J' α.2)
    (3⁻¹ * Θ ^ (-((A + 1 : ℕ) : ℝ))) (by
      refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hMain (by linarith only [hThetaInvSucc, hx1]) fun P hP h E hE => ?_
      have h7 : 7 ≤ (P : ℕ) := by
        have : (7 : ℝ) ≤ (P : ℕ) := hSevenLeLo.trans (sc.bounded2 P hP).1
        exact_mod_cast this
      have hd := h E hE
      rw [SaturationEstimates.saturatedEval_eq_node_interp g f hFAux r 0 hVarpiPosNat P h7 hE, ← SaturationEstimates.nodeFrameSum_scaled_eq (w := w) g f hr1 hFAux P hE] at hd
      have e1 : ∀ z : (w.core P).W'.M.F, (10 * r : ℝ≥0) • z = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • z) := by
        intro z; rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
      have hThreeCast : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
      rw [e1, MetricCone.dist_smul_smul, hThreeCast] at hd
      refine le_of_mul_le_mul_left ?_ (by norm_num : (0 : ℝ) < 3)
      exact hd.trans (le_of_eq (by ring)))
  intro X hX
  have h1 := TransferCertificate.ControlledApprox.smul 3 hKeyBound X hX
  have e2 : ((StructuralData.smul (10 * r : ℝ≥0) (StructuralData.stack fun α : Unit × Fin (r + 1) => (J' α.2).toRationalApproximantFamily.toStructuralData)).Y X) =
      (StructuralData.smul 3 (StructuralData.smul (10 * r / 3 : ℝ≥0) (StructuralData.stack fun α : Unit × Fin (r + 1) => (J' α.2).toRationalApproximantFamily.toStructuralData))).Y X := by
    show (10 * r : ℝ≥0) • _ = (3 : ℝ≥0) • ((10 * r / 3 : ℝ≥0) • _)
    rw [smul_smul]; congr 1; exact NNReal.eq (by push_cast; ring)
  rw [e2]
  refine h1.trans ?_
  have hThreeCast : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [hxA, hThreeCast]
  linarith only [hThetaInvSucc, hLowDigitSumBound 7 le_rfl, hLowDigitSumBound 5 (by norm_num), hu', hx0]

theorem exists_threshold_scaled_stack_approx (hTS : BlockIndex3.MainApproximation) (hRH2 : ZeroEstimates.BandApproximantExists) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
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
        (Θ ^ (-(A : ℝ))) :=
  SaturationEstimates.saturated_profile_shift_approx hTS hRH2 (full2 hTS hRH2)

end ZetaTheory.Full2
