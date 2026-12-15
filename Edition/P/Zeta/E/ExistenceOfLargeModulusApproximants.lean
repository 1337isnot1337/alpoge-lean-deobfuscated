/- Reading edition
Constructs a nonzero modulus Q between W·T¹⁰ and exp(T^(1/1000)) admitting band
approximants for every indexed extended-weight step profile under admissible local data.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.U.UnselectedFactorWittBound
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.R.RestrictionDomination
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.S.StackedModulusChange
public import P.Zeta.N.NormBoundsForRestrictedFamilies
public import P.Zeta.E.ExtendedWeightProfileAndSpanBounds
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.AuxiliaryWitnesses.LargeModulusApproximants

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

theorem exists_large_modulus_approximants (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ),
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ W : ℕ, (W : ℝ) ≤ N →
    ∃ (Q : ℕ) (_ : NeZero Q), (W : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      ∀ α : CoordIndex2 κ m, Nonempty (w.VanishingWeights sc Q ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH ce
  refine ⟨max cF (3000 * (cF + 2)), fun C c hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R hS W hW2
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hScaledCFLeC : 3000 * (cF + 2) ≤ c := le_trans (le_max_right _ _) hc
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.theta_ge_hundred
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hWideScale : GridParameters cF sc (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps) sc.T :=
    ZeroEstimates.WideScale.wide_scale_parameters_antitone hS.wide hcF
  have hOneLeBeta : (1 : ℝ) ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β := (one_le_pow₀ hOneLeT).trans hS.wide.2.2.1
  have hOneLeBetaT : (1 : ℝ) ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T := by nlinarith
  have hBetaTPowLeG : ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T) ^ cF ≤ sc.G :=
    (pow_le_pow_right₀ hOneLeBetaT hcF).trans hS.hInput3
  have hBetaLeH : (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β ≤ h := by
    show h * Real.exp (-(kl * η)) ≤ h
    exact mul_le_of_le_one_right hS.hh.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (Nat.cast_nonneg _) hS.hη.le)))
  have hBetaTLeExpTheta : (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T ≤ Real.exp Θ := by
    calc (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right hBetaLeH hTPos.le
      _ = Real.exp (Real.log (h * sc.T)) := (Real.exp_log (mul_pos hS.hh hTPos)).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.hLogHTLeTheta
  have hY : |sc.Y| ^ sc.n ≤ Real.exp Θ := by
    rcases le_or_gt |sc.Y| 1 with hy | hy
    · exact (pow_le_one₀ (abs_nonneg _) hy).trans (Real.one_le_exp hThetaNonneg)
    · have hy0 : 0 < |sc.Y| := by linarith
      calc |sc.Y| ^ sc.n = Real.exp (Real.log (|sc.Y| ^ sc.n)) := (Real.exp_log (pow_pos hy0 _)).symm
        _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow, Real.log_abs]
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.hNLogYLeTheta
  have hN : (N : ℝ) ≤ Real.exp Θ := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · calc (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log (by exact_mod_cast h0)).symm
        _ ≤ Real.exp Θ := Real.exp_le_exp.2 hS.hNLeTwoTheta
  have hAbsYPowProductNonneg : 0 ≤ |sc.Y| ^ sc.n * ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T) ^ cF := by positivity
  have hzb : |sc.Y| ^ sc.n * ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T) ^ cF ≤
      Real.exp ((cF + 1) * Θ) := by
    calc |sc.Y| ^ sc.n * ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T) ^ cF
        ≤ Real.exp Θ * Real.exp Θ ^ cF :=
          mul_le_mul hY (pow_le_pow_left₀ (by linarith) hBetaTLeExpTheta cF) (by positivity) (by positivity)
      _ = Real.exp ((cF + 1) * Θ) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hWScalePos : (0 : ℝ) < ((W : ℝ) + 1) * sc.T ^ 10 := by positivity
  have hA1 : (1 : ℝ) ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.one_le_cast.2 (Nat.ceil_pos.2 hWScalePos)
  have hWScaleLeCeil : ((W : ℝ) + 1) * sc.T ^ 10 ≤ (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have hCeilWScaleLe : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 :=
    (Nat.ceil_lt_add_one hWScalePos.le).le
  set z := |sc.Y| ^ sc.n * ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T) ^ cF with hz
  have hBc := Nat.ceil_lt_add_one hAbsYPowProductNonneg
  have hZLeCeil := Nat.le_ceil z
  set Q : ℕ := ⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ * (⌈z⌉₊ + 1) with hQ
  have hQCastEq : (Q : ℝ) = (⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) * ((⌈z⌉₊ : ℕ) + 1) := by rw [hQ]; push_cast; ring
  have hB1 : (1 : ℝ) ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith [(Nat.cast_nonneg ⌈z⌉₊ : (0 : ℝ) ≤ _)]
  have hQNeZero : Q ≠ 0 := by
    intro h0
    have : (Q : ℝ) = 0 := by exact_mod_cast h0
    rw [hQCastEq] at this
    nlinarith
  haveI : NeZero Q := ⟨hQNeZero⟩
  have hQCastPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQNeZero
  have hCeilLeQ : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ Q := by
    rw [hQCastEq]; exact le_mul_of_one_le_right (by linarith) hB1
  have hQz : z ≤ Q := by
    rw [hQCastEq]
    calc z ≤ ((⌈z⌉₊ : ℕ) : ℝ) + 1 := by linarith
      _ ≤ _ := le_mul_of_one_le_left (by linarith) hA1
  have hQExpUpper : (Q : ℝ) ≤ 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by
    have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
    have hW : (W : ℝ) + 1 ≤ N + 1 := by linarith
    have hA : ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 3 * Real.exp Θ * sc.T ^ 10 := by
      have he1 := Real.one_le_exp hThetaNonneg
      calc ((⌈((W : ℝ) + 1) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ ((W : ℝ) + 1) * sc.T ^ 10 + 1 := hCeilWScaleLe
        _ ≤ ((N : ℝ) + 2) * sc.T ^ 10 := by nlinarith
        _ ≤ 3 * Real.exp Θ * sc.T ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hB : ((⌈z⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * Real.exp ((cF + 1) * Θ) := by
      have he1 := Real.one_le_exp (mul_nonneg (by positivity : (0 : ℝ) ≤ cF + 1) hThetaNonneg)
      linarith
    have e : Real.exp Θ * Real.exp ((cF + 1) * Θ) = Real.exp ((cF + 2 : ℕ) * Θ) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc (Q : ℝ) ≤ (3 * Real.exp Θ * sc.T ^ 10) * (3 * Real.exp ((cF + 1) * Θ)) := by
          rw [hQCastEq]; exact mul_le_mul hA hB (by linarith) (by positivity)
      _ = 9 * sc.T ^ 10 * (Real.exp Θ * Real.exp ((cF + 1) * Θ)) := by ring
      _ = 9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ) := by rw [e]
  have hLogQUpper : Real.log Q ≤ 8 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
    have hLogNineLeEight : Real.log 9 ≤ 8 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)]
    calc Real.log Q ≤ Real.log (9 * sc.T ^ 10 * Real.exp ((cF + 2 : ℕ) * Θ)) := Real.log_le_log hQCastPos hQExpUpper
      _ = Real.log 9 + 10 * Real.log sc.T + (cF + 2 : ℕ) * Θ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_exp]; push_cast; ring
      _ ≤ _ := by linarith
  set u := sc.T ^ (1 / 3000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hTPos.le _
  have hThetaPowLeU : Θ ^ (cF + 2) ≤ u := by
    have h0 : (0 : ℝ) ≤ Θ ^ (cF + 2) := by positivity
    rw [hu, show (1 / 3000 : ℝ) = (3000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 hTPos.le (by norm_num),
      show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hS.hThetaPowBound
  have hk : ((cF + 2 : ℕ) : ℝ) ≤ Θ ^ (cF + 2) := by
    have h2 : ((cF + 2 : ℕ) : ℝ) ≤ 2 ^ (cF + 2) := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith [hS.theta_ge_hundred]) _)
  have hThetaLeU : Θ ≤ u := (le_self_pow₀ hOneLeTheta (by omega)).trans hThetaPowLeU
  have hTenPowFourLeU : (10 : ℝ) ^ 4 ≤ u := by
    have h1 : Θ ^ 2 ≤ Θ ^ (cF + 2) := pow_le_pow_right₀ hOneLeTheta (by omega)
    have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by norm_num) hS.theta_ge_hundred 2
    linarith [show (10 : ℝ) ^ 4 = 100 ^ 2 by norm_num]
  have hLogTLeMulU : Real.log sc.T ≤ 3000 * u := by
    have := Real.log_le_rpow_div hTPos.le (by norm_num : (0 : ℝ) < 1 / 3000)
    rw [hu]; linarith [show sc.T ^ (1 / 3000 : ℝ) / (1 / 3000) = 3000 * sc.T ^ (1 / 3000 : ℝ) by ring]
  have hu3 : u ^ 3 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hCoeffThetaLeUSq : ((cF + 2 : ℕ) : ℝ) * Θ ≤ u * u := mul_le_mul (hk.trans hThetaPowLeU) hThetaLeU hThetaNonneg hu0
  have e1 : 10 ^ 4 * u ≤ u * u := mul_le_mul_of_nonneg_right hTenPowFourLeU hu0
  have e2 : 10 ^ 4 * (u * u) ≤ u ^ 3 := by
    rw [show u ^ 3 = u * (u * u) by ring]; exact mul_le_mul_of_nonneg_right hTenPowFourLeU (by positivity)
  have hLogQLeTPow : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [← hu3]; linarith
  have hLogQLeT2 : Real.log Q ≤ sc.T := by
    refine hLogQLeTPow.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨Q, inferInstance, ?_, hLogQLeTPow, fun α => ?_⟩
  · calc (W : ℝ) * sc.T ^ 10 ≤ ((W : ℝ) + 1) * sc.T ^ 10 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := hWScaleLeCeil.trans hCeilLeQ
  · obtain ⟨hon, hst, hThirdCondition, -⟩ := ExtendedStepProfile.extended_step_profile_properties hS.hh hS.hη hS.eta_le_one_div_fifty hS.ε_pos hS.epsBound hS.m_pos hS.hKTwoEq
      hS.kl_eq α.2
    have hYPowMulBetaTPowLeQ : sc.Y ^ sc.n * ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T) ^ cF ≤ Q := by
      refine le_trans ?_ hQz
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (le_abs_self _).trans (abs_pow sc.Y sc.n).le
    exact hF w sc _ hWideScale hBetaTPowLeG hS.scale9.eEq hS.hGridInvBetaLeTau _ Q
      ⟨hst.1, hst.2.1, hst.2.2.1, fun k hk => hst.2.2.2 k (le_trans hS.mLeN hk)⟩ hon hThirdCondition hYPowMulBetaTPowLeQ hLogQLeT2

end ZetaTheory.Base.AuxiliaryWitnesses.LargeModulusApproximants
