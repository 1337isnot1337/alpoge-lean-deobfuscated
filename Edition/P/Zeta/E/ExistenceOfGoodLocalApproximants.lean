/- Reading edition
Proves the existence of a family of well-approximated local cell families at any modulus W
between (16/ε)^m·T^c and N under admissible local data.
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
public import P.Zeta.P.PrimeWindowBandApproximation
public import P.Zeta.E.ExtendedWeightProfileAndSpanBounds
public import P.ZeroEstimates.W.WideScalePowerAndErrorEstimates


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.AuxiliaryWitnesses.LocalApproximantExistence

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.DefectVanishesOn ZetaTheory.Filter

theorem exists_good_local_approximants (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∃ c₀ : ℕ, ∀ C c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ),
    WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R →
    ∀ (W : ℕ) [NeZero W], (16 / ε) ^ m * sc.T ^ c ≤ W → W ≤ N →
    ∃ ζ : ∀ α : CoordIndex2 κ m, CellStableFamily w sc W ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η), ∀ α, CellApproximationBounds (ζ α) := by
  obtain ⟨constC, hC⟩ := ZetaTheory.SelectedCoordinatePairs.exists_good_prime_window_approx hH
  refine ⟨constC, fun ce hce => ⟨max constC 2, fun C c hc => ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R hS W _ hW hWSpec
  have hBaseLeC : constC ≤ c := le_trans (le_max_left _ _) hc
  have hTwoLeC : 2 ≤ c := le_trans (le_max_right _ _) hc
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta hTwoLeC).trans hS.hThetaPowBound
  have hThetaLe : Θ ≤ sc.T / 4 := by nlinarith
  have hFourLeT : (4 : ℝ) ≤ sc.T := by nlinarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hε0 : 0 < ε := hS.ε_pos
  obtain ⟨-, -, hTPowLeBeta, -⟩ := hS.wide
  have hOneLeBeta : (1 : ℝ) ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hOneLeBetaT : (1 : ℝ) ≤ (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T :=
    one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have he : sc.e ≤ (sc.T ^ constC)⁻¹ := by
    rw [hS.scale9.eEq]
    exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hce)
  have hG : ((baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps).β * sc.T) ^ constC ≤ sc.G :=
    (pow_le_pow_right₀ hOneLeBetaT hBaseLeC).trans hS.hInput3
  have hOneLeFourDiv : (1 : ℝ) ≤ 4 / ε := by
    rw [le_div_iff₀ hε0]; linarith [hS.epsBound]
  have hFloorNe : ⌊4 / ε⌋₊ ≠ 0 := (Nat.floor_pos.2 hOneLeFourDiv).ne'
  obtain ⟨q₀, hq₀, hLtQ0, hQ0Le⟩ := Nat.exists_prime_lt_and_le_two_mul _ hFloorNe
  have hFourDivLe : 4 / ε ≤ q₀ := by
    have h1 := Nat.lt_floor_add_one (4 / ε)
    have h2 : ((⌊4 / ε⌋₊ : ℕ) : ℝ) + 1 ≤ q₀ := by exact_mod_cast hLtQ0
    linarith
  have hQ0LeEight : (q₀ : ℝ) ≤ 8 / ε := by
    have h1 : (q₀ : ℝ) ≤ 2 * (⌊4 / ε⌋₊ : ℝ) := by exact_mod_cast hQ0Le
    have h2 : (⌊4 / ε⌋₊ : ℝ) ≤ 4 / ε := Nat.floor_le (by linarith)
    have h3 : 8 / ε = 2 * (4 / ε) := by ring
    linarith
  have hEightDivLe : 8 / ε ≤ 8 * Θ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.hInvEpsLeTheta (by norm_num)
  have hThetaLeT2 : Θ ≤ sc.T / 100 := by nlinarith
  have hQ0LeT : (q₀ : ℝ) ≤ sc.T := by linarith
  have hQ0LeDiv : (q₀ : ℝ) ≤ 16 / ε :=
    hQ0LeEight.trans ((div_le_div_iff_of_pos_right hε0).2 (by norm_num))
  have hExpLe : Real.exp (((kl + logTwoSteps : ℕ) : ℝ) * η) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) := by
    have h1 := ExtendedStepProfile.exp_kl_add_kTwo_mul_eta_le hS.hη hS.eta_le_one_div_fifty hε0 hS.epsBound hS.hKTwoEq hS.kl_eq
    have h2 : (3 : ℝ) / 4 ≤ 1 - 1 / sc.T := by
      have : 1 / sc.T ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hFourLeT
      linarith
    have h3 : 3 / ε = 4 / ε * (3 / 4) := by ring
    have h4 : 4 / ε * (3 / 4) ≤ (q₀ : ℝ) * (1 - 1 / sc.T) :=
      mul_le_mul hFourDivLe h2 (by norm_num) (Nat.cast_nonneg _)
    linarith
  have hqW : (q₀ : ℝ) ^ m * sc.T ^ constC ≤ W := by
    have h1 : (q₀ : ℝ) ^ m ≤ (16 / ε) ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ0LeDiv m
    have h2 : sc.T ^ constC ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT hBaseLeC
    calc (q₀ : ℝ) ^ m * sc.T ^ constC ≤ (16 / ε) ^ m * sc.T ^ c :=
          mul_le_mul h1 h2 (pow_pos hTPos _).le (pow_pos (div_pos (by norm_num) hε0) _).le
      _ ≤ W := hW
  have hLogWLe : Real.log W ≤ sc.T / 4 := by
    have hOneLeW : (1 : ℝ) ≤ W := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne W)
    have h1 : Real.log W ≤ Real.log N := Real.log_le_log (by linarith) (by exact_mod_cast hWSpec)
    linarith [hS.hNLeTwoTheta]
  have key : ∀ α : CoordIndex2 κ m, ∃ ζ : CellStableFamily w sc W ((extendedProfile3 m η (-(kl : ℤ)) α.2).toBoundedStep h η), CellApproximationBounds ζ := by
    intro α
    obtain ⟨hon, hst, hle, -⟩ :=
      ExtendedStepProfile.extended_step_profile_properties hS.hh hS.hη hS.eta_le_one_div_fifty hε0 hS.epsBound hS.m_pos hS.hKTwoEq hS.kl_eq (α.2 : ℕ)
    refine hC w sc (baseGrid2 h η hS.hh hS.hη hS.eta_le_one_div_fifty kl logTwoSteps) ⟨⟨he, hS.hGridInvBetaLeTau⟩, ZeroEstimates.WideScale.wide_scale_parameters_antitone hS.wide hBaseLeC⟩ hG
      q₀ hq₀ hQ0LeT 0 (kl + logTwoSteps) (zero_add _).le hExpLe _ m hS.mLeN hst hle hon ?_ W hqW hLogWLe
    intro j μ hStepCondition
    by_contra hno
    apply hStepCondition
    refine hon.2 j μ fun i hi hμ => hno ⟨i, Finset.mem_Ico.2 ⟨Nat.zero_le _, ?_⟩, hμ⟩
    rw [zero_add]; exact hi
  choose ζ hζ using key
  exact ⟨ζ, hζ⟩

end ZetaTheory.Base.AuxiliaryWitnesses.LocalApproximantExistence
