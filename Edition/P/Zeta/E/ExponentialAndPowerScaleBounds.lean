/- Reading edition
Bounds an exponential by a power of Θ when its exponent is at most a multiple of log Θ
plus two, shows n ≤ Θⁿ for Θ ≥ 2, and chooses a constant so the base grid satisfies the
scale conditions, the grid parameters, and the bound (β * T) ^ c ≤ G under the stated
size hypotheses.
-/

module

public import P.Zeta.B.BaseGridAndFamilyConstructions
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem exp_le_pow_of_log_bound {c : ℕ} {Θ y : ℝ} (hΘ : 100 ≤ Θ) (hy : y ≤ c * Real.log Θ + 2) :
    Real.exp y ≤ Θ ^ (c + 1) := by
  have hThetaPos : 0 < Θ := by linarith
  have hExpTwoLe : Real.exp 2 ≤ Θ := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    nlinarith
  calc Real.exp y ≤ Real.exp (c * Real.log Θ + 2) := Real.exp_le_exp.mpr hy
    _ = Θ ^ c * Real.exp 2 := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hThetaPos]
    _ ≤ Θ ^ c * Θ := by gcongr
    _ = Θ ^ (c + 1) := (pow_succ Θ c).symm

theorem cast_le_pow_of_two_le {Θ : ℝ} (hΘ : 2 ≤ Θ) (n : ℕ) : (n : ℝ) ≤ Θ ^ n := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) n
  rw [add_sub_cancel] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem exists_const_for_balance_and_scale : ∀ c₀ c : ℕ, ∃ c' : ℕ, ∀ (ce : ℕ) (B x : ℝ) (sc : InfiniteDepthScaling) (h η Θ : ℝ) (hh : 0 < h) (hη : 0 < η)
    (eta_le_one_div_fifty : η ≤ 1 / 50) (i₀ logTwoSteps : ℕ), ProfileFamilyConstruction.ProfileScaleHypotheses ce c' B x sc h → c₀ ≤ ce → PrimePowerApproximation.isAdmissible2 sc → 100 ≤ Θ →
    Θ ^ c' ≤ sc.T → η⁻¹ ≤ Θ → (i₀ : ℝ) * η ≤ c * Real.log Θ + 1 → logTwoSteps = ⌈Real.log 2 / η⌉₊ →
    ScaleConditions2 c₀ sc (Base.baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps) ∧ GridParameters c sc (Base.baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps) sc.T ∧
      ((Base.baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps).β * sc.T) ^ c ≤ sc.G := by
  intro c₀ c
  refine ⟨c₀ + c + 6, ?_⟩
  intro ce B x sc h η Θ hh hη eta_le_one_div_fifty i₀ logTwoSteps hS hce _ hΘ hThetaLeT hInvLe hi₀ hKH
  obtain ⟨g, hg⟩ : ∃ g, g = Base.baseGrid2 h η hh hη eta_le_one_div_fifty i₀ logTwoSteps := ⟨_, rfl⟩
  rw [← hg]
  have hβ : g.β = h * Real.exp (-((i₀ : ℝ) * η)) := by rw [hg]; rfl
  have hKEq : g.K = i₀ + logTwoSteps := by rw [hg]; rfl
  have hEtaEq : g.η = η := by rw [hg]; rfl
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hPowLeT : ∀ n, n ≤ c₀ + c + 6 → Θ ^ n ≤ sc.T := fun n hn =>
    (pow_le_pow_right₀ hOneLeTheta hn).trans hThetaLeT
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
  have hLogThetaLe : Real.log Θ ≤ Θ := (Real.log_le_sub_one_of_pos hThetaPos).trans (by linarith)
  have hEtaInvPos : 0 < η⁻¹ := inv_pos.mpr hη
  have hLogTwoLt : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hE : Real.exp (i₀ * η) ≤ sc.T :=
    (exp_le_pow_of_log_bound hΘ (by linarith)).trans (hPowLeT (c + 1) (by omega))
  have hKTwoLt2 : (logTwoSteps : ℝ) < Real.log 2 / η + 1 := by
    rw [hKH]; exact Nat.ceil_lt_add_one (div_nonneg hLogTwoNonneg hη.le)
  have hKTwoEtaLe : (logTwoSteps : ℝ) * η ≤ 1 := by
    have h1 : (logTwoSteps : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hKTwoLt2 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h1
    linarith
  have hKTwoLeThetaAddOne : (logTwoSteps : ℝ) ≤ Θ + 1 := by
    have h1 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * η⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hEtaInvPos.le
        _ ≤ Θ := by linarith
    linarith
  have hi : (i₀ : ℝ) ≤ (c * Θ + 1) * Θ := by
    have h1 : (i₀ : ℝ) = (i₀ * η) * η⁻¹ := by field_simp
    have h2 : (c : ℝ) * Real.log Θ + 1 ≤ c * Θ + 1 := by
      have := Nat.cast_nonneg (α := ℝ) c
      nlinarith
    rw [h1]
    exact mul_le_mul (hi₀.trans h2) hInvLe hEtaInvPos.le (by positivity)
  have hK : (g.K : ℝ) ≤ sc.T := by
    rw [hKEq]
    push_cast
    have hc := cast_le_pow_of_two_le (by linarith : (2 : ℝ) ≤ Θ) (c + 3)
    push_cast at hc
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have h3 : (i₀ : ℝ) + logTwoSteps ≤ (c + 3) * Θ ^ 2 := by nlinarith
    calc (i₀ : ℝ) + logTwoSteps ≤ (c + 3) * Θ ^ 2 := h3
      _ ≤ Θ ^ (c + 3) * Θ ^ 2 := by gcongr
      _ = Θ ^ (c + 5) := by rw [← pow_add]
      _ ≤ sc.T := hPowLeT (c + 5) (by omega)
  have hExpLeT : Real.exp (g.K * g.η) ≤ sc.T := by
    rw [hKEq, hEtaEq]
    push_cast
    refine (exp_le_pow_of_log_bound hΘ ?_).trans (hPowLeT (c + 1) (by omega))
    nlinarith
  have hOneLeHT : 1 ≤ h * sc.T := by
    have : 1 ≤ h := (one_le_pow₀ hOneLeT).trans hS.hPowLeH
    nlinarith
  have hBetaLeH : g.β ≤ h := by
    rw [hβ]
    have : Real.exp (-((i₀ : ℝ) * η)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := Nat.cast_nonneg (α := ℝ) i₀; nlinarith
    nlinarith
  have hPowLe : ∀ d, d ≤ c₀ + c + 6 → (g.β * sc.T) ^ d ≤ (h * sc.T) ^ (c₀ + c + 6) := by
    intro d hd
    calc (g.β * sc.T) ^ d ≤ (h * sc.T) ^ d :=
          pow_le_pow_left₀ (mul_nonneg g.betaPos.le hTPos.le) (by nlinarith) d
      _ ≤ (h * sc.T) ^ (c₀ + c + 6) := pow_le_pow_right₀ hOneLeHT hd
  have hGridParametersOfSuccLe : ∀ d, d + 1 ≤ c₀ + c + 6 → GridParameters d sc g sc.T := by
    intro d hd
    unfold GridParameters
    refine ⟨hK, hExpLeT, ?_, (hPowLe d (by omega)).trans hS.lamLower, (hPowLe d (by omega)).trans hS.lambdaLe,
      hS.lowerBound4, ?_, hS.tauLe⟩
    · rw [hβ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      calc sc.T ^ d * Real.exp (i₀ * η) ≤ sc.T ^ d * sc.T := by gcongr
        _ = sc.T ^ (d + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ (c₀ + c + 6) := pow_le_pow_right₀ hOneLeT hd
        _ ≤ h := hS.hPowLeH
    · have hinv : (sc.T ^ (c₀ + c + 6))⁻¹ ≤ (sc.T ^ d)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
      intro P hP
      obtain ⟨h1, h2⟩ := hS.thin P hP
      exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  refine ⟨?_, hGridParametersOfSuccLe c (by omega), (hPowLe c (by omega)).trans hS.scaleCondition⟩
  unfold ScaleConditions2
  refine ⟨⟨?_, ?_⟩, hGridParametersOfSuccLe c₀ (by omega)⟩
  · rw [hS.eEq]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hce)
  · rw [hβ, mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (i₀ * η) ≤ h⁻¹ * sc.T := mul_le_mul_of_nonneg_left hE (inv_nonneg.mpr hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.tauLower

end ZetaTheory.DefectVanishesOn
