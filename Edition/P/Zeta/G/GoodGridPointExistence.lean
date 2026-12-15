/- Reading edition
For sufficiently large constants, shows admissibility of the scale and constructs an
extended grid point with prescribed η, depth and scaling satisfying harmonic balance and
wide-scale growth conditions.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BandUpperComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter ZetaTheory.BlockIndex3

open Classical

theorem exists_good_grid_point (c₀ c : ℕ) : ∃ c' : ℕ, ∀ c'' : ℕ, c' ≤ c'' → ∀ ce : ℕ, c₀ ≤ ce → 20 ≤ ce →
    ∀ (B x Θ : ℝ) (sc : InfiniteDepthScaling) (h η ε₁ : ℝ) (M : ℕ), ProfileFamilyConstruction.ProfileScaleHypotheses ce c'' B x sc h → BandScaleBounds c'' Θ sc h η M →
    0 < ε₁ → ε₁ ≤ 1 / 10 → ε₁⁻¹ ≤ Θ →
    PrimePowerApproximation.isAdmissible2 sc ∧ ∃ g : ExtendedGridPoint, g.η = η ∧ g.K = ⌈Real.log ε₁⁻¹ / η⌉₊ + ⌈Real.log 2 / η⌉₊ ∧
      g.β * Real.exp ((⌈Real.log ε₁⁻¹ / η⌉₊ : ℝ) * η) = h ∧ ScaleConditions2 c₀ sc g ∧ GridParameters c sc g sc.T ∧
      (g.β * sc.T) ^ c ≤ sc.G ∧ sc.G ^ c ≤ sc.ω.Λ := by
  refine ⟨max (max c₀ c + 1) 2500, ?_⟩
  intro c'' hcAux ce hCeCondition hCeBound B x Θ sc h η ε₁ M hS hSt hε0 hEpsLeOne hInvEpsLe
  have hc1 : max c₀ c + 1 ≤ c'' := le_trans (le_max_left _ _) hcAux
  have hCAuxLower : 2500 ≤ c'' := le_trans (le_max_right _ _) hcAux
  have hc0 : c₀ + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_left c₀ c) 1) hc1
  have hcc : c + 1 ≤ c'' := le_trans (Nat.add_le_add_right (le_max_right c₀ c) 1) hc1
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaNonneg : (0 : ℝ) ≤ Θ := by linarith
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hThetaPowLeT : ∀ k, k ≤ c'' → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ hOneLeTheta hk).trans hSt.pow_le
  have hEightThetaLeT : 8 * Θ ≤ sc.T := by
    have := hThetaPowLeT 2 (by omega)
    nlinarith
  have hThetaSqAddLeT : Θ ^ 2 + Θ + 2 ≤ sc.T := by
    have := hThetaPowLeT 3 (by omega)
    nlinarith [sq_nonneg Θ, mul_le_mul_of_nonneg_left hΘ (sq_nonneg Θ)]
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c'' := one_le_pow₀ hOneLeT
  have hh : sc.T ^ c'' ≤ h := hS.hPowLeH
  have hOneLeH : (1 : ℝ) ≤ h := hOneLeTPow.trans hh
  have hhPos : (0 : ℝ) < h := by linarith
  have hη := hSt.hEtaPos7
  have hEtaBound := hSt.eta
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hLogTwoPos2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEtaLeLogTwo : η ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    have := hSt.scaleEta_pos_le_one
    norm_num at *
    linarith
  have hExpEtaLeTwo : Real.exp η ≤ 2 := by
    calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hEtaLeLogTwo
      _ = 2 := Real.exp_log (by norm_num)
  have hLowDigitDef : PrimePowerApproximation.isAdmissible2 sc := by
    unfold PrimePowerApproximation.isAdmissible2
    refine ⟨?_, ?_, ?_⟩
    · have e0 : (10 : ℝ) ^ 5000 = (10 ^ 2) ^ 2500 := pow_mul 10 2 2500
      have e1 : (10 : ℝ) ^ 2 = 100 := by norm_num
      rw [e0, e1]
      exact (pow_le_pow_left₀ (by norm_num) hΘ 2500).trans (hThetaPowLeT _ hCAuxLower)
    · have h1 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hSt.hSymm
      have h2 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
        have h3 : Θ ^ (1000 : ℕ) ≤ sc.T := hThetaPowLeT 1000 (by omega)
        calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hThetaNonneg]
              norm_num
          _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      linarith
    · have e1 : sc.T ^ (-20 : ℝ) = (sc.T ^ (20 : ℕ))⁻¹ := by
        rw [Real.rpow_neg hTPos.le]
        norm_cast
      rw [e1, hS.eEq]
      exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hCeBound)
  have hTenLeInvEps : (10 : ℝ) ≤ ε₁⁻¹ := by
    rw [← one_div, le_div_iff₀ hε0]
    linarith
  have hInvEpsPos : 0 < ε₁⁻¹ := inv_pos.mpr hε0
  have hLogInvEpsNonneg : 0 ≤ Real.log ε₁⁻¹ := Real.log_nonneg (by linarith)
  have hLogInvEpsLeTheta : Real.log ε₁⁻¹ ≤ Θ := by
    have := Real.log_le_sub_one_of_pos hInvEpsPos
    linarith
  set kl := ⌈Real.log ε₁⁻¹ / η⌉₊ with hkLeLam
  set kTwo := ⌈Real.log 2 / η⌉₊ with hKTwoLower
  have hKlLtDivAddOne : (kl : ℝ) < Real.log ε₁⁻¹ / η + 1 := Nat.ceil_lt_add_one (div_nonneg hLogInvEpsNonneg hη.le)
  have hKTwoLtAddOne : (kTwo : ℝ) < Real.log 2 / η + 1 := Nat.ceil_lt_add_one (div_nonneg hLogTwoPos2.le hη.le)
  have hKlEtaNonneg : 0 ≤ (kl : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hKlMulEtaLe : (kl : ℝ) * η ≤ Real.log ε₁⁻¹ + η := by
    have := mul_lt_mul_of_pos_right hKlLtDivAddOne hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have hKTwoMulEtaLe : (kTwo : ℝ) * η ≤ Real.log 2 + η := by
    have := mul_lt_mul_of_pos_right hKTwoLtAddOne hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this
    linarith
  have hExpKlEtaLe : Real.exp ((kl : ℝ) * η) ≤ 2 * Θ := by
    calc Real.exp ((kl : ℝ) * η) ≤ Real.exp (Real.log ε₁⁻¹ + η) := Real.exp_le_exp.mpr hKlMulEtaLe
      _ = ε₁⁻¹ * Real.exp η := by rw [Real.exp_add, Real.exp_log hInvEpsPos]
      _ ≤ Θ * 2 := mul_le_mul hInvEpsLe hExpEtaLeTwo (Real.exp_pos _).le hThetaNonneg
      _ = 2 * Θ := mul_comm _ _
  have hExpKTwoEtaLe : Real.exp ((kTwo : ℝ) * η) ≤ 4 := by
    calc Real.exp ((kTwo : ℝ) * η) ≤ Real.exp (Real.log 2 + η) := Real.exp_le_exp.mpr hKTwoMulEtaLe
      _ = 2 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 4 := by linarith
  have hKlAddKTwoLeT : ((kl + kTwo : ℕ) : ℝ) ≤ sc.T := by
    push_cast
    have a1 : Real.log ε₁⁻¹ / η ≤ Θ * Θ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLogInvEpsLeTheta hEtaBound (inv_nonneg.mpr hη.le) hThetaNonneg
    have a2 : Real.log 2 / η ≤ Θ := by
      rw [div_eq_mul_inv]
      calc Real.log 2 * η⁻¹ ≤ 1 * Θ := mul_le_mul hLogTwoLtOne.le hEtaBound (inv_nonneg.mpr hη.le) zero_le_one
        _ = Θ := one_mul _
    nlinarith
  have hExpSumMulEtaLeT : Real.exp (((kl + kTwo : ℕ) : ℝ) * η) ≤ sc.T := by
    push_cast
    rw [add_mul, Real.exp_add]
    calc Real.exp ((kl : ℝ) * η) * Real.exp ((kTwo : ℝ) * η) ≤ (2 * Θ) * 4 :=
          mul_le_mul hExpKlEtaLe hExpKTwoEtaLe (Real.exp_pos _).le (by linarith)
      _ ≤ sc.T := by linarith
  have hExpCancel : h * Real.exp (-((kl : ℝ) * η)) * Real.exp ((kl : ℝ) * η) = h := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hScaledHLeH : h * Real.exp (-((kl : ℝ) * η)) ≤ h :=
    mul_le_of_le_one_right hhPos.le (Real.exp_le_one_iff.mpr (by linarith))
  have hScaledHPos : 0 < h * Real.exp (-((kl : ℝ) * η)) := mul_pos hhPos (Real.exp_pos _)
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  obtain ⟨g, hGridBetaEq, hGridEtaEq, hGridKEq⟩ : ∃ g : ExtendedGridPoint, g.β = h * Real.exp (-((kl : ℝ) * η)) ∧ g.η = η ∧ g.K = kl + kTwo :=
    ⟨⟨h * Real.exp (-((kl : ℝ) * η)), η, kl + kTwo, hScaledHPos, hη, by linarith [hSt.scaleEta_pos_le_one]⟩, rfl, rfl, rfl⟩
  have hBetaTLeHT : g.β * sc.T ≤ h * sc.T := by
    rw [hGridBetaEq]
    exact mul_le_mul_of_nonneg_right hScaledHLeH hTPos.le
  have hBetaTNonneg : 0 ≤ g.β * sc.T := by
    rw [hGridBetaEq]
    exact mul_nonneg hScaledHPos.le hTPos.le
  have hValidScale3 : ∀ a : ℕ, a + 1 ≤ c'' → GridParameters a sc g sc.T := by
    intro a ha
    unfold GridParameters
    refine ⟨?_, ?_, ?_, ?_, ?_, hS.lowerBound4, ?_, hS.tauLe⟩
    · rw [hGridKEq]
      exact hKlAddKTwoLeT
    · rw [hGridKEq, hGridEtaEq]
      exact hExpSumMulEtaLeT
    · have e1 : sc.T ^ a * sc.T ≤ h := by
        rw [← pow_succ]
        exact (pow_le_pow_right₀ hOneLeT ha).trans hh
      have e2 : sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ g.β * Real.exp ((kl : ℝ) * η) := by
        rw [hGridBetaEq, hExpCancel]
        calc sc.T ^ a * Real.exp ((kl : ℝ) * η) ≤ sc.T ^ a * sc.T :=
              mul_le_mul_of_nonneg_left (hExpKlEtaLe.trans (by linarith)) (pow_pos hTPos a).le
          _ ≤ h := e1
      exact le_of_mul_le_mul_right e2 (Real.exp_pos _)
    · exact (pow_le_pow_left₀ hBetaTNonneg hBetaTLeHT a).trans ((pow_le_pow_right₀ hOneLeHT (by omega)).trans hS.lamLower)
    · exact (pow_le_pow_left₀ hBetaTNonneg hBetaTLeHT a).trans ((pow_le_pow_right₀ hOneLeHT (by omega)).trans hS.lambdaLe)
    · intro P hP
      obtain ⟨p1, p2⟩ := hS.thin P hP
      refine ⟨p1, p2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
      have : (sc.T ^ c'')⁻¹ ≤ (sc.T ^ a)⁻¹ :=
        inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT (by omega))
      linarith
  refine ⟨hLowDigitDef, g, hGridEtaEq, hGridKEq, ?_, ?_, hValidScale3 c hcc, ?_, ?_⟩
  · rw [hGridBetaEq]
    exact hExpCancel
  · unfold ScaleConditions2
    refine ⟨⟨?_, ?_⟩, hValidScale3 c₀ hc0⟩
    · rw [hS.eEq]
      exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT hCeCondition)
    · rw [hGridBetaEq, mul_inv, Real.exp_neg, inv_inv]
      calc h⁻¹ * Real.exp ((kl : ℝ) * η) ≤ h⁻¹ * sc.T :=
            mul_le_mul_of_nonneg_left (hExpKlEtaLe.trans (by linarith)) (inv_nonneg.mpr hhPos.le)
        _ = sc.T * h⁻¹ := mul_comm _ _
        _ ≤ sc.τ := hS.tauLower
  · exact (pow_le_pow_left₀ hBetaTNonneg hBetaTLeHT c).trans ((pow_le_pow_right₀ hOneLeHT (by omega)).trans hS.scaleCondition)
  · have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT.trans sc.threshold_le_half
    exact (pow_le_pow_right₀ hOneLeG (by omega)).trans hS.lambdaLower

end ZetaTheory.DefectVanishesOn.BandUpperComparison
