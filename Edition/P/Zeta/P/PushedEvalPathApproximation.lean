/- Reading edition
Shows that the pushed evaluation of the stacked family at a nondegenerate input pair
admits a path approximation with radius 2T^(1/100)G, a ninth-power height bound and error
2/T.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions
public import P.Zeta.R.RadiusBudgetInequality
public import P.Zeta.E.ErrorLevelExponentialForms
public import P.Zeta.S.StackedFamilyApproximation
public import P.Zeta.P.PairedFamilyApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.PushedEvalPathApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem pushed_eval_path_approx {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.VanishingWeights sc (Q α) (g α)) (hLogBound28 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α)) (hNondegPair10 : Uniform2 (pair2 X A)) :
    w.PathApproximation (pushedEval v ρ₀ (stackedFamily ρ₀ J) (pair2 X A)) (2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ((2 * sc.T ^ (1 / 100 : ℝ) * sc.G) ^ 9 / 10 ^ 9) (2 / sc.T) := by
  have hTPowLower : (10 : ℝ) ^ 5000 ≤ sc.T := hScaled8.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTPowLower
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with hAEq6
  have ha0 : 0 < a := Real.rpow_pos_of_pos hTPos _
  have hAPowEqT : a ^ 1000 = sc.T := by
    rw [hAEq6, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [hAEq6, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hTenPowLeA : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [hAPowEqT, ← pow_mul] at h
    exact absurd hTPowLower (not_le.2 h)
  clear hTPowLower
  have hOneLeA : 1 ≤ a := le_trans (by norm_num) hTenPowLeA
  have hAPowLeG : a ^ 1000 ≤ sc.G := by rw [hAPowEqT]; exact sc.threshold_le_half
  have hOneLeG : 1 ≤ sc.G := le_trans (one_le_pow₀ hOneLeA) hAPowLeG
  have hRhoZeroNonneg : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hRAddRhoLeA : (r : ℝ) + ρ₀ ≤ a := hρ
  obtain ⟨-, hRhoEstimate⟩ := ErrorLevelExponentialForms.radius_degree_budget (K := (r : ℝ) + ρ₀) hTenPowLeA hAPowLeG (by positivity) hr0 (by linarith) hRAddRhoLeA
  have hRhoAux := RadiusBudgetInequality.radius_budget_le_double hTenPowLeA hAPowLeG hr0 hRhoZeroNonneg hRAddRhoLeA
  rw [hb]
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have hATenthLeS : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left hOneLeG (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hTenPowLeATenth : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) hTenPowLeA 10
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans hTenPowLeATenth hATenthLeS)
  have hOneLeS : 1 ≤ S₁ := le_trans (by norm_num) hS1
  have hS0 : 0 < S₁ := by linarith
  obtain ⟨ω, hω⟩ := ErrorLevelExponentialForms.exists_weighting_large_level ((S₁ ^ 9) ^ 140)
  have hSParams : ApproxRegime (S₁ ^ 9) S₁ S₁⁻¹ :=
    { hHundredLe7 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ hOneLeS (by norm_num)))
      hBase3 := hS1
      hScaleLe10 := le_self_pow₀ hOneLeS (by norm_num)
      hPowMulLe2 := pow_le_pow_right₀ hOneLeS (by norm_num)
      lo_le2 := by rw [one_div]
      hInvLeOne := inv_le_one_of_one_le₀ hOneLeS
      output := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum fun α _ => hLogBound28 α
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have hRhoFamilyBound : HasUniformPathApproximation (stackedFamily ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := by
    have h := StackedFamilyApproximation.stacked_family_rat_approx hScaled8 ρ₀ hρ J hnm
    rw [hb] at h
    exact h
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ hOneLeA (by norm_num)) hATenthLeS
  have hLogSNinthNonneg : 0 ≤ Real.log (S₁ ^ 9) := Real.log_nonneg (one_le_pow₀ hOneLeS)
  have hD : a ^ 10 * sc.G ^ 2 + (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ S₁ ^ 9 / 10 ^ 9 := by
    have h1 : (r + 1) * S₁ ^ 6 * Real.log (S₁ ^ 9) ≤ (r + 2) * S₁ ^ 6 * Real.log (S₁ ^ 9) := by
      have : 0 ≤ S₁ ^ 6 * Real.log (S₁ ^ 9) := mul_nonneg (by positivity) hLogSNinthNonneg
      nlinarith
    linarith
  have hQEstimate := PairedFamilyApproximation.paired_family_approx_bounds (q' := Q') hSParams v ρ₀ (by linarith) hOneLeA haS hH hRhoAux hD hRhoFamilyBound
  have happ := hQEstimate (pair2 X A) hNondegPair10
  refine ZeroEstimates.Setup2.PathApproximation.mono _ happ hRhoAux hD ?_
  have hRhoSumLeFourA : 2 * ((r : ℝ) + ρ₀) + r + 1 ≤ 4 * a := by linarith
  have h4 : 4 * a * sc.T ≤ S₁ := by
    rw [← hAPowEqT, hS₁]
    have hTenPowNineLe : (2 : ℝ) ≤ a ^ 9 := le_trans (by linarith) (le_self_pow₀ hOneLeA (by norm_num))
    have e : 2 * a ^ 10 * a ^ 1000 = (2 * a ^ 9) * (a * a ^ 1000) := by ring
    have hA : 0 ≤ a * a ^ 1000 := by positivity
    have h5 : 4 * a * a ^ 1000 ≤ 2 * a ^ 10 * a ^ 1000 := by
      rw [e]
      nlinarith
    have hScaledAPowLeG : 2 * a ^ 10 * a ^ 1000 ≤ 2 * a ^ 10 * sc.G := mul_le_mul_of_nonneg_left hAPowLeG (by positivity)
    linarith
  have h7 : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 1 / sc.T := by
    have hRhoSumMulInvSBound : (2 * ((r : ℝ) + ρ₀) + r + 1) * S₁⁻¹ ≤ 4 * a * S₁⁻¹ :=
      mul_le_mul_of_nonneg_right hRhoSumLeFourA (inv_nonneg.2 hS0.le)
    have hTenPowNineLe : 4 * a * S₁⁻¹ ≤ 1 / sc.T := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hS0 hTPos]
      linarith
    linarith
  have e2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
  rw [e2]
  linarith

end ZetaTheory.GradedFlag.PushedEvalPathApproximation
