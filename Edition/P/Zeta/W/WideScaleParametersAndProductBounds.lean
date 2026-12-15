/- Reading edition
Extracts scaling inequalities for the base grid to verify wide-scale parameters and bounds
products of exponentially bounded factors against powers of two and exponentials.
-/

module

public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.A.AsymptoticLogExpArithmetic
public import P.Zeta.S.ScaleParameterMonotonicity

@[expose] public section

noncomputable section

namespace ZetaTheory.Base.WideScaleSetup

open ZeroEstimates AsymptoticArith

theorem scale_and_log_bounds {ce c : ℕ} {B x h : ℝ} {sc : InfiniteDepthScaling} (hx : 1 ≤ x) (hc : c ≠ 0)
    (hS : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h) :
    1 ≤ sc.T ∧ x ≤ sc.T ∧ sc.T ≤ h ∧ 1 ≤ h * sc.T ∧ 0 ≤ Real.log sc.Y ∧
      c * Real.log (h * sc.T) ≤ Real.log sc.Y ∧ Real.log sc.T ≤ Real.log (h * sc.T) ∧
      c * Real.log x ≤ Real.log sc.T ∧ (sc.n : ℝ) ≤ x + 1 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hXLeT2 : x ≤ sc.T := (le_self_pow₀ hx hc).trans hS.hundred_le_T
  have hTLeH : sc.T ≤ h := (le_self_pow₀ hOneLeT5 hc).trans hS.hPowLeH
  have hOneLeHT : 1 ≤ h * sc.T := by nlinarith
  have hLoLeY : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have := sc.ω.weightSum3
      rw [h0, Finset.sum_empty] at this
      norm_num at this
    exact (sc.bounded2 P hP).1.trans (sc.bounded2 P hP).2
  have hOneLeLo : 1 ≤ sc.lo := (one_le_pow₀ hOneLeHT).trans hS.lamLower
  have hx0 : 0 < x := by linarith
  refine ⟨hOneLeT5, hXLeT2, hTLeH, hOneLeHT, Real.log_nonneg (by linarith), ?_, Real.log_le_log hTPos4 (by nlinarith), ?_, ?_⟩
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith) _) (hS.lamLower.trans hLoLeY)
  · rw [← Real.log_pow]; exact Real.log_le_log (pow_pos hx0 _) hS.hundred_le_T
  · have h2 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.scaled_linear_term_le_fourth_pow
    linarith [Nat.ceil_lt_add_one hx0.le]

theorem wideScaleParameters_baseGrid {ce c c₀ : ℕ} {B x h η logBound epsilon3 M a : ℝ} {sc : InfiniteDepthScaling} (hS : ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 50) (hx : 16 ≤ x) (hOneLeLogX3 : 1 ≤ Real.log x) (hEpsPos4 : 0 < epsilon3)
    (hEpsLeM : epsilon3 ≤ M) (hMLogLeX : M * Real.log x + 3 ≤ x) (hInvEtaLe : η⁻¹ ≤ x ^ |a|) (hLogBoundNonneg : 0 ≤ logBound)
    (hLogEps : logBound ≤ epsilon3 * Real.log x) (hcProp2 : c₀ ≤ c) (hEpsBound14 : (c₀ : ℝ) + epsilon3 + 1 ≤ c) (hCoeffBound28 : |a| + 1 ≤ c) :
    GridParameters c₀ sc (baseGrid2 h η hh hη eta_le_one_div_fifty ⌈logBound / η⌉₊ ⌈Real.log 2 / η⌉₊) sc.T ∧
      (baseGrid2 h η hh hη eta_le_one_div_fifty ⌈logBound / η⌉₊ ⌈Real.log 2 / η⌉₊).β⁻¹ ≤ sc.τ ∧
      ((baseGrid2 h η hh hη eta_le_one_div_fifty ⌈logBound / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ c₀ ≤ sc.G := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hCZeroCastNonneg := Nat.cast_nonneg (α := ℝ) c₀
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hEpsBound14
    linarith
  have hS0 := ZetaTheory.SieveParams.IndexSize.scaleParameters_mono hx1 hcProp2 hS
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hXLeT2 : x ≤ sc.T := (le_self_pow₀ hx1 hc0).trans hS.hundred_le_T
  have hXRpowCLeT : x ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hS.hundred_le_T
  have hrp : ∀ {y z : ℝ}, y ≤ z → x ^ y ≤ x ^ z := fun h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogTwoLt : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hLogXNonneg : 0 ≤ Real.log x := by linarith
  set kl : ℕ := ⌈logBound / η⌉₊ with hkLeLam
  set kTwo : ℕ := ⌈Real.log 2 / η⌉₊ with hKTwoLower
  have hKlLe : (kl : ℝ) ≤ logBound / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hLogBoundNonneg hη.le)).le
  have hKTwoLe : (kTwo : ℝ) ≤ Real.log 2 / η + 1 := (Nat.ceil_lt_add_one (div_nonneg hL2.le hη.le)).le
  have hKlEtaLe : (kl : ℝ) * η ≤ epsilon3 * Real.log x + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right hKlLe hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have hKTwoEtaLe : (kTwo : ℝ) * η ≤ Real.log 2 + 1 / 50 := by
    have h2 := mul_le_mul_of_nonneg_right hKTwoLe hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
    linarith
  have hExpLeXPow2 : ∀ t : ℝ, t ≤ epsilon3 * Real.log x + 1 → Real.exp t ≤ x ^ (epsilon3 + 1) := by
    intro t ht
    calc Real.exp t ≤ Real.exp (epsilon3 * Real.log x + 1) := Real.exp_le_exp.2 ht
      _ = x ^ epsilon3 * Real.exp 1 := by rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x)]
      _ ≤ x ^ epsilon3 * x :=
        mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) (Real.rpow_pos_of_pos hx0 _).le
      _ = x ^ (epsilon3 + 1) := (Real.rpow_add_one hx0.ne' epsilon3).symm
  have hXPowLeT2 : x ^ (epsilon3 + 1) ≤ sc.T := (hrp (by linarith)).trans hXRpowCLeT
  have hXPowLeTPow : x ^ (epsilon3 + 1) ≤ sc.T ^ (c - c₀) := by
    have h1 : x ^ (epsilon3 + 1) ≤ x ^ ((c - c₀ : ℕ) : ℝ) := hrp (by push_cast [Nat.cast_sub hcProp2]; linarith)
    rw [Real.rpow_natCast] at h1
    exact h1.trans (pow_le_pow_left₀ hx0.le hXLeT2 _)
  have hExpLeXPow : Real.exp (kl * η) ≤ x ^ (epsilon3 + 1) := hExpLeXPow2 _ (by linarith)
  have hScaledHLeH : h * Real.exp (-(kl * η)) ≤ h := by
    have : Real.exp (-((kl : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) kl) hη.le; linarith)
    nlinarith
  have hScaledHPos : 0 < h * Real.exp (-(kl * η)) := mul_pos hh (Real.exp_pos _)
  have hTPowLeScaledH : sc.T ^ c₀ ≤ h * Real.exp (-(kl * η)) := by
    have h1 : sc.T ^ c₀ * sc.T ^ (c - c₀) = sc.T ^ c := by rw [← pow_add, Nat.add_sub_cancel' hcProp2]
    have h2 : sc.T ^ c₀ * Real.exp (kl * η) ≤ h :=
      calc sc.T ^ c₀ * Real.exp (kl * η) ≤ sc.T ^ c₀ * sc.T ^ (c - c₀) :=
            mul_le_mul_of_nonneg_left (hExpLeXPow.trans hXPowLeTPow) (pow_nonneg hTPos4.le _)
        _ = sc.T ^ c := h1
        _ ≤ h := hS.hPowLeH
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h2
  have hScaledHTPowLe : (h * Real.exp (-(kl * η)) * sc.T) ^ c₀ ≤ (h * sc.T) ^ c₀ :=
    pow_le_pow_left₀ (mul_pos hScaledHPos hTPos4).le (mul_le_mul_of_nonneg_right hScaledHLeH hTPos4.le) _
  have hIndexSumLeT : (((kl + kTwo : ℕ) : ℝ)) ≤ sc.T := by
    have h3 : logBound / η ≤ epsilon3 * Real.log x * x ^ |a| := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hLogEps hInvEtaLe (inv_nonneg.2 hη.le) (mul_nonneg hEpsPos4.le hLogXNonneg)
    have h4 : Real.log 2 / η ≤ x ^ |a| := by
      rw [div_eq_mul_inv]
      have hi := inv_nonneg.2 hη.le
      have := mul_le_mul_of_nonneg_right hLogTwoLt.le hi
      linarith
    have hOneLeXPowAbs : 1 ≤ x ^ |a| := Real.one_le_rpow hx1 (abs_nonneg a)
    have h5 : x ^ |a| * x ≤ sc.T := by
      rw [← Real.rpow_add_one hx0.ne']; exact (hrp (by linarith)).trans hXRpowCLeT
    have hEpsLogPowLe : epsilon3 * Real.log x * x ^ |a| ≤ M * Real.log x * x ^ |a| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEpsLeM hLogXNonneg) (by linarith)
    have h7 : (M * Real.log x + 3) * x ^ |a| ≤ x * x ^ |a| := mul_le_mul_of_nonneg_right hMLogLeX (by linarith)
    push_cast
    linarith
  have hExpIndexSumLeT : Real.exp (((kl + kTwo : ℕ) : ℝ) * η) ≤ sc.T := (hExpLeXPow2 _ (by push_cast; linarith)).trans hXPowLeT2
  have hScaledHInvLeTau : (h * Real.exp (-(kl * η)))⁻¹ ≤ sc.τ := by
    rw [mul_inv, Real.exp_neg, inv_inv]
    calc h⁻¹ * Real.exp (kl * η) ≤ h⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left (hExpLeXPow.trans hXPowLeT2) (inv_nonneg.2 hh.le)
      _ = sc.T * h⁻¹ := mul_comm _ _
      _ ≤ sc.τ := hS.tauLower
  refine ⟨?_, hScaledHInvLeTau, hScaledHTPowLe.trans hS0.scaleCondition⟩
  unfold GridParameters
  exact ⟨hIndexSumLeT, hExpIndexSumLeT, hTPowLeScaledH, hScaledHTPowLe.trans hS0.lamLower, hScaledHTPowLe.trans hS0.lambdaLe, hS0.lowerBound4, hS0.thin, hS0.tauLe⟩

theorem dyadic_product_bounds {A epsilon3 constA ℓ hInnerProductFormula hProductPairing secondFactor3 thirdFactor fourthFactor fifthFactor : ℝ} {k₁ u : ℕ} (hA : A = |constA| + 2 * epsilon3 + 4) (hEpsPos4 : 0 < epsilon3)
    (hEllNonneg : 0 ≤ ℓ) (hALogTwoLeEll : (A + 5) * Real.log 2 ≤ ℓ) (hOneLe29 : A ≤ k₁) (hCardPos8 : (k₁ : ℝ) ≤ A + 1)
    (hu1 : ℓ ≤ u * Real.log 2) (hu2 : (u : ℝ) * Real.log 2 ≤ ℓ + Real.log 2)
    (hP1 : hInnerProductFormula ≤ Real.exp ((1 + epsilon3) * ℓ)) (hP2 : hProductPairing ≤ Real.exp ((2 + 2 * epsilon3) * ℓ))
    (hPrimeParameterBound : secondFactor3 ≤ Real.exp (ℓ / 8)) (hThirdLeExp : thirdFactor ≤ Real.exp (ℓ / 8)) (hTPos4 : fourthFactor ≤ Real.exp (ℓ / 8))
    (hTLeTPowTen : fifthFactor ≤ Real.exp (ℓ / 8)) (hBinNonneg : 0 ≤ hProductPairing) (hSecondNonneg2 : 0 ≤ secondFactor3) (hQLeQ20 : 0 ≤ thirdFactor) (hTenPowNonneg : 0 ≤ fourthFactor) :
    ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ ∧
      ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) ∧
      hProductPairing * thirdFactor * fourthFactor ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) ∧
      hInnerProductFormula * fourthFactor ≤ ((2 ^ (k₁ * u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u) : ℕ) : ℝ) * fifthFactor ≤ ((2 ^ (k₁ * u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u) : ℕ) : ℝ) * fifthFactor ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) ∧
      ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * secondFactor3 * thirdFactor * fourthFactor ≤ ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) := by
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hULogTwoNonneg : 0 ≤ (u : ℝ) * Real.log 2 := by positivity
  have hTwoPowEqExp : ∀ j : ℕ, ((2 ^ j : ℕ) : ℝ) = Real.exp (j * Real.log 2) := fun j => by
    push_cast; exact two_pow_eq_exp j
  have hNormNonneg5 : 0 ≤ A := by rw [hA]; linarith [abs_nonneg constA]
  have hALeKLog : A * ℓ ≤ k₁ * (u * Real.log 2) := mul_le_mul hOneLe29 hu1 hEllNonneg (Nat.cast_nonneg _)
  have hKAddThreeLogLe : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 7) * ℓ := by
    have h1 : ((k₁ : ℝ) + 3) * (u * Real.log 2) ≤ (A + 4) * (ℓ + Real.log 2) :=
      mul_le_mul (by linarith) hu2 hULogTwoNonneg (by linarith)
    nlinarith
  have hFirstLeExp : ((2 ^ (k₁ * u + u + 2 * u) : ℕ) : ℝ) = Real.exp (((k₁ : ℝ) + 3) * (u * Real.log 2)) := by
    rw [hTwoPowEqExp]; congr 1; push_cast; ring
  have hE : ∀ (j : ℕ) (t : ℝ), t ≤ u * Real.log 2 →
      ((2 ^ j : ℕ) : ℝ) * Real.exp t ≤ ((2 ^ (j + u) : ℕ) : ℝ) := by
    intro j t ht
    rw [hTwoPowEqExp, hTwoPowEqExp, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  refine ⟨hKAddThreeLogLe, hFirstLeExp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFirstLeExp]
    have h1 : (2 + 2 * epsilon3) * ℓ + ℓ / 8 + ℓ / 8 ≤ (A + 3) * ℓ := by rw [hA]; nlinarith [abs_nonneg constA]
    have h2 : (A + 3) * ℓ ≤ ((k₁ : ℝ) + 3) * (u * Real.log 2) := mul_le_mul (by linarith) hu1 hEllNonneg (by linarith)
    calc hProductPairing * thirdFactor * fourthFactor ≤ Real.exp ((2 + 2 * epsilon3) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) :=
          mul_le_mul (mul_le_mul hP2 hThirdLeExp hQLeQ20 (Real.exp_pos _).le) hTPos4 hTenPowNonneg (by positivity)
      _ = Real.exp ((2 + 2 * epsilon3) * ℓ + ℓ / 8 + ℓ / 8) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [hTwoPowEqExp]
    have h1 : (1 + epsilon3) * ℓ + ℓ / 8 ≤ A * ℓ := by rw [hA]; nlinarith [abs_nonneg constA]
    calc hInnerProductFormula * fourthFactor ≤ Real.exp ((1 + epsilon3) * ℓ) * Real.exp (ℓ / 8) :=
          mul_le_mul hP1 hTPos4 hTenPowNonneg (Real.exp_pos _).le
      _ = Real.exp ((1 + epsilon3) * ℓ + ℓ / 8) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)
  · exact (mul_le_mul_of_nonneg_left hTLeTPowTen (by positivity)).trans (hE _ _ (by linarith))
  · exact (mul_le_mul_of_nonneg_left hTLeTPowTen (by positivity)).trans (hE _ _ (by linarith))
  · have e : k₁ * u + u + 2 * u = (k₁ * u + u + u) + u := by ring
    rw [e]
    have h2 : secondFactor3 * thirdFactor * fourthFactor ≤ Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_le_mul (mul_le_mul hPrimeParameterBound hThirdLeExp hQLeQ20 (Real.exp_pos _).le) hTPos4 hTenPowNonneg (by positivity)
    calc ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * secondFactor3 * thirdFactor * fourthFactor =
          ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * (secondFactor3 * thirdFactor * fourthFactor) := by ring
      _ ≤ ((2 ^ (k₁ * u + u + u) : ℕ) : ℝ) * Real.exp (ℓ / 8 + ℓ / 8 + ℓ / 8) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := hE _ _ (by linarith)

theorem prod_four_le_exp_three_mul {A ℓ tetrahedralNumber secondFactor3 thirdFactor H s expArg : ℝ} (hNormNonneg5 : 0 ≤ A) (hEllNonneg : 0 ≤ ℓ) (hFirstLeExp : tetrahedralNumber ≤ Real.exp ((A + 7) * ℓ))
    (hPrimeParameterBound : secondFactor3 ≤ Real.exp (ℓ / 8)) (hThirdLeExp : thirdFactor ≤ Real.exp (ℓ / 8)) (hH : H ≤ Real.exp expArg)
    (hSecondNonneg2 : 0 ≤ secondFactor3) (hQLeQ20 : 0 ≤ thirdFactor) (hHNonneg : 0 ≤ H) (hs : (A + 8) * ℓ ≤ s * expArg) (hLocRename : expArg ≤ s * expArg) :
    tetrahedralNumber * secondFactor3 * thirdFactor * H ≤ Real.exp (3 * s * expArg) := by
  have h1 : tetrahedralNumber * secondFactor3 * thirdFactor * H ≤ Real.exp ((A + 7) * ℓ) * Real.exp (ℓ / 8) * Real.exp (ℓ / 8) * Real.exp expArg :=
    mul_le_mul (mul_le_mul (mul_le_mul hFirstLeExp hPrimeParameterBound hSecondNonneg2 (Real.exp_pos _).le) hThirdLeExp hQLeQ20 (by positivity)) hH hHNonneg
      (by positivity)
  refine h1.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)

end ZetaTheory.Base.WideScaleSetup
