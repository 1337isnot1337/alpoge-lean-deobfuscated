/- Reading edition
Uses ceiling and power estimates to verify lower bounds on repetition counts and upper
bounds on logarithmic and exponential quantities at successive scales.
-/

module
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

namespace MultiplicityBounds

theorem rpow_le_nat_pow_of_exponent_le {t e : ℝ} {k : ℕ} (ht : 1 ≤ t) (he : e ≤ k) : t ^ e ≤ t ^ k :=
  (Real.rpow_le_rpow_of_exponent_le ht he).trans_eq (Real.rpow_natCast t k)

theorem nat_ceil_le_two_mul {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ y)
  linarith

theorem exp_neg_floor_mul_le_three_mul_rpow {x A₁ η : ℝ} {k₀ : ℤ} (hx : 1 ≤ x) (hη : 0 < η) (hEtaLe : η ≤ 1)
    (hk : k₀ = ⌊Real.log (x ^ (-A₁)) / η⌋) : Real.exp (-(k₀ * η)) ≤ 3 * x ^ A₁ := by
  have hxpos : 0 < x := by linarith
  have hfl := Int.sub_one_lt_floor (Real.log (x ^ (-A₁)) / η)
  rw [← hk] at hfl
  have hq : Real.log (x ^ (-A₁)) / η * η = Real.log (x ^ (-A₁)) := div_mul_cancel₀ _ hη.ne'
  have hLogXNegPow : Real.log (x ^ (-A₁)) = -A₁ * Real.log x := Real.log_rpow hxpos _
  have h1 : (Real.log (x ^ (-A₁)) / η - 1) * η < (k₀ : ℝ) * η := mul_lt_mul_of_pos_right hfl hη
  rw [sub_mul, hq, hLogXNegPow, one_mul] at h1
  have h2 : -((k₀ : ℝ) * η) ≤ A₁ * Real.log x + η := by linarith
  have h3 : Real.exp η ≤ 3 := by
    have := Real.exp_one_lt_d9
    have := Real.exp_le_exp.2 hEtaLe
    linarith
  calc Real.exp (-((k₀ : ℝ) * η)) ≤ Real.exp (A₁ * Real.log x + η) := Real.exp_le_exp.2 h2
    _ = x ^ A₁ * Real.exp η := by rw [Real.exp_add, Real.rpow_def_of_pos hxpos, mul_comm A₁]
    _ ≤ x ^ A₁ * 3 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hxpos.le _)
    _ = 3 * x ^ A₁ := mul_comm _ _

end MultiplicityBounds

theorem iteration_multiplicity_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ threshold14 : ℕ, ∀ weight9 : ℕ, threshold14 ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      (indexType2 ^ 25 ≤ (N₀ * κ : ℕ)) ∧
      (side * Real.log 2 ≤ indexType2) ∧
      (C ≤ upperScale) ∧
      ((x ^ (-A₁))⁻¹ ≤ upperScale) ∧
      (side * Real.log 2 ≤ upperScale) ∧
      (indexType2 ^ C * (N₀ * κ : ℕ) ≤ upperScale) ∧
      (Real.exp (-(k₀ * η)) ≤ xThird) ∧
      (xThird ^ (25 * C) ≤ N') ∧
      (eq' * Real.log 2 ≤ xThird) ∧
      (upperScale ^ C ≤ xThird) ∧
      (Real.exp (-(k₀ * η)) ≤ xFinal) ∧
      (eq₂ * Real.log 2 ≤ xFinal) ∧
      (xThird ^ C * N' ≤ xFinal) ∧
      ((10 * (xThird ^ C * N') + xFinal ^ C) ^ 2 ≤ N'') := by
  intro C cp ϑ A₁ a c
  refine ⟨0, fun weight9 _ B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := eventual_iteration_size_bounds C cp ϑ A₁ a
  refine ⟨max x₀ 100, ?_⟩
  intro x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw T h Y E ρ o ε U δ _
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx
  have hHundredLeX : (100 : ℝ) ≤ x := (le_max_right _ _).trans hx
  obtain ⟨hXLeIdx, h12, h23, hThreeLtFour, -, hParamBound, -, hOneLeKappa, -, -, -, -, -, hValid, -, -, -, -, hCx, -⟩ :=
    hx₀ x hx0 η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw
  have hxpos : 0 < x := by linarith
  have hHundredLeIdx : 100 ≤ indexType2 := hHundredLeX.trans hXLeIdx
  have hHundredLeXSecond : 100 ≤ upperScale := hHundredLeIdx.trans h12
  have hHundredLeXThird : 100 ≤ xThird := hHundredLeXSecond.trans h23
  have hIdxPos : 0 < indexType2 := by linarith
  have hThirdPos : 0 < xThird := by linarith
  have hA₁ : 20 ≤ A₁ := h0.twentyLeAOne
  have hC : 1 ≤ C := h0.oneLeC
  have hK : C + 2 * A₁ + 30 ≤ (scaleExponent4 C A₁ : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 := Nat.le_ceil A₁
    simp only [scaleExponent4]
    push_cast
    linarith
  have e2 : upperScale = indexType2 ^ scaleExponent4 C A₁ := by rw [hw.xSecondEq, hw.xFirstEq, xSecond3]
  have hXThirdEqPow : xThird = upperScale ^ scaleExponent4 C A₁ := by rw [hw.xThirdEq, hw.xSecondEq, xThird3]
  have hEqXThirdPow : xFinal = xThird ^ (30 * scaleExponent4 C A₁) := by rw [hw.xFinalEq, hw.xThirdEq, xFinal2]
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hSideLogLe : (side : ℝ) * Real.log 2 ≤ indexType2 := by
    have := mul_le_mul_of_nonneg_left hLogTwoLeOne (Nat.cast_nonneg side : (0 : ℝ) ≤ side)
    linarith
  have heq : eq' ≤ side := by rw [hw.eq_eq]; exact Nat.sub_le _ _
  have heqTwoLeSide : eq₂ ≤ side := by rw [hw.eqTwoEq]; exact (Nat.sub_le _ _).trans heq
  have hkLogTwoLeIdx : ∀ k : ℕ, k ≤ side → (k : ℝ) * Real.log 2 ≤ indexType2 := fun k hk =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hLogTwoNonneg).trans hSideLogLe
  have hy : (x ^ (-A₁))⁻¹ = x ^ A₁ := by rw [Real.rpow_neg hxpos.le, inv_inv]
  have hxA : 100 ≤ x ^ A₁ := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x) (by linarith : (1 : ℝ) ≤ A₁)
    rw [Real.rpow_one] at this
    linarith
  have hXPowSqLeKappa : (x ^ A₁) ^ 2 ≤ κ := by
    rw [hw.hKeyEq, inverseErrorCeilSquare, hy]
    exact Nat.le_ceil _
  have hKappaLeTwoXPowSq : (κ : ℝ) ≤ 2 * (x ^ A₁) ^ 2 := by
    rw [hw.hKeyEq, inverseErrorCeilSquare, hy]
    exact MultiplicityBounds.nat_ceil_le_two_mul (by nlinarith)
  have hIdxPowLeN : indexType2 ^ 25 ≤ N₀ := by
    rw [hw.hNEq5, firstScaleCeilPower, ← hw.xFirstEq]
    exact Nat.le_ceil _
  have hOneLeIdxPow : 1 ≤ indexType2 ^ 25 := one_le_pow₀ (by linarith)
  have hNZeroLeTwoIdxPow : (N₀ : ℝ) ≤ 2 * indexType2 ^ 25 := by
    rw [hw.hNEq5, firstScaleCeilPower, ← hw.xFirstEq]
    exact MultiplicityBounds.nat_ceil_le_two_mul hOneLeIdxPow
  have hOneLeKappaReal : (1 : ℝ) ≤ κ := by exact_mod_cast hOneLeKappa
  have hCastNKappa : ((N₀ * κ : ℕ) : ℝ) = N₀ * κ := Nat.cast_mul _ _
  have hKappaLeProd : (κ : ℝ) ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [hCastNKappa]
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  have hIdxPowLeProd : indexType2 ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) := by
    rw [hCastNKappa]
    exact hIdxPowLeN.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeKappaReal)
  have hsq : x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
  have h4 : (x ^ (-A₁))⁻¹ ≤ upperScale := by
    rw [hy]
    linarith
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h0.hEtaLower6
  have hEtaLe : η ≤ 1 :=
    h0.etaLe.trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hExpNegLeXThird : Real.exp (-(k₀ * η)) ≤ xThird := by
    have := MultiplicityBounds.exp_neg_floor_mul_le_three_mul_rpow (by linarith) hη hEtaLe hw.k₀_eq
    have h3 : 3 * x ^ A₁ ≤ (x ^ A₁) ^ 2 := by nlinarith
    linarith
  have hu : x ^ A₁ ≤ indexType2 ^ A₁ := Real.rpow_le_rpow hxpos.le hXLeIdx (by linarith)
  have hXPowAOneNonneg : 0 ≤ x ^ A₁ := Real.rpow_nonneg hxpos.le _
  have hIdxPowCNonneg : 0 ≤ indexType2 ^ C := Real.rpow_nonneg hIdxPos.le _
  have hw' : 0 ≤ indexType2 ^ A₁ := Real.rpow_nonneg hIdxPos.le _
  have hKappaLeTwoIdxPowMul : (κ : ℝ) ≤ 2 * (indexType2 ^ A₁ * indexType2 ^ A₁) := by
    have := pow_le_pow_left₀ hXPowAOneNonneg hu 2
    rw [sq (indexType2 ^ A₁)] at this
    linarith
  have hIdxPowCMulLeXSecond : indexType2 ^ C * ((N₀ * κ : ℕ) : ℝ) ≤ upperScale := by
    have hPowSplit5 : indexType2 ^ (C + A₁ + A₁ + 27) = indexType2 ^ C * indexType2 ^ A₁ * indexType2 ^ A₁ * indexType2 ^ (27 : ℕ) := by
      rw [Real.rpow_add hIdxPos, Real.rpow_add hIdxPos, Real.rpow_add hIdxPos,
        show (27 : ℝ) = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hFourLeIdxSq : (4 : ℝ) ≤ indexType2 ^ 2 := by nlinarith
    have hNZeroKappaBound : (N₀ : ℝ) * κ ≤ (2 * indexType2 ^ 25) * (2 * (indexType2 ^ A₁ * indexType2 ^ A₁)) :=
      mul_le_mul hNZeroLeTwoIdxPow hKappaLeTwoIdxPowMul (Nat.cast_nonneg _) (by linarith)
    rw [hCastNKappa, e2]
    calc indexType2 ^ C * ((N₀ : ℝ) * κ) ≤ indexType2 ^ C * ((2 * indexType2 ^ 25) * (2 * (indexType2 ^ A₁ * indexType2 ^ A₁))) :=
          mul_le_mul_of_nonneg_left hNZeroKappaBound hIdxPowCNonneg
      _ = 4 * (indexType2 ^ 25 * (indexType2 ^ C * indexType2 ^ A₁ * indexType2 ^ A₁)) := by ring
      _ ≤ indexType2 ^ 2 * (indexType2 ^ 25 * (indexType2 ^ C * indexType2 ^ A₁ * indexType2 ^ A₁)) :=
          mul_le_mul_of_nonneg_right hFourLeIdxSq
            (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hIdxPowCNonneg hw') hw'))
      _ = indexType2 ^ (C + A₁ + A₁ + 27) := by rw [hPowSplit5]; ring
      _ ≤ indexType2 ^ scaleExponent4 C A₁ := MultiplicityBounds.rpow_le_nat_pow_of_exponent_le (by linarith) (by linarith)
  have hThirdPowLeNPrime : xThird ^ (25 * C) ≤ N' := by
    rw [hw.nPrimeEq, thirdScaleCeilPower, ← hw.xThirdEq]
    exact Nat.le_ceil _
  have hOneLeXThirdPow : 1 ≤ xThird ^ (25 * C) := Real.one_le_rpow (by linarith) (by linarith)
  have hN'le : (N' : ℝ) ≤ 2 * xThird ^ (25 * C) := by
    rw [hw.nPrimeEq, thirdScaleCeilPower, ← hw.xThirdEq]
    exact MultiplicityBounds.nat_ceil_le_two_mul hOneLeXThirdPow
  have h13 : xThird ^ C * N' ≤ xFinal := by
    have hXThirdPowNonneg : 0 ≤ xThird ^ C := Real.rpow_nonneg hThirdPos.le _
    have hPowSplit5 : xThird ^ (1 + C + 25 * C) = xThird * (xThird ^ C * xThird ^ (25 * C)) := by
      rw [Real.rpow_add hThirdPos, Real.rpow_add hThirdPos, Real.rpow_one]
      ring
    rw [hEqXThirdPow]
    calc xThird ^ C * (N' : ℝ) ≤ xThird ^ C * (2 * xThird ^ (25 * C)) := mul_le_mul_of_nonneg_left hN'le hXThirdPowNonneg
      _ = 2 * (xThird ^ C * xThird ^ (25 * C)) := by ring
      _ ≤ xThird * (xThird ^ C * xThird ^ (25 * C)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hXThirdPowNonneg (by linarith))
      _ = xThird ^ (1 + C + 25 * C) := hPowSplit5.symm
      _ ≤ xThird ^ (30 * scaleExponent4 C A₁) := MultiplicityBounds.rpow_le_nat_pow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hSqLeNDouble : (10 * (xThird ^ C * N') + xFinal ^ C) ^ 2 ≤ N'' := by
    rw [hw.nDoublePrimeEq, combinedScaleCeilSquare, ← hw.nPrimeEq, ← hw.xThirdEq, ← hw.xFinalEq]
    exact Nat.le_ceil _
  have hPowLeXThird : upperScale ^ C ≤ xThird := by
    rw [hXThirdEqPow]
    exact MultiplicityBounds.rpow_le_nat_pow_of_exponent_le (by linarith only [hHundredLeXSecond]) (by linarith only [hK, hA₁])
  exact ⟨hIdxPowLeProd, hSideLogLe, hCx.trans (hXLeIdx.trans h12), h4, hSideLogLe.trans h12, hIdxPowCMulLeXSecond, hExpNegLeXThird, hThirdPowLeNPrime,
    (hkLogTwoLeIdx eq' heq).trans (h12.trans h23), hPowLeXThird, hExpNegLeXThird.trans hThreeLtFour,
    (hkLogTwoLeIdx eq₂ heqTwoLeSide).trans (h12.trans (h23.trans hThreeLtFour)), h13, hSqLeNDouble⟩

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
