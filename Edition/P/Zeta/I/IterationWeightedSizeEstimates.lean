/- Reading edition
Combines polynomial size bounds for the iteration parameters to bound three weighted
expressions by hT/2, hT, and hT²/10⁹ respectively.
-/

module
public import P.Zeta.I.IterationParametersAndErrorTerms
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

namespace WeightedSizeBounds

theorem scaled_product_error_bounds (h T M x N' N'' P Q m e e2 secondSize thirdSize baseTerm2 logFactor2 : ℝ) (hx : 10 ^ 11 ≤ x) (hM1 : 1 ≤ M)
    (hSqMulPowLe : M ^ 2 * x ^ 7 ≤ T) (hh : 0 ≤ h) (hTermLeH : baseTerm2 ≤ h) (hN' : N' ≤ M) (hNPrimeNonneg : 0 ≤ N')
    (hNDoublePrimeLe : N'' ≤ M) (hNDoublePrimeNonneg : 0 ≤ N'') (hP : P ≤ M) (hP0 : 0 ≤ P) (hQ : Q ≤ M) (hQNonneg : 0 ≤ Q)
    (hm : m ≤ x) (hm0 : 0 ≤ m) (he : e ≤ x) (he0 : 0 ≤ e) (hETwoLe : e2 ≤ x) (hScaleAux9 : 0 ≤ e2)
    (hl : 0 ≤ logFactor2) (hFactorLeOne : logFactor2 ≤ 1) (hSecondLe4 : secondSize ≤ 5 * x ^ 5) (hThirdLe : thirdSize ≤ 6 * x ^ 6) :
    (N' * (h * P * m * (e * logFactor2) + h * P * secondSize + baseTerm2) ≤ h * T / 2) ∧
    (h * Q * m * (e2 * logFactor2) + h * Q * thirdSize ≤ h * T) ∧
    (N'' * (10 * (h * Q * m * (e2 * logFactor2) + h * Q * thirdSize + baseTerm2)) ≤ h * T ^ 2 / 10 ^ 9) := by
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx
  have x0 : (0 : ℝ) ≤ x := le_trans zero_le_one x1
  have M0 : (0 : ℝ) ≤ M := le_trans zero_le_one hM1
  have hOneLeMXPowSix : 1 ≤ M * x ^ 6 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ x1)
  have hOneLeMSqXPowSix : 1 ≤ M ^ 2 * x ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have hOneLeMSqXPowSeven : 1 ≤ M ^ 2 * x ^ 7 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) (one_le_pow₀ x1)
  have T1 : 1 ≤ T := hOneLeMSqXPowSeven.trans hSqMulPowLe
  have hXSqLeXPowSix : x * x ≤ x ^ 6 := by
    rw [← pow_two]; exact pow_le_pow_right₀ x1 (by norm_num)
  have hXPowFiveLeSix : x ^ 5 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
  have hHMNonneg : 0 ≤ h * M := mul_nonneg hh M0
  have hTLarge : 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ T := by
    calc 10 ^ 11 * (M ^ 2 * x ^ 6) ≤ x * (M ^ 2 * x ^ 6) :=
          mul_le_mul_of_nonneg_right hx (le_trans zero_le_one hOneLeMSqXPowSix)
      _ = M ^ 2 * x ^ 7 := by ring
      _ ≤ T := hSqMulPowLe
  have hHMSqNonneg : 0 ≤ h * (M ^ 2 * x ^ 6) := mul_nonneg hh (le_trans zero_le_one hOneLeMSqXPowSix)
  have hHTLarge : 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) ≤ h * T := by
    calc 10 ^ 11 * (h * (M ^ 2 * x ^ 6)) = h * (10 ^ 11 * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T := mul_le_mul_of_nonneg_left hTLarge hh
  have hMLeMSq : h * (M * x ^ 6) ≤ h * (M ^ 2 * x ^ 6) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_self_pow₀ hM1 two_ne_zero)
      (pow_nonneg x0 6)) hh
  have hTLeTSq : h * T ≤ h * T ^ 2 := mul_le_mul_of_nonneg_left (le_self_pow₀ T1 two_ne_zero) hh
  have el : e * logFactor2 ≤ x := (mul_le_of_le_one_right he0 hFactorLeOne).trans he
  have hERouteNonneg : 0 ≤ e * logFactor2 := mul_nonneg he0 hl
  have hE2RouteLe : e2 * logFactor2 ≤ x := (mul_le_of_le_one_right hScaleAux9 hFactorLeOne).trans hETwoLe
  have hProductNonneg6 : 0 ≤ e2 * logFactor2 := mul_nonneg hScaleAux9 hl
  have hMRouteLe : m * (e * logFactor2) ≤ x * x := mul_le_mul hm el hERouteNonneg x0
  have hMProductLeXSq : m * (e2 * logFactor2) ≤ x * x := mul_le_mul hm hE2RouteLe hProductNonneg6 x0
  have hPTermLe : h * P * m * (e * logFactor2) ≤ h * (M * x ^ 6) := by
    calc h * P * m * (e * logFactor2) = (h * P) * (m * (e * logFactor2)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) hMRouteLe (mul_nonneg hm0 hERouteNonneg) hHMNonneg
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left hXSqLeXPowSix hHMNonneg
      _ = h * (M * x ^ 6) := by ring
  have hPTotalLe : h * P * secondSize ≤ 5 * (h * (M * x ^ 6)) := by
    calc h * P * secondSize ≤ h * P * (5 * x ^ 5) := mul_le_mul_of_nonneg_left hSecondLe4 (mul_nonneg hh hP0)
      _ ≤ h * M * (5 * x ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP hh) (by linarith)
            (mul_nonneg (by norm_num) (pow_nonneg x0 5)) hHMNonneg
      _ = 5 * (h * (M * x ^ 6)) := by ring
  have hConjTermLe : baseTerm2 ≤ h * (M * x ^ 6) := hTermLeH.trans (le_mul_of_one_le_right hh hOneLeMXPowSix)
  have hI : h * P * m * (e * logFactor2) + h * P * secondSize + baseTerm2 ≤ 7 * (h * (M * x ^ 6)) := by linarith
  have hI0 : 0 ≤ 7 * (h * (M * x ^ 6)) := by
    have := mul_nonneg hh (le_trans zero_le_one hOneLeMXPowSix); linarith
  have hQTermLe : h * Q * m * (e2 * logFactor2) ≤ h * (M * x ^ 6) := by
    calc h * Q * m * (e2 * logFactor2) = (h * Q) * (m * (e2 * logFactor2)) := by ring
      _ ≤ (h * M) * (x * x) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQ hh) hMProductLeXSq (mul_nonneg  hm0 hProductNonneg6) hHMNonneg
      _ ≤ (h * M) * x ^ 6 := mul_le_mul_of_nonneg_left hXSqLeXPowSix hHMNonneg
      _ = h * (M * x ^ 6) := by ring
  have hQTotalLe : h * Q * thirdSize ≤ 6 * (h * (M * x ^ 6)) := by
    calc h * Q * thirdSize ≤ h * Q * (6 * x ^ 6) := mul_le_mul_of_nonneg_left hThirdLe (mul_nonneg hh hQNonneg)
      _ ≤ h * M * (6 * x ^ 6) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hh)
            (mul_nonneg (by norm_num) (pow_nonneg x0 6))
      _ = 6 * (h * (M * x ^ 6)) := by ring
  refine ⟨?_, ?_, ?_⟩
  · calc N' * (h * P * m * (e * logFactor2) + h * P * secondSize + baseTerm2) ≤ N' * (7 * (h * (M * x ^ 6))) :=
          mul_le_mul_of_nonneg_left hI hNPrimeNonneg
      _ ≤ M * (7 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hN' hI0
      _ = 7 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T / 2 := by linarith
  · linarith
  · have hSumLe : 10 * (h * Q * m * (e2 * logFactor2) + h * Q * thirdSize + baseTerm2) ≤ 80 * (h * (M * x ^ 6)) := by linarith
    calc N'' * (10 * (h * Q * m * (e2 * logFactor2) + h * Q * thirdSize + baseTerm2)) ≤ N'' * (80 * (h * (M * x ^ 6)))  :=
          mul_le_mul_of_nonneg_left hSumLe hNDoublePrimeNonneg
      _ ≤ M * (80 * (h * (M * x ^ 6))) := mul_le_mul_of_nonneg_right hNDoublePrimeLe (by linarith)
      _ = 80 * (h * (M ^ 2 * x ^ 6)) := by ring
      _ ≤ h * T ^ 2 / 10 ^ 9 := by linarith

end WeightedSizeBounds

theorem iteration_weighted_size_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ threshold7 : ℕ, ∀ weight9 : ℕ, threshold7 ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      ((N' : ℝ) * (h * (L * (r + 1) * N₀ * κ * (r + 1)) * m * (eq' * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * (r + 1)) * sizeBase C n (X₁ C n m r side E ε) + T ^ c) ≤ h * T / 2) ∧
      (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) ≤ h * T) ∧
      ((N'' : ℝ) * (10 * (h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * m * (eq₂ * Real.log 2) +
        h * (L * (r + 1) * N₀ * κ * N' * (r + 1)) * sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) + T ^ c)) ≤
        h * T ^ 2 / 10 ^ 9) := by
  intro C cp ϑ A₁ a c
  obtain ⟨x₀, hx₀⟩ := eventual_iteration_size_bounds C cp ϑ A₁ a
  refine ⟨max c ⌈2 * totalScaleExponent C A₁ a + 7⌉₊, ?_⟩
  intro weight9 hArg B
  refine ⟨max x₀ (10 ^ 11), ?_⟩
  intro x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw T h Y E ρ o ε U δ hW
  obtain ⟨-, -, -, -, hThetaPow4, -, -, -, hOneLeN, hParameterAux, hParameterLe, hParameterBound3, hOneLeP, hValid, hScaleAux14, -, -, hOneLe, hCx, hCfg⟩ :=
    hx₀ x (le_trans (le_max_left _ _) hx) η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃
      indexType2 upperScale xThird xFinal hw
  have hXLarge : (10 : ℝ) ^ 11 ≤ x := le_trans (le_max_right _ _) hx
  have x1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hXLarge
  have x0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one x1
  have hCNonneg : (0 : ℝ) ≤ C := le_trans zero_le_one h0.oneLeC
  have hp0 : 0 ≤ totalScaleExponent C A₁ a := by
    unfold totalScaleExponent baseExponent5
    have h1 : (0 : ℝ) ≤ max a 4 + 2 := by have := le_max_right a 4; linarith
    have h3 : (0 : ℝ) ≤ (scaleExponent4 C A₁ : ℝ) ^ 3 := by positivity
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 200) hCNonneg) h1) h3
    linarith [h0.twentyLeAOne]
  have hM1 : 1 ≤ x ^ totalScaleExponent C A₁ a := Real.one_le_rpow x1 hp0
  have hOneLeT : (1 : ℝ) ≤ T := (one_le_pow₀ x1).trans hW.hundred_le_T
  have hTermLeH : T ^ c ≤ h := (pow_le_pow_right₀ hOneLeT (le_of_max_le_left hArg)).trans hW.hPowLeH
  have hh : 0 ≤ h := le_trans (pow_nonneg (le_trans zero_le_one hOneLeT) c) hTermLeH
  have hSqMulPowLe : (x ^ totalScaleExponent C A₁ a) ^ 2 * x ^ 7 ≤ T := by
    have e1 : x ^ (2 * totalScaleExponent C A₁ a + 7) = (x ^ totalScaleExponent C A₁ a) ^ 2 * x ^ 7 := by
      rw [show 2 * totalScaleExponent C A₁ a + 7 = totalScaleExponent C A₁ a + totalScaleExponent C A₁ a + ((7 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_add x0, Real.rpow_add x0, Real.rpow_natCast]
      ring
    have e2 : x ^ (2 * totalScaleExponent C A₁ a + 7) ≤ x ^ ((⌈2 * totalScaleExponent C A₁ a + 7⌉₊ : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le x1 (Nat.le_ceil _)
    have hPowLe : x ^ ⌈2 * totalScaleExponent C A₁ a + 7⌉₊ ≤ x ^ weight9 := pow_le_pow_right₀ x1 (le_of_max_le_right hArg)
    rw [← e1]
    exact (e2.trans (Real.rpow_natCast x _).le).trans (hPowLe.trans hW.hundred_le_T)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos x0 _) h0.hNBound5
  have hn1 : (1 : ℝ) ≤ n := by
    have : n ≠ 0 := by rintro rfl; norm_num at hnpos
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hnx : (n : ℝ) ≤ x := by linarith
  have hMLeX : (m : ℝ) ≤ x := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h0.mLeN
    linarith
  have heq : (eq' : ℝ) ≤ x := by
    have : (eq' : ℝ) ≤ side := by rw [hw.eq_eq]; exact_mod_cast Nat.sub_le side (4 * n)
    linarith
  have hEqLeX : (eq₂ : ℝ) ≤ x := by
    have : (eq₂ : ℝ) ≤ eq' := by rw [hw.eqTwoEq]; exact_mod_cast Nat.sub_le eq' n
    linarith
  have hLogTwoNonneg : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hFactorLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hε0 : 0 ≤ ε := hW.hEpsNonneg3
  have hEpsLeOne : ε ≤ 1 := hW.epsBound.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num))
  have hn2 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 2
  have scaled_n_add_log_sq_le_kt : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ x1 (by norm_num)
  have hX1 : X₁ C n m r side E ε ≤ 4 * x ^ 4 := by
    unfold X₁
    have hRatioLeX : C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ x := by
      calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) ≤ C * (4 / cp) := mul_le_mul_of_nonneg_left hOneLe hCNonneg
        _ = 4 * C / cp := by ring
        _ ≤ x := hCfg
    have t0 : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
      mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
    have t1 : ε * n ≤ x := by
      calc ε * n ≤ 1 * x := mul_le_mul hEpsLeOne hnx (Nat.cast_nonneg n) zero_le_one
        _ = x := one_mul x
    have hSideLogLe : (side : ℝ) * Real.log 2 ≤ x :=
      (mul_le_of_le_one_right (Nat.cast_nonneg side) hFactorLeOne).trans hValid
    have t2 : ((side : ℝ) * Real.log 2) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hLogTwoNonneg) hSideLogLe 2
    have hEpsTermLe : ε * n * ((side : ℝ) * Real.log 2) ^ 2 ≤ x * x ^ 2 := mul_le_mul t1 t2 (sq_nonneg _) x0.le
    have hCube : x * x ^ 2 = x ^ 3 := by ring
    have hE : E ≤ x ^ 3 := hW.energy_le_cube.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hnx 3)
    have hOneLeXCube : 1 ≤ x ^ 3 := one_le_pow₀ x1
    have hb : E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 ≤ 4 * x ^ 3 := by linarith
    have hSumNonneg : 0 ≤ E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
      have := hW.energyNonneg; have := sq_nonneg (n : ℝ); linarith
    calc C * (((m : ℝ) + 1) / ((r : ℝ) + 1)) * (E + (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)
        ≤ x * (4 * x ^ 3) := mul_le_mul hRatioLeX hb hSumNonneg x0.le
      _ = 4 * x ^ 4 := by ring
  have hSizeBaseLe : ∀ X Z : ℝ, X ≤ Z → 0 ≤ Z → sizeBase C n X ≤ x * (Z + x ^ 2) := by
    intro X Z hXZ hZNonneg
    unfold sizeBase
    calc C * (X + (n : ℝ) ^ 2) ≤ C * (Z + x ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hCNonneg
      _ ≤ x * (Z + x ^ 2) := mul_le_mul_of_nonneg_right hCx (add_nonneg hZNonneg (sq_nonneg x))
  have hSecondLe4 : sizeBase C n (X₁ C n m r side E ε) ≤ 5 * x ^ 5 := by
    have h1 := hSizeBaseLe _ _ hX1 (mul_nonneg (by norm_num) (pow_nonneg x0.le 4))
    have h2 : x * (4 * x ^ 4 + x ^ 2) = 4 * x ^ 5 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 5 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hThirdLe : sizeBase C n (sizeBase C n (X₁ C n m r side E ε)) ≤ 6 * x ^ 6 := by
    have h1 := hSizeBaseLe _ _ hSecondLe4 (mul_nonneg (by norm_num) (pow_nonneg x0.le 5))
    have h2 : x * (5 * x ^ 5 + x ^ 2) = 5 * x ^ 6 + x ^ 3 := by ring
    have h3 : x ^ 3 ≤ x ^ 6 := pow_le_pow_right₀ x1 (by norm_num)
    linarith
  have hPN : (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) ≤ x ^ totalScaleExponent C A₁ a := by
    have := hOneLeP.trans hThetaPow4; push_cast at this; exact this
  have hOneLeNPrime : (1 : ℝ) ≤ N' := by exact_mod_cast hOneLeN
  have hP0 : (0 : ℝ) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) := by positivity
  have hP : (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ x ^ totalScaleExponent C A₁ a := by
    calc (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) ≤ (L : ℝ) * (r + 1) * N₀ * κ * (r + 1) * N' :=
          le_mul_of_one_le_right hP0 hOneLeNPrime
      _ = (L : ℝ) * (r + 1) * N₀ * κ * N' * (r + 1) := by ring
      _ ≤ x ^ totalScaleExponent C A₁ a := hPN
  exact WeightedSizeBounds.scaled_product_error_bounds h T (x ^ totalScaleExponent C A₁ a) x N' N'' _ _ m eq' eq₂ _ _ (T ^ c) (Real.log 2) hXLarge hM1 hSqMulPowLe hh
    hTermLeH (hParameterLe.trans hThetaPow4) (Nat.cast_nonneg _) hParameterBound3 (Nat.cast_nonneg _) hP hP0 hPN (by positivity) hMLeX
    (Nat.cast_nonneg _) heq (Nat.cast_nonneg _) hEqLeX (Nat.cast_nonneg _) hLogTwoNonneg hFactorLeOne hSecondLe4 hThirdLe

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
