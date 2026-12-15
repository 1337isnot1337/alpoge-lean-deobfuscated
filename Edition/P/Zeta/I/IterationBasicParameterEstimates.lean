/- Reading edition
Collects eventual bounds on the ambient scales, valuation threshold, approximation error,
and products involving the layer count and logarithm of T.
-/

module
public import P.Zeta.I.IterationParametersAndErrorTerms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

set_option maxHeartbeats 800000 in
theorem iteration_basic_parameter_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ threshold9 : ℕ, ∀ weight9 : ℕ, threshold9 ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      (1 ≤ x) ∧
      (100 ≤ T) ∧
      (1 ≤ h) ∧
      (c * Real.log (h * T) ≤ n / 100) ∧
      (c * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20) ∧
      (1 ≤ r) ∧
      (r < m) ∧
      (cp * m ≤ 3 * r) ∧
      (m ≤ n) ∧
      (x ^ (-A₁) ≤ 1 / 10) ∧
      (κ = ⌈(x ^ (-A₁))⁻¹ ^ 2⌉₊) ∧
      (k₀ ≤ 0) ∧
      (1 ≤ N₀) ∧
      (ρ ≤ indexType2) ∧
      (ε ≤ 1 / 4) ∧
      (o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (T ^ (1 / 1000 : ℝ) / 10 ≤ U) ∧
      (U ≤ T ^ (1 / 1000 : ℝ) / 2) ∧
      (C * ε + ninthRootIterationError T ≤ 1) ∧
      ((120 : ℝ) ≤ T ^ (1 / 100 : ℝ)) ∧
      (C ^ 2 * (r + 1) ≤ fixedBound * r) ∧
      (C * Real.sqrt (r + 1) * Real.log T ≤ x) := by
  intro C cp ϑ A₁ a c
  refine ⟨1, ?_⟩
  intro weight9 hExponent B
  have e1 : ∀ᶠ T : ℝ in Filter.atTop, (120 : ℝ) ≤ T ^ (1 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).eventually_ge_atTop 120
  have e2 : ∀ᶠ T : ℝ in Filter.atTop, ninthRootIterationError T < 1 / 2 :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 / 3) ^ 9)).eventually
      (gt_mem_nhds (by norm_num))
  have hEventuallyLogTLe : ∀ᶠ T : ℝ in Filter.atTop, (c : ℝ) * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
    have hb := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).const_mul_left
      (c : ℝ)).bound (by norm_num : (0 : ℝ) < 1 / 20)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with T hT h1
    simp only [Real.norm_eq_abs] at hT
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hT
    linarith [le_abs_self ((c : ℝ) * Real.log T)]
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (100 : ℝ)).and (e1.and (e2.and hEventuallyLogTLe)))
  by_cases hpos : 0 < ϑ ∧ 0 < cp
  swap
  · refine ⟨0, ?_⟩
    intro x _ η n m L side h0
    exact absurd ⟨h0.thetaPos, h0.cpPos⟩ hpos
  obtain ⟨cp2, hcp⟩ := hpos
  have hEventuallyScaledLogLe : ∀ᶠ x : ℝ in Filter.atTop, (c : ℝ) * (|B| * Real.log x) ≤ x ^ ϑ / 100 := by
    have hb := ((isLittleO_log_rpow_atTop cp2).const_mul_left ((c : ℝ) * |B|)).bound
      (by norm_num : (0 : ℝ) < 1 / 100)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
    simp only [Real.norm_eq_abs] at hx
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    linarith [le_abs_self ((c : ℝ) * |B| * Real.log x)]
  have hEventuallyLogLeSqrt : ∀ᶠ x : ℝ in Filter.atTop, C * (|B| * Real.log x) ≤ Real.sqrt x := by
    have hb := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_left
      (C * |B|)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hb, Filter.eventually_ge_atTop (1 : ℝ)] with x hx h1
    simp only [Real.norm_eq_abs] at hx
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    rw [Real.sqrt_eq_rpow]
    linarith [le_abs_self (C * |B| * Real.log x)]
  have hEventuallySixLe : ∀ᶠ x : ℝ in Filter.atTop, (6 : ℝ) ≤ cp * (cp * x ^ ϑ) :=
    (((tendsto_rpow_atTop cp2).const_mul_atTop hcp).const_mul_atTop hcp).eventually_ge_atTop 6
  have exp_product_eq_of_add_eq : ∀ᶠ x : ℝ in Filter.atTop, 2 * C + 2 ≤ x ^ ϑ :=
    (tendsto_rpow_atTop cp2).eventually_ge_atTop (2 * C + 2)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp
    (hEventuallyScaledLogLe.and (hEventuallyLogLeSqrt.and (hEventuallySixLe.and (exp_product_eq_of_add_eq.and (Filter.eventually_ge_atTop (max T₀ 10))))))
  refine ⟨x₁, ?_⟩
  intro x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hW
    T h Y E ρ o ε U δ hH
  obtain ⟨f1, f2, hFactorialScale, hConstraint, hThresholdLeX⟩ := hx₁ x hx
  have hx1 : 1 ≤ x := h0.oneLeX
  have hx0 : 0 < x := by linarith
  have hTenLeX : 10 ≤ x := (le_max_right _ _).trans hThresholdLeX
  have hC : 1 ≤ C := h0.oneLeC
  have hOneLeExponent : 1 ≤ weight9 := hExponent
  have hXLeT : x ≤ T := by
    have : x ≤ x ^ weight9 := by
      first
        | exact le_self_pow₀ hx1 (by omega)
        | exact le_self_pow hx1 (by omega)
    exact this.trans hH.hundred_le_T
  obtain ⟨t1, t2, hTConstraint, hTSpec⟩ := hT₀ T (((le_max_left _ _).trans hThresholdLeX).trans hXLeT)
  have hOneLeT : 1 ≤ T := by linarith
  have hOneLeH : 1 ≤ h := (one_le_pow₀ hOneLeT).trans hH.hPowLeH
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hOneLeHT : 1 ≤ h * T := by nlinarith
  have hLogHTNonneg : 0 ≤ Real.log (h * T) := Real.log_nonneg hOneLeHT
  have hLogHTLe : Real.log (h * T) ≤ |B| * Real.log x := by
    have h1 := hH.betaLogLe
    have hOneLeExponentCast : (1 : ℝ) ≤ weight9 := by exact_mod_cast hOneLeExponent
    nlinarith [mul_nonneg (sub_nonneg.2 hOneLeExponentCast) hLogHTNonneg,
      mul_le_mul_of_nonneg_right (le_abs_self B) hLogXNonneg]
  have hLogTLeLogHT : Real.log T ≤ Real.log (h * T) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg hOneLeT
  have hn : x ^ ϑ ≤ n := h0.hNBound5
  have hn2 : 2 * C + 2 ≤ (n : ℝ) := hConstraint.trans hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h0.mLeN
  have hCpLeOne : cp ≤ 1 :=
    le_of_mul_le_mul_right (by linarith [h0.m_ge] : cp * n ≤ 1 * n) hnpos
  have hSixLeCpM : 6 ≤ cp * m := by
    have h1 : cp * x ^ ϑ ≤ m :=
      (mul_le_mul_of_nonneg_left hn hcp.le).trans h0.m_ge
    exact hFactorialScale.trans (mul_le_mul_of_nonneg_left h1 hcp.le)
  have hSixLeM : (6 : ℝ) ≤ m := by nlinarith
  have hThreeLeR : 3 ≤ r := by
    rw [hW.r_eq]
    apply Nat.le_floor
    push_cast
    linarith
  have hThreeLeRCast : (3 : ℝ) ≤ r := by exact_mod_cast hThreeLeR
  have hRLeHalfCpM : (r : ℝ) ≤ cp * m / 2 := by
    rw [hW.r_eq]
    exact Nat.floor_le (by linarith)
  have hHalfCpMLtRSucc : cp * m / 2 < (r : ℝ) + 1 := by
    rw [hW.r_eq]
    exact Nat.lt_floor_add_one _
  have hRCastLtM : (r : ℝ) < m := by nlinarith
  have hrm : r < m := by exact_mod_cast hRCastLtM
  have hRAddOneLeX : (r : ℝ) + 1 ≤ x := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hrm
    have h2 : x ^ (0.95 : ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    push_cast at h1
    linarith [h0.scaled_linear_term_le_fourth_pow]
  have hxA : x ^ (-A₁) ≤ 1 / 10 := by
    rw [Real.rpow_neg hx0.le]
    have h1 : (10 : ℝ) ≤ x ^ A₁ := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [h0.twentyLeAOne] : (1 : ℝ) ≤ A₁)
      rw [Real.rpow_one] at this
      linarith
    rw [one_div]
    first
      | exact inv_anti₀ (by norm_num) h1
      | exact hPowComparison (by norm_num) h1
  have hη : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h0.hEtaLower6
  have hnn : (n : ℝ) ^ (-(2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hnpos.le, Real.rpow_two]
  have hε2 : ε * (n : ℝ) ^ 2 ≤ 1 := by
    have h1 := hH.epsBound
    rw [hnn] at h1
    calc ε * (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (pow_pos hnpos 2).ne'
  have h2C : 2 * C ≤ (n : ℝ) ^ 2 := by nlinarith
  have hCEpsLeHalf : C * ε ≤ 1 / 2 := by
    have h1 : C * (2 * (C * ε)) ≤ C * 1 :=
      calc C * (2 * (C * ε)) = (C * ε) * (2 * C) := by ring
        _ ≤ (C * ε) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2C (mul_nonneg (by linarith) hH.hEpsNonneg3)
        _ = C * (ε * (n : ℝ) ^ 2) := by ring
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hε2 (by linarith)
    have := le_of_mul_le_mul_left h1 (by linarith)
    linarith
  refine ⟨hx1, t1, hOneLeH, ?_, hTSpec, by omega, hrm, by linarith, h0.mLeN, hxA, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hH.hULe6, by linarith, t2, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hLogHTLe (Nat.cast_nonneg c)
    linarith
  · rw [hW.hKeyEq]
    rfl
  · rw [hW.k₀_eq]
    have hq : Real.log (x ^ (-A₁)) / η ≤ 0 := by
      have hl : Real.log (x ^ (-A₁)) ≤ 0 :=
        Real.log_nonpos (Real.rpow_nonneg hx0.le _) (by linarith)
      rw [div_le_iff₀ hη]
      linarith
    have : ⌊Real.log (x ^ (-A₁)) / η⌋ < 1 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  · rw [hW.hNEq5]
    have hp : (0 : ℝ) < xFirst2 a x ^ 25 := pow_pos (Real.rpow_pos_of_pos hx0 _) 25
    have := Nat.ceil_pos.mpr hp
    unfold firstScaleCeilPower
    omega
  · rw [hW.xFirstEq]
    unfold xFirst2 baseExponent5
    exact hH.hRhoLeIdx.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [le_max_left a 4]))
  · have h4 : (4 : ℝ) ≤ n := by linarith
    have hSixteenLeNSq : (16 : ℝ) ≤ (n : ℝ) ^ 2 :=
      calc (16 : ℝ) = 4 ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
    linarith [mul_le_mul_of_nonneg_left hSixteenLeNSq hH.hEpsNonneg3]
  · exact hH.scaled_neg_pow_le_neg_pow.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
  · linarith [hH.hULower8, Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ T) (1 / 1000 : ℝ)]
  · have hCf : 100 * C ^ 4 ≤ fixedBound := by
      rw [hW.squareSiteEq]
      unfold squareSite2
      have h1 : 0 ≤ 1 / cp := by positivity
      have h2 : (0 : ℝ) ≤ (logTwoCeilMargin C : ℝ) := Nat.cast_nonneg _
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 100 * C ^ 4) h1]
    have hCSqLeFourth : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC (by norm_num)
    have hr0 : (0 : ℝ) ≤ r := by linarith
    linarith [mul_le_mul_of_nonneg_right hCf hr0, mul_le_mul_of_nonneg_right hCSqLeFourth hr0,
      mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ r) (sq_nonneg C),
      mul_nonneg (sq_nonneg C) hr0, mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ C) 4) hr0]
  · have hs : Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt x := Real.sqrt_le_sqrt hRAddOneLeX
    have hCLogTLeSqrtX : C * Real.log T ≤ Real.sqrt x :=
      (mul_le_mul_of_nonneg_left (hLogTLeLogHT.trans hLogHTLe) (by linarith)).trans f2
    calc C * Real.sqrt ((r : ℝ) + 1) * Real.log T
        = Real.sqrt ((r : ℝ) + 1) * (C * Real.log T) := by ring
      _ ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul hs hCLogTLeSqrtX (mul_nonneg (by linarith) hLogTNonneg) (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx0.le

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
