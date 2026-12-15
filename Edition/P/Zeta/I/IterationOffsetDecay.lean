/- Reading edition
Bounds four successive propagated offsets using a common small parameter, obtaining decay
of order T^(−3/5) at intermediate stages and T^(−13/20) at the last.
-/

module
public import P.Zeta.I.IterationScaleGrowthBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

private theorem four_stage_small_power_bounds {y a b c d o : ℝ} (hy0 : 0 < y) (hy : y ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha : a * y ≤ 1) (hbNonneg2 : 0 ≤ b) (hb : b * y ≤ 1) (hc0 : 0 ≤ c) (hc : c * y ≤ 1) (hdNonneg : 0 ≤ d)
    (hd : d * y ≤ 1) (ho : o ≤ y ^ 140) :
    a * o + y ^ 180 ≤ y ^ 120 ∧
    b * (a * o + y ^ 180) + y ^ 180 ≤ y ^ 120 / 2 ∧
    c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ y ^ 120 ∧
    10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ y ^ 130 := by
  have hy1 : y ≤ 1 := by linarith
  have hp : ∀ m n : ℕ, m ≤ n → y ^ n ≤ y ^ m := fun m n h => pow_le_pow_of_le_one hy0.le hy1 h
  have hpos : ∀ n : ℕ, 0 ≤ y ^ n := fun n => pow_nonneg hy0.le n
  have hYPowLeHundredth : ∀ n : ℕ, 1 ≤ n → y ^ n ≤ 1 / 100 := fun n hn => (hp 1 n hn).trans (by rw [pow_one]; exact hy)
  have hK : a * o + y ^ 180 ≤ 2 * y ^ 139 := by
    have h1 : a * o ≤ y ^ 139 := by
      calc a * o ≤ a * y ^ 140 := mul_le_mul_of_nonneg_left ho ha0
        _ = (a * y) * y ^ 139 := by ring
        _ ≤ 1 * y ^ 139 := mul_le_mul_of_nonneg_right ha (hpos 139)
        _ = y ^ 139 := one_mul _
    have h2 := hp 139 180 (by norm_num)
    linarith
  have hU : b * (a * o + y ^ 180) + y ^ 180 ≤ 3 * y ^ 138 := by
    have h1 : b * (a * o + y ^ 180) ≤ 2 * y ^ 138 := by
      calc b * (a * o + y ^ 180) ≤ b * (2 * y ^ 139) := mul_le_mul_of_nonneg_left hK hbNonneg2
        _ = 2 * ((b * y) * y ^ 138) := by ring
        _ ≤ 2 * (1 * y ^ 138) := by
          have := mul_le_mul_of_nonneg_right hb (hpos 138)
          linarith
        _ = 2 * y ^ 138 := by ring
    have h2 := hp 138 180 (by norm_num)
    linarith
  have hS : c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ 5 * y ^ 137 := by
    have h2 := hp 138 180 (by norm_num)
    calc c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) ≤ c * (5 * y ^ 138) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ = 5 * ((c * y) * y ^ 137) := by ring
      _ ≤ 5 * (1 * y ^ 137) := by
          have := mul_le_mul_of_nonneg_right hc (hpos 137)
          linarith
      _ = 5 * y ^ 137 := by ring
  have hF : 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180) ≤ 60 * y ^ 136 := by
    have h2 := hp 137 180 (by norm_num)
    calc 10 * d * (c * (b * (a * o + y ^ 180) + y ^ 180 + 2 * y ^ 180) + y ^ 180)
        ≤ 10 * d * (6 * y ^ 137) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 60 * ((d * y) * y ^ 136) := by ring
      _ ≤ 60 * (1 * y ^ 136) := by
          have := mul_le_mul_of_nonneg_right hd (hpos 136)
          linarith
      _ = 60 * y ^ 136 := by ring
  have hYPowSplitNineteen : y ^ 139 = y ^ 19 * y ^ 120 := by ring
  have hYPowSplitEighteen : y ^ 138 = y ^ 18 * y ^ 120 := by ring
  have hYPowSplitSeventeen : y ^ 137 = y ^ 17 * y ^ 120 := by ring
  have hPowerIdentity4 : y ^ 136 = y ^ 6 * y ^ 130 := by ring
  have hProd19 := mul_le_mul_of_nonneg_right (hYPowLeHundredth 19 (by norm_num)) (hpos 120)
  have hProd18 := mul_le_mul_of_nonneg_right (hYPowLeHundredth 18 (by norm_num)) (hpos 120)
  have hProd17 := mul_le_mul_of_nonneg_right (hYPowLeHundredth 17 (by norm_num)) (hpos 120)
  have hSixthPowMulBound := mul_le_mul_of_nonneg_right (hYPowLeHundredth 6 (by norm_num)) (hpos 130)
  have hPos120 := hpos 120
  have hPos130 := hpos 130
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hYPowSplitNineteen] at hK; linarith
  · rw [hYPowSplitEighteen] at hU; linarith
  · rw [hYPowSplitSeventeen] at hS; linarith
  · rw [hPowerIdentity4] at hF; linarith

theorem iteration_offset_decay_bounds : ∀ (C cp ϑ A₁ a : ℝ) (c : ℕ), ∃ kMin : ℕ, ∀ weight9 : ℕ, kMin ≤ weight9 → ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
    ∀ (T h Y E ρ o ε U δ : ℝ), AmbientScaleBounds weight9 B x a n T h Y E ρ o ε U δ →
      (errorBound6 N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (errorTerm16 C r N₀ κ T o ≤ T ^ (-(6 / 10 : ℝ)) / 2) ∧
      (hZeroMem2 C r N₀ κ N' T o ≤ T ^ (-(6 / 10 : ℝ))) ∧
      (10 * Real.sqrt N'' * (hZeroMem2 C r N₀ κ N' T o + T ^ (-(9 / 10 : ℝ))) ≤ T ^ (-(13 / 20 : ℝ))) := by
  intro C cp ϑ A₁ a c
  refine ⟨⌈100 * totalScaleExponent C A₁ a⌉₊ + 600, ?_⟩
  intro weight9 hThreshold B
  obtain ⟨x₁, hx₁⟩ := eventual_iteration_size_bounds C cp ϑ A₁ a
  refine ⟨max x₁ 100, ?_⟩
  intro x hx η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw T h Y E ρ o ε U δ hW
  obtain ⟨-, h12, h23, hThreeLtFour, hPrimeScaleLeB, hSixthBound, -, -, -, -, hN', hNPrime, -, -, hnx, hTwoPos, -, -, hCx, -⟩ :=
    hx₁ x (le_of_max_le_left hx) η n m L side h0 fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal hw
  have hHundredLeX : (100 : ℝ) ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have hSixHundredLeThreshold : (600 : ℝ) ≤ weight9 := by exact_mod_cast (show 600 ≤ weight9 by omega)
  have hScaledActionLeThreshold : 100 * totalScaleExponent C A₁ a ≤ weight9 :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈100 * totalScaleExponent C A₁ a⌉₊ ≤ weight9 by omega))
  have hT := hW.hundred_le_T
  have hOneLeT : 1 ≤ T := le_trans (one_le_pow₀ hx1) hT
  have hTNonneg : 0 ≤ T := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = T ^ (1 / 200 : ℝ) := ⟨_, rfl⟩
  have hSPos : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by linarith) _
  have hP : x ^ totalScaleExponent C A₁ a ≤ s ^ 2 := by
    have h1 := rpow_le_rpow_of_pow_le (s := 1 / 100) hT hx1 (by norm_num) (show totalScaleExponent C A₁ a ≤ weight9 * (1 / 100) by linarith)
    have h2 : s ^ 2 = T ^ (1 / 100 : ℝ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hTNonneg]; norm_num
    rw [h2]; exact h1
  have hxs : (100 : ℝ) ≤ s := by
    have h1 := rpow_le_rpow_of_pow_le (k := 1) (s := 1 / 200) hT hx1 (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1
    rw [hs]; linarith
  have hx3 : x ^ 3 ≤ s := by
    have h1 := rpow_le_rpow_of_pow_le (k := ((3 : ℕ) : ℝ)) (s := 1 / 200) hT hx1 (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    rw [hs]; exact h1
  have key : ∀ u : ℝ, u ≤ s → u * s⁻¹ ≤ 1 := by
    intro u hu
    rw [← mul_inv_cancel₀ hSPos.ne']
    exact mul_le_mul_of_nonneg_right hu (inv_nonneg.2 hSPos.le)
  have hsq : ∀ v : ℝ, v ≤ s ^ 2 → Real.sqrt v ≤ s := fun v hVLeSSq =>
    (Real.sqrt_le_sqrt hVLeSSq).trans_eq (Real.sqrt_sq hSPos.le)
  have hNZeroKappaLeSq : ((N₀ : ℝ) * κ) ≤ s ^ 2 := by
    push_cast at hSixthBound; linarith
  have hNPrimeLeSSq : (N' : ℝ) ≤ s ^ 2 := by linarith
  have hNDoublePrimeLeSq : (N'' : ℝ) ≤ s ^ 2 := by linarith
  have hrx : (r : ℝ) ≤ x := by
    have : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast hTwoPos
    push_cast at this
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have hBaseBound := h0.oneLeC
  have hb : C * (r : ℝ) ^ 2 ≤ s := by
    have h1 : C * (r : ℝ) ^ 2 ≤ x * x ^ 2 :=
      mul_le_mul hCx (pow_le_pow_left₀ (Nat.cast_nonneg r) hrx 2) (by positivity) (by linarith)
    have h2 : x * x ^ 2 = x ^ 3 := by ring
    linarith
  have hTNegPowEqInvSPow : ∀ (k : ℕ) (q : ℝ), q = k / 200 → T ^ (-q) = s⁻¹ ^ k := by
    intro k q hq
    rw [hq, inv_pow, ← Real.rpow_natCast, hs, ← Real.rpow_mul hTNonneg,
      show (1 / 200 : ℝ) * k = k / 200 by ring, Real.rpow_neg hTNonneg]
  have hPowerIdentity4 := hTNegPowEqInvSPow 120 (6 / 10) (by norm_num)
  have hNegSevenTenths := hTNegPowEqInvSPow 140 (7 / 10) (by norm_num)
  have hNegNineTenths := hTNegPowEqInvSPow 180 (9 / 10) (by norm_num)
  have hNegThirteenTwentieths := hTNegPowEqInvSPow 130 (13 / 20) (by norm_num)
  have ho := hW.scaled_neg_pow_le_neg_pow
  rw [hNegSevenTenths] at ho
  have hy : s⁻¹ ≤ 1 / 100 := by
    calc s⁻¹ = 1 / s := (one_div s).symm
      _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hxs
  simp only [hZeroMem2, errorTerm16, errorBound6]
  rw [hPowerIdentity4, hNegNineTenths, hNegThirteenTwentieths]
  exact four_stage_small_power_bounds (inv_pos.2 hSPos) hy (Real.sqrt_nonneg _) (key _ (hsq _ hNZeroKappaLeSq))
    (mul_nonneg (by linarith) (by positivity)) (key _ hb) (Real.sqrt_nonneg _) (key _ (hsq _ hNPrimeLeSSq))
    (Real.sqrt_nonneg _) (key _ (hsq _ hNDoublePrimeLeSq)) ho

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
