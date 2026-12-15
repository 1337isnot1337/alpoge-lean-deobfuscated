/- Reading edition
Combines ceiling estimates, power comparisons, and eventual logarithmic bounds to control
the four iteration scales, repetition counts, side length, and index products.
-/

module
public import P.Zeta.I.IterationParametersAndErrorTerms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7

namespace ScaleGrowth

theorem rpow_nat_pow_eq_rpow_mul {x : ℝ} (hx : 0 ≤ x) (u : ℝ) (k : ℕ) : (x ^ u) ^ k = x ^ (u * k) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem mono {x : ℝ} (hx : 1 ≤ x) {p q : ℝ} (h : p ≤ q) : x ^ p ≤ x ^ q :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem mul_le_rpow_add {x A B p q : ℝ} (hx : 1 ≤ x) (hANonneg6 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ x ^ p)
    (hB : B ≤ x ^ q) : A * B ≤ x ^ (p + q) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0]
  exact mul_le_mul hA hB hB0 (le_trans hANonneg6 hA)

theorem mul_rpow_le_rpow_add_one {x c p : ℝ} (hx : 1 ≤ x) (hc : c ≤ x) : c * x ^ p ≤ x ^ (p + 1) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_one]
  have := Real.rpow_nonneg hx0.le p
  nlinarith

theorem nat_ceil_le_two_mul2 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)
  linarith

theorem one_le_nat_ceil_of_pos {y : ℝ} (hy : 0 < y) : 1 ≤ ⌈y⌉₊ :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy)

theorem ceil_rpow_le_rpow_add_one {x p : ℝ} (hx : 2 ≤ x) (hp : 0 ≤ p) : ((⌈x ^ p⌉₊ : ℕ) : ℝ) ≤ x ^ (p + 1) :=
  le_trans (nat_ceil_le_two_mul2 (Real.one_le_rpow (by linarith) hp)) (mul_rpow_le_rpow_add_one (by linarith) hx)

end ScaleGrowth

open ScaleGrowth

theorem eventual_log_power_bounds : ∀ K ϑ : ℝ, 0 < ϑ → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    K * Real.log x ^ 6 ≤ x ^ ϑ ∧ K ≤ Real.log x ∧ K * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
  intro K ϑ hThetaPos
  have h6 := isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) hThetaPos
  have h3 := isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (show (0 : ℝ) < 0.05 by norm_num)
  simp only [Real.rpow_natCast] at h6 h3
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have hLogPowBound := h6.bound hc
  have hXThirdEq := h3.bound hc
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e1 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (((hLogPowBound.and hXThirdEq).and eL).and e1)
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨⟨⟨hInnerLeft, hInnerRight⟩, bL⟩, hOuterBound⟩ := hx₁ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hOuterBound
  have hK : |K| / (|K| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6),
    abs_of_nonneg (Real.rpow_nonneg hx0.le ϑ)] at hInnerLeft
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 3),
    abs_of_nonneg (Real.rpow_nonneg hx0.le (0.05 : ℝ))] at hInnerRight
  have key : ∀ (v w : ℝ), 0 ≤ v → 0 ≤ w → v ≤ 1 / (|K| + 1) * w → K * v ≤ w := by
    intro v w hVNonneg hw hvw
    calc K * v ≤ |K| * v := mul_le_mul_of_nonneg_right (le_abs_self K) hVNonneg
      _ ≤ |K| * (1 / (|K| + 1) * w) := mul_le_mul_of_nonneg_left hvw (abs_nonneg K)
      _ = |K| / (|K| + 1) * w := by ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hK hw
      _ = w := one_mul w
  refine ⟨key _ _ (pow_nonneg hl 6) (Real.rpow_nonneg hx0.le ϑ) hInnerLeft, bL, ?_⟩
  have h5 := key _ _ (pow_nonneg hl 3) (Real.rpow_nonneg hx0.le _) hInnerRight
  calc K * x ^ (0.95 : ℝ) * Real.log x ^ 3 = x ^ (0.95 : ℝ) * (K * Real.log x ^ 3) := by ring
    _ ≤ x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

theorem rpow_le_rpow_of_pow_le {x T s k : ℝ} {weight9 : ℕ} (hT : x ^ weight9 ≤ T) (hx : 1 ≤ x) (hs : 0 < s) (hk : k ≤ weight9 * s) :
    x ^ k ≤ T ^ s := by
  have hx0 : 0 ≤ x := by linarith
  calc x ^ k ≤ x ^ ((weight9 : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le hx hk
    _ = (x ^ weight9) ^ s := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
    _ ≤ T ^ s := Real.rpow_le_rpow (pow_nonneg hx0 _) hT hs.le

namespace ScaleGrowth

theorem chain_exponent_bounds {C A₁ u k : ℝ} (hOneLeC16 : 1 ≤ C) (hA : 20 ≤ A₁) (hSixLeU : 6 ≤ u) (hKLarge2 : C + 2 * A₁ + 30 ≤ k) :
    1 ≤ u ∧ u ≤ u * k ∧ u * k ≤ u * k * k ∧ u * k * k ≤ u * k * k * (30 * k) ∧
    u * k * k * (30 * k) ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u * 25 + 1 + (A₁ * 2 + 1) ≤ u * k ∧ u * k * k * C ≤ u * k * k * (30 * k) ∧
    u * k * k * (25 * C) + 1 ≤ u * k * k * (30 * k) ∧
    u * k * k * C + (u * k * k * (25 * C) + 1) ≤ u * k * k * (30 * k) * C ∧
    u * k * k * (30 * k) * C * 2 + 1 ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u + 1 + (u * 25 + 1) + (A₁ * 2 + 1) + (u * k * k * (25 * C) + 1) + 1 ≤ u * k * k * (30 * k) ∧
    0 ≤ u * k * k ∧ 0 ≤ u * k * k * (25 * C) ∧ 0 ≤ u * k * k * (30 * k) * C * 2 := by
  have hKGe71 : 71 ≤ k := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hKNonneg : 0 ≤ k := by linarith
  have hSeventyOneKLeKSq : 71 * k ≤ k * k := mul_le_mul_of_nonneg_right hKGe71 hKNonneg
  have hSeventyOneKSqLeKCube : 71 * k ^ 2 ≤ k * k ^ 2 := mul_le_mul_of_nonneg_right hKGe71 (sq_nonneg k)
  have hKCubeNonneg : 0 ≤ k ^ 3 := pow_nonneg hKNonneg 3
  have h1 : u * (C + 2 * A₁ + 30) ≤ u * k := mul_le_mul_of_nonneg_left hKLarge2 hu0
  have h2 : 6 * A₁ ≤ u * A₁ := mul_le_mul_of_nonneg_right hSixLeU (by linarith)
  have h3 : 0 ≤ u * C := mul_nonneg hu0 (by linarith)
  have hUKNonneg : 0 ≤ u * k := mul_nonneg hu0 hKNonneg
  have h4 : u * k * 1 ≤ u * k * k := mul_le_mul_of_nonneg_left (by linarith) hUKNonneg
  have hP : 0 ≤ u * k * k := mul_nonneg hUKNonneg hKNonneg
  have h5 : u * k * k * 1 ≤ u * k * k * (30 * k) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h12 : 0 ≤ u * k ^ 3 := mul_nonneg hu0 hKCubeNonneg
  have h6 : 1 * (u * k ^ 3) ≤ C * (u * k ^ 3) := mul_le_mul_of_nonneg_right hOneLeC16 h12
  have h7 : u * k * k * C ≤ u * k * k * k := mul_le_mul_of_nonneg_left (by linarith) hP
  have hUSeventyOneLeUKCube : u * 71 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hu0
  have hSixKCubeLeUKCube : 6 * k ^ 3 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_right hSixLeU hKCubeNonneg
  have hOneLeUKSqC : 1 * 1 ≤ u * k * k * C := by
    have := mul_le_mul (show 1 ≤ u * k * k by linarith) hOneLeC16 zero_le_one hP
    linarith
  have hScaledUKSqCLe : u * k * k * C * 27 ≤ u * k * k * C * (30 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hUKSqCNonneg : 0 ≤ u * k * k * C := by linarith
  have hExpNonneg : 0 ≤ u * k * k * (25 * C) := mul_nonneg hP (by linarith)
  have hE : 0 ≤ u * k * k * (30 * k) * C := mul_nonneg (mul_nonneg hP (by linarith)) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hP, hExpNonneg, by linarith⟩

theorem small {C cp ϑ A₁ a x η : ℝ} {n m L side r : ℕ} (H : IterationInputBounds C cp ϑ A₁ a x η n m L side)
    (hrEq3 : r = ⌊cp * m / 2⌋₊) (hThousandLeX : 1000 ≤ x) (hLogBound7 : 2 * ((logTwoCeilMargin C : ℝ) + 7) + 2 ≤ Real.log x)
    (hPowSplit5 : (2 * ((logTwoCeilMargin C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x) :
    (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧ 2 * r ≤ n ∧ ((logTwoCeilMargin C : ℝ) + 7) * n ≤ side / 2 ∧
      ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hCastParamNonneg : (0 : ℝ) ≤ logTwoCeilMargin C := Nat.cast_nonneg _
  have hOneLeLogX : 1 ≤ Real.log x := by linarith
  have hOneLeLogMulLog : 1 * 1 ≤ Real.log x * Real.log x := mul_le_mul hOneLeLogX hOneLeLogX zero_le_one (by linarith)
  have hLogLeLogMulSq : Real.log x * 1 ≤ Real.log x * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hOneLeLogCube : 1 ≤ Real.log x ^ 3 := by linarith
  have hXRpowNonneg : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  have hOneLeXRpow : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 0 ≤ x ^ (0.95 : ℝ) * Real.log x ^ 3 := mul_nonneg hXRpowNonneg (by linarith)
  have hTwoXRpowLogCubeLeX : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
    have h' : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤
        (2 * ((logTwoCeilMargin C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
    linarith
  have hTwoXRpowLeX : 2 * x ^ (0.95 : ℝ) ≤ x := by
    have h' := mul_le_mul_of_nonneg_left hOneLeLogCube (show 0 ≤ 2 * x ^ (0.95 : ℝ) by linarith)
    linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) H.hNBound5
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos H.cpPos hn_pos) H.m_ge
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.mLeN
  have hCpLeOne : cp ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hn_pos
    linarith [H.m_ge]
  have hr : (r : ℝ) ≤ cp * m / 2 := by
    rw [hrEq3]
    exact Nat.floor_le (div_nonneg (mul_nonneg H.cpPos.le (Nat.cast_nonneg m)) (by norm_num))
  have hr' : cp * m / 2 < (r : ℝ) + 1 := by rw [hrEq3]; exact Nat.lt_floor_add_one _
  have hCpMulMLe : cp * m ≤ 1 * m := mul_le_mul_of_nonneg_right hCpLeOne (Nat.cast_nonneg m)
  have hTwoRLeN : (2 * r : ℝ) ≤ n := by linarith
  refine ⟨?_, by linarith [H.scaled_linear_term_le_fourth_pow], by exact_mod_cast hTwoRLeN, ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_right
      (show 2 * (n : ℝ) ≤ 2 * x ^ (0.95 : ℝ) by linarith [H.scaled_linear_term_le_fourth_pow]) (show 0 ≤ Real.log x ^ 3 by linarith)
    linarith [H.hSideLe]
  · have h' := mul_le_mul_of_nonneg_left
      (show 2 * ((logTwoCeilMargin C : ℝ) + 7) ≤ Real.log x ^ 3 by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [H.sideLower]
  · rw [div_le_div_iff₀ (by positivity) H.cpPos]
    linarith [mul_le_mul_of_nonneg_right hm1 H.cpPos.le, hr']

set_option maxHeartbeats 800000 in
theorem chain_parameter_and_product_bounds {C A₁ a x : ℝ} {L r N₀ κ N' N'' : ℕ} {indexType2 upperScale xThird xFinal : ℝ} (hOneLeC16 : 1 ≤ C) (hA : 20 ≤ A₁)
    (hThousandLeX : 1000 ≤ x) (hL : (L : ℝ) ≤ x ^ a) (hrx : (r : ℝ) + 1 ≤ x) (hN₀ : N₀ = firstScaleCeilPower a x)
    (hκ : κ = inverseErrorCeilSquare A₁ x) (hN' : N' = thirdScaleCeilPower C A₁ a x) (hNDoublePrimeLe : N'' = combinedScaleCeilSquare C A₁ a x) (hIdxDef : indexType2 = xFirst2 a x)
    (hSecondLow : upperScale = xSecond3 C A₁ a x) (hThirdLow : xThird = xThird3 C A₁ a x) (hXFinal : xFinal = xFinal2 C A₁ a x) :
    x ≤ indexType2 ∧ indexType2 ≤ upperScale ∧ upperScale ≤ xThird ∧ xThird ≤ xFinal ∧ xFinal ≤ x ^ totalScaleExponent C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ upperScale ∧
      xThird ^ C ≤ xFinal ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ xFinal ∧ (N'' : ℝ) ≤ x ^ totalScaleExponent C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ xFinal := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨u, hEqU⟩ : ∃ u, baseExponent5 a = u := ⟨_, rfl⟩
  obtain ⟨k, hK7⟩ : ∃ k : ℝ, (scaleExponent4 C A₁ : ℝ) = k := ⟨_, rfl⟩
  have hSixLeU : 6 ≤ u := by rw [← hEqU]; unfold baseExponent5; linarith [le_max_right a 4]
  have hau : a ≤ u := by rw [← hEqU]; unfold baseExponent5; linarith [le_max_left a 4]
  have hKLarge2 : C + 2 * A₁ + 30 ≤ k := by
    rw [← hK7]; unfold scaleExponent4; push_cast; linarith [Nat.le_ceil C, Nat.le_ceil A₁]
  obtain ⟨expPolyBase, E2, expPolyThird, expPolyFourth, expPolyFifth, E6, E7, E8, hExpPolyAux, hExpPolyBound, productTerm, hP0, hExpNonneg, hENonneg⟩ := chain_exponent_bounds hOneLeC16 hA hSixLeU hKLarge2
  have hExponentEq : totalScaleExponent C A₁ a = 200 * C * u * k ^ 3 + 2 * A₁ + 20 := by unfold totalScaleExponent; rw [hEqU, hK7]
  have e1 : indexType2 = x ^ u := by rw [hIdxDef, ← hEqU]; rfl
  have e2 : upperScale = x ^ (u * k) := by
    rw [hSecondLow]; unfold xSecond3 xFirst2; rw [rpow_nat_pow_eq_rpow_mul hx0.le, hEqU, hK7]
  have hXThirdEq : xThird = x ^ (u * k * k) := by
    rw [hThirdLow]; unfold xThird3 xSecond3 xFirst2; rw [rpow_nat_pow_eq_rpow_mul hx0.le, rpow_nat_pow_eq_rpow_mul hx0.le, hEqU, hK7]
  have hPowerForm : xFinal = x ^ (u * k * k * (30 * k)) := by
    rw [hXFinal]; unfold xFinal2 xThird3 xSecond3 xFirst2
    rw [rpow_nat_pow_eq_rpow_mul hx0.le, rpow_nat_pow_eq_rpow_mul hx0.le, rpow_nat_pow_eq_rpow_mul hx0.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat, hEqU, hK7]
  have hN0Eq : N₀ = ⌈x ^ (u * 25)⌉₊ := by
    rw [hN₀]; unfold firstScaleCeilPower xFirst2; rw [rpow_nat_pow_eq_rpow_mul hx0.le]; simp only [Nat.cast_ofNat, hEqU]
  have hKappaEqCeil : κ = ⌈x ^ (A₁ * 2)⌉₊ := by
    rw [hκ]; unfold inverseErrorCeilSquare; rw [Real.rpow_neg hx0.le, inv_inv, rpow_nat_pow_eq_rpow_mul hx0.le]
    simp only [Nat.cast_ofNat]
  have hN1Eq2 : N' = ⌈x ^ (u * k * k * (25 * C))⌉₊ := by
    rw [hN']; unfold thirdScaleCeilPower xThird3 xSecond3 xFirst2
    rw [rpow_nat_pow_eq_rpow_mul hx0.le, rpow_nat_pow_eq_rpow_mul hx0.le, ← Real.rpow_mul hx0.le, hEqU, hK7]
  have hN2Eq : N'' = ⌈(10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)) ^ 2⌉₊ := by
    rw [hNDoublePrimeLe]; unfold combinedScaleCeilSquare
    rw [← hN', ← hThirdLow, ← hXFinal, hXThirdEq, hPowerForm, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  have hN0Le2 : (N₀ : ℝ) ≤ x ^ (u * 25 + 1) := by rw [hN0Eq]; exact ceil_rpow_le_rpow_add_one hx2 (by linarith)
  have hKappaLeXPow : (κ : ℝ) ≤ x ^ (A₁ * 2 + 1) := by rw [hKappaEqCeil]; exact ceil_rpow_le_rpow_add_one hx2 (by linarith)
  have hN1Le2 : (N' : ℝ) ≤ x ^ (u * k * k * (25 * C) + 1) := by rw [hN1Eq2]; exact ceil_rpow_le_rpow_add_one hx2 hExpNonneg
  have hANonneg6 := Real.rpow_pos_of_pos hx0 (u * k * k * C)
  have hB0 := Real.rpow_pos_of_pos hx0 (u * k * k * (30 * k) * C)
  have hProdNonneg9 : 0 ≤ x ^ (u * k * k * C) * N' := mul_nonneg hANonneg6.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ u := mono hx1 expPolyBase
  · rw [e1, e2]; exact mono hx1 E2
  · rw [e2, hXThirdEq]; exact mono hx1 expPolyThird
  · rw [hXThirdEq, hPowerForm]; exact mono hx1 expPolyFourth
  · rw [hPowerForm, hExponentEq]; exact mono hx1 expPolyFifth
  · push_cast; rw [e2]
    exact le_trans (mul_le_rpow_add hx1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hN0Le2 hKappaLeXPow) (mono hx1 E6)
  · rw [hXThirdEq, hPowerForm, ← Real.rpow_mul hx0.le]; exact mono hx1 E7
  · rw [hKappaEqCeil]; exact one_le_nat_ceil_of_pos (Real.rpow_pos_of_pos hx0 _)
  · rw [hN1Eq2]; exact one_le_nat_ceil_of_pos (Real.rpow_pos_of_pos hx0 _)
  · rw [hN2Eq]; exact one_le_nat_ceil_of_pos (pow_pos (by linarith) 2)
  · rw [hPowerForm]; exact le_trans hN1Le2 (mono hx1 E8)
  · have hAN : x ^ (u * k * k * C) * N' ≤ x ^ (u * k * k * (30 * k) * C) :=
      le_trans (mul_le_rpow_add hx1 hANonneg6.le (Nat.cast_nonneg _) le_rfl hN1Le2) (mono hx1 hExpPolyAux)
    have hB : 10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C) ≤
        11 * x ^ (u * k * k * (30 * k) * C) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hB 2
    have hElevenXPowSq : (11 * x ^ (u * k * k * (30 * k) * C)) ^ 2 =
        121 * x ^ (u * k * k * (30 * k) * C * 2) := by
      rw [mul_pow, rpow_nat_pow_eq_rpow_mul hx0.le]; norm_num
    have hOneLeDoubleExpPow : 1 ≤ x ^ (u * k * k * (30 * k) * C * 2) := Real.one_le_rpow hx1 hENonneg
    have hc := Nat.ceil_lt_add_one
      (sq_nonneg (10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)))
    have hScaledPowerBound := mul_rpow_le_rpow_add_one (c := 122) (p := u * k * k * (30 * k) * C * 2) hx1 (by linarith)
    rw [hN2Eq, hExponentEq]
    exact le_trans (by linarith) (le_trans hScaledPowerBound (mono hx1 hExpPolyBound))
  · push_cast
    rw [hPowerForm]
    have hLLeXPowU : (L : ℝ) ≤ x ^ u := le_trans hL (mono hx1 hau)
    have hr1 : (r : ℝ) + 1 ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hrx
    have s1 := mul_le_rpow_add hx1 (Nat.cast_nonneg _) (by positivity) hLLeXPowU hr1
    have s2 := mul_le_rpow_add hx1 (by positivity) (Nat.cast_nonneg _) s1 hN0Le2
    have hProductBoundLeft := mul_le_rpow_add hx1 (by positivity) (Nat.cast_nonneg _) s2 hKappaLeXPow
    have hProductBoundRight := mul_le_rpow_add hx1 (by positivity) (Nat.cast_nonneg _) hProductBoundLeft hN1Le2
    have hProductBoundWithR := mul_le_rpow_add hx1 (by positivity) (by positivity) hProductBoundRight hr1
    exact le_trans hProductBoundWithR (mono hx1 productTerm)

end ScaleGrowth

theorem eventual_iteration_size_bounds : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), IterationInputBounds C cp ϑ A₁ a x η n m L side →
    ∀ (fixedBound A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (indexType2 upperScale xThird xFinal : ℝ),
    ParameterIdentities C cp A₁ a x η n m side fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal →
      x ≤ indexType2 ∧ indexType2 ≤ upperScale ∧ upperScale ≤ xThird ∧ xThird ≤ xFinal ∧ xFinal ≤ x ^ totalScaleExponent C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ upperScale ∧
      xThird ^ C ≤ xFinal ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ xFinal ∧ (N'' : ℝ) ≤ x ^ totalScaleExponent C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ xFinal ∧ (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧
      2 * r ≤ n ∧ ((logTwoCeilMargin C : ℝ) + 7) * n ≤ side / 2 ∧ ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp ∧ C ≤ x ∧
      4 * C / cp ≤ x := by
  intro C cp ϑ A₁ a
  obtain ⟨logThreshold, hxL⟩ := eventual_log_power_bounds (2 * ((logTwoCeilMargin C : ℝ) + 7) + 2) 1 one_pos
  refine ⟨max (max 1000 C) (max (4 * C / cp) logThreshold), ?_⟩
  intro x hx η n m L side H fixedBound A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ indexType2 upperScale xThird xFinal W
  have hThousandLeX : 1000 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hCLeX : C ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hRatioLeX : 4 * C / cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  obtain ⟨-, hLogBound7, hPowSplit5⟩ := hxL x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  obtain ⟨hSmallFirst, hSmallSecond, hSmallThird, hSmallFourth, hSmallFifth⟩ := ScaleGrowth.small H W.r_eq hThousandLeX hLogBound7 hPowSplit5
  have hrx : (r : ℝ) + 1 ≤ x := by
    have h2 : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast hSmallThird
    push_cast at h2
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨g1, gAux, hGConstruction, hG1Nonneg, hG1Le, hG1Meas, hG1Supp, hG1Int, hG1Norm, hG1Eq, hG1Lower, hG1Upper, hGFinal⟩ :=
    ScaleGrowth.chain_parameter_and_product_bounds H.oneLeC H.twentyLeAOne hThousandLeX H.hLLe5 hrx W.hNEq5 W.hKeyEq W.nPrimeEq W.nDoublePrimeEq W.xFirstEq W.xSecondEq
      W.xThirdEq W.xFinalEq
  exact ⟨g1, gAux, hGConstruction, hG1Nonneg, hG1Le, hG1Meas, hG1Supp, hG1Int, hG1Norm, hG1Eq, hG1Lower, hG1Upper, hGFinal, hSmallFirst, hSmallSecond, hSmallThird, hSmallFourth,
    hSmallFifth, hCLeX, hRatioLeX⟩

end ZetaTheory.DefectVanishesOn.BlockApproximation.ParameterBounds7
