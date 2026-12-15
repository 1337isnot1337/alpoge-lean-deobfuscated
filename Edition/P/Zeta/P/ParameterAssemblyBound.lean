/- Reading edition
Combines a long list of scale constraints to produce an exponent under which a normalized
quantity is bounded by explicit terms involving ε, √ϖ, η^(1/4) and T^(−1/300).
-/

module

public import P.Zeta.C.ConeDistanceErrorBudget
public import P.Zeta.S.SplitSlopeErrorAssembly
public import P.Zeta.L.LogarithmicRadiusErrorBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.SplitSlopeEstimates

set_option maxHeartbeats 800000 in
theorem exists_parameter_assembly_bound (C : ℝ) (scaleExponent3 cN : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {T Θ h η ϖ J o ε deltaR R D z ℓ Hn errorTerm11 A errorFactor : ℝ} {t : ℝ≥0} {k M m a : ℕ},
    100 ≤ Real.log T → Real.log T ≤ Θ → Θ ^ c ≤ T → T ^ c ≤ h → T ^ c ≤ (t : ℝ) → (t : ℝ) ≤ h →
    16 * h ≤ k * (t : ℝ) → 3 ≤ k → (k : ℝ) ≤ T ^ (1 / 1000 : ℝ) →
    T ^ (-(1 / 2 : ℝ)) ≤ η → η ≤ Θ ^ (-(c : ℝ)) →
    4 ≤ J → J ≤ T → 0 ≤ ϖ → ϖ ^ 2 = 10 * Real.log J / J → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    0 ≤ o → o ≤ T ^ (-(1 / 2 : ℝ)) → 0 ≤ deltaR → deltaR ≤ T⁻¹ → 0 ≤ ε → ε ≤ 1 →
    1 ≤ M → (M : ℝ) * z ≤ T ^ (1 / 1000 : ℝ) → 1 ≤ z → z ≤ Θ → (m : ℝ) ≤ Θ →
    0 ≤ R → R / Real.sqrt M ≤ Θ → 1 ≤ ℓ → ℓ ≤ Θ → 1 ≤ Hn → Real.log (2 * Hn) ≤ Θ →
    0 ≤ errorTerm11 → errorTerm11 ≤ 1 → 1 / 2 ≤ A → A ≤ 1 → 0 ≤ errorFactor → 1 ≤ a → a ≤ 2 →
    ∃ b R₀ : ℕ, 1 ≤ b ∧ b ∣ R₀ ∧
      (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) ≤ R₀ ∧
      (R₀ : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (M * z) * ℓ + 6) ∧
      R₀ / (t : ℝ) + o + 3 * deltaR + 5 / t + 300 * Real.sqrt (M * z) * ℓ ≤ R + 600 * Real.sqrt (M * z) * ℓ ∧
      ∀ (quantity gramDefect η' S S' errorTerm2 : ℝ),
        quantity ≤ k * t * (D + errorTerm2) →
        gramDefect ≤ (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + errorTerm11) * Real.sqrt M)) - η') * η' +
          (k * ((t : ℝ) * (Real.sqrt S + (ε + 2 * ϖ + errorTerm11) * Real.sqrt M)) - η') ^ 2 / (2 * k) →
        0 ≤ η' →
        k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11)) * Real.sqrt M) ≤ η' →
        3 / 4 * Real.sqrt S ≤ Real.sqrt S' → Real.sqrt S' ≤ Real.sqrt S → S ≤ m * M →
        k * t * (S - S') / 2 ≤ A * h * errorFactor + 2 * h * η * M →
        (quantity + Real.log a * gramDefect +
                 12 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) *
                   (2 * ((t : ℝ) * (o + 3 * deltaR) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M +
                     Real.sqrt (errorBudget2 scaleExponent3 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T) / ⌊T ^ (1 / 100 : ℝ)⌋₊) + b) +
                 4 * R₀ * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) * errorBudget2 scaleExponent3 Θ M ⌊T ^ (1 / 100 : ℝ)⌋₊ h ϖ t T /
                   ((⌊T ^ (1 / 100 : ℝ)⌋₊ : ℝ) * b) +
                 C * k * (2 * R₀ : ℕ) ^ 2 * Real.log (Real.exp 1 * k) +
                 C * k ^ 2 * (2 * R₀ : ℕ) * Real.log (2 * a * ⌈Hn⌉₊ * k * (2 * R₀ : ℕ))) / (k * t) ≤
          D + errorTerm2 + A * h * errorFactor * Real.log a +
            M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11) + t + Real.sqrt (k * (k * t) * h * ϖ) +
              (k * t + h) * T ^ (-(1 / 300 : ℝ))) := by
  obtain ⟨absCeil, hAbsLeCeil⟩ : ∃ n : ℕ, |C| ≤ n := ⟨⌈|C|⌉₊, Nat.le_ceil _⟩
  refine ⟨3000 * (scaleExponent3 + cN + absCeil + 20), fun c hc => ?_⟩
  intro T Θ h η ϖ J o ε deltaR R D z ℓ Hn errorTerm11 A errorFactor t k M m a hLogTLe hΘ hThetaPow hTLeH hTLeT hProd hhk hKCube hkLeT hEtaLe hEtaSmall
    hLambdaPowLeJ hJEstimate3 hVarpiNonneg2 hVarpiBound hParamBound3 hErrorNonneg18 ho hDeltaLower3 hδ hε0 hkAux4 hM1 hParameterAux2 hZCastSucc2 hEAux9 hmLeTheta hSizePos2 hSqrtBound2 hOneLeEll hEllBound2 hOneLeHn hApproxAux hoOneNonneg hErrorLeOne
    hA1 hA2 hDeltaMap2 hOneLeA3 hALeTwo2
  have hScaledOffsetLeC : (scaleExponent3 + cN + absCeil + 20) * 3000 ≤ c := (Nat.mul_comm _ _).trans_le hc
  have hc1 : scaleExponent3 + cN + absCeil + 20 ≤ c := le_trans (Nat.le_mul_of_pos_right _ (by norm_num)) hScaledOffsetLeC
  clear hc
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := le_trans hLogTLe hΘ
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hTPos : 0 < T := lt_of_lt_of_le (pow_pos hThetaPos c) hThetaPow
  have hThetaPowMono : ∀ j : ℕ, j ≤ c → Θ ^ j ≤ Θ ^ c := fun j hj => pow_le_pow_right₀ hOneLeTheta hj
  have hScaledThetaPowLe : ∀ j : ℕ, j + 4 ≤ c → 10 ^ 8 * Θ ^ j ≤ Θ ^ c := by
    intro j hj
    have e1 : (10 : ℝ) ^ 8 ≤ Θ ^ 4 := by
      calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
        _ ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hHundredLeTheta 4
    calc (10 : ℝ) ^ 8 * Θ ^ j ≤ Θ ^ 4 * Θ ^ j := mul_le_mul_of_nonneg_right e1 (pow_nonneg hThetaPos.le _)
      _ = Θ ^ (j + 4) := by ring
      _ ≤ Θ ^ c := hThetaPowMono _ hj
  set u := T ^ (1 / 3000 : ℝ) with huDef
  have hu0 : 0 < u := Real.rpow_pos_of_pos hTPos _
  have huPowEq : ∀ n : ℕ, u ^ n = T ^ ((n : ℝ) / 3000) := by
    intro n
    rw [huDef, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    congr 1
    ring
  have hTEqUPow : T = u ^ 3000 := by rw [huPowEq]; norm_num
  have hThousandthEqUCube : T ^ (1 / 1000 : ℝ) = u ^ 3 := by rw [huPowEq]; norm_num
  have hHundredthEqUPow : T ^ (1 / 100 : ℝ) = u ^ 30 := by rw [huPowEq]; norm_num
  have hNegRootEqInvUPow : T ^ (-(1 / 300 : ℝ)) = (u ^ 10)⁻¹ := by rw [Real.rpow_neg hTPos.le, huPowEq]; norm_num
  have h2 : T ^ (-(1 / 2 : ℝ)) = (u ^ 1500)⁻¹ := by rw [Real.rpow_neg hTPos.le, huPowEq]; norm_num
  have hThetaPowLeU : Θ ^ (scaleExponent3 + cN + absCeil + 20) ≤ u := by
    have e1 : (Θ ^ (scaleExponent3 + cN + absCeil + 20)) ^ 3000 ≤ u ^ 3000 := by
      calc (Θ ^ (scaleExponent3 + cN + absCeil + 20)) ^ 3000 = Θ ^ ((scaleExponent3 + cN + absCeil + 20) * 3000) := (pow_mul Θ _ 3000).symm
        _ ≤ Θ ^ c := hThetaPowMono _ hScaledOffsetLeC
        _ ≤ T := hThetaPow
        _ = u ^ 3000 := hTEqUPow
    exact (pow_le_pow_iff_left₀ (pow_nonneg hThetaPos.le _) hu0.le (by norm_num)).1 e1
  clear hScaledOffsetLeC
  have hThetaLeU2 : Θ ≤ u := le_trans (le_self_pow₀ hOneLeTheta (by omega)) hThetaPowLeU
  have hHundredLeU : (100 : ℝ) ≤ u := le_trans hHundredLeTheta hThetaLeU2
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hOneLeT : (1 : ℝ) ≤ T := by rw [hTEqUPow]; exact one_le_pow₀ hu1
  have hFourLeUPow : (4 : ℝ) ≤ u ^ 30 := le_trans (by norm_num) (le_trans hHundredLeU (le_self_pow₀ hu1 (by norm_num)))
  have htPos : (0 : ℝ) < t := lt_of_lt_of_le (pow_pos hTPos c) hTLeT
  have hTLeCast : T ≤ (t : ℝ) := le_trans (by simpa using pow_le_pow_right₀ hOneLeT (by omega : 1 ≤ c)) hTLeT
  have hOneLeKCast : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hku : (k : ℝ) ≤ u ^ 3 := by rw [← hThousandthEqUCube]; exact hkLeT
  have hOneLeMCast : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMLeUCube : (M : ℝ) ≤ u ^ 3 := by
    rw [← hThousandthEqUCube]; exact le_trans (le_mul_of_one_le_right (by positivity) hZCastSucc2) hParameterAux2
  have huCubeLeT : u ^ 3 ≤ T := by rw [hTEqUPow]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hkCastLeT : (k : ℝ) ≤ t := le_trans (le_trans hku huCubeLeT) hTLeCast
  have hhNonneg : 0 ≤ h := le_trans htPos.le hProd
  set s := Real.sqrt (t : ℝ) with hsEq
  have htEqSSq : (t : ℝ) = s ^ 2 := (Real.sq_sqrt (NNReal.coe_nonneg t)).symm
  have hs : u ^ 3000 ≤ s := by
    rw [hsEq, ← hTEqUPow]
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hTPos.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hTLeT)
  set kFloor := ⌊T ^ (1 / 100 : ℝ)⌋₊ with hkp
  have hKFloorLeUPow : (kFloor : ℝ) ≤ u ^ 30 := by rw [hkp, hHundredthEqUPow]; exact Nat.floor_le (by positivity)
  have hQuarterUPowLeKFloor : u ^ 30 / 4 ≤ (kFloor : ℝ) := by
    have e := Nat.lt_floor_add_one (u ^ 30)
    rw [hkp, hHundredthEqUPow]
    linarith
  have hKFloorPos : (0 : ℝ) < kFloor := lt_of_lt_of_le (by positivity) hQuarterUPowLeKFloor
  have hOneLeScale3 : (1 : ℝ) ≤ kFloor := by linarith
  have hOneLeThetaOffset : (1 : ℝ) ≤ Θ ^ scaleExponent3 := one_le_pow₀ hOneLeTheta
  have hThetaOffsetLeU : Θ ^ scaleExponent3 ≤ u := le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hThetaPowLeU
  have hqKVarpiLeOne : Θ ^ scaleExponent3 * k * ϖ ≤ 1 := by
    calc Θ ^ scaleExponent3 * k * ϖ ≤ Θ ^ c * k * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hThetaPowMono _ (by omega)) (Nat.cast_nonneg _)) hVarpiNonneg2
      _ = k * Θ ^ c * ϖ := by ring
      _ ≤ 1 := hParamBound3
  have h32 : (t : ℝ) ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [hsEq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg t)]
    norm_num
  set err := errorBudget2 scaleExponent3 Θ M kFloor h ϖ t T with hScaleEq2
  have hErrEq : err = Θ ^ scaleExponent3 * M * (kFloor * h * t * ϖ + h ^ 2 + M * kFloor ^ 2 * s ^ 3 + kFloor ^ 2 * t ^ 2 / T) := by
    rw [hScaleEq2, errorBudget2, h32]
  have hErrNonneg : 0 ≤ err := by
    rw [hErrEq]
    apply mul_nonneg (mul_nonneg (pow_nonneg hThetaPos.le _) (Nat.cast_nonneg _))
    have a1 : 0 ≤ (kFloor : ℝ) * h * t * ϖ :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg kFloor) hhNonneg) htPos.le) hVarpiNonneg2
    have a3 : 0 ≤ (M : ℝ) * kFloor ^ 2 * s ^ 3 := mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)
    have hSquareLower : 0 ≤ (kFloor : ℝ) ^ 2 * t ^ 2 / T := div_nonneg (by positivity) hTPos.le
    have a2 := sq_nonneg h
    linarith
  set w := Real.sqrt (err / kFloor) with hwInv
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  obtain ⟨hFirstBound, hSecondBound⟩ := sqrt_error_and_weighted_error_le (q := Θ ^ scaleExponent3) (u := u) (M := (M : ℝ)) (k := (k : ℝ)) (k' := (kFloor : ℝ))
    (T := T) (h := h) (ϖ := ϖ) (t := (t : ℝ)) (s := s) (pow_nonneg hThetaPos.le _) hThetaOffsetLeU hqKVarpiLeOne hVarpiNonneg2 hHundredLeU hOneLeMCast hMLeUCube
    hOneLeKCast hku hQuarterUPowLeKFloor hKFloorLeUPow hTEqUPow hhNonneg hhk htEqSSq hs
  rw [← hErrEq, ← hwInv] at hFirstBound hSecondBound
  set b : ℕ := max 1 ⌈w⌉₊ with hBEq4
  have hb1 : 1 ≤ b := le_max_left _ _
  have hbCastPos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbCastNeZero : (b : ℝ) ≠ 0 := hbCastPos.ne'
  have hbLeWAddOne : (b : ℝ) ≤ w + 1 := by
    rw [hBEq4, Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hw0).le
  have hbw : w ≤ b := by
    have e : (⌈w⌉₊ : ℝ) ≤ b := by exact_mod_cast (le_max_right 1 ⌈w⌉₊ : ⌈w⌉₊ ≤ b)
    exact le_trans (Nat.le_ceil w) e
  have hSqrtMNonneg := Real.sqrt_nonneg (M : ℝ)
  have hSqrtMLeSqrtMz : Real.sqrt M ≤ Real.sqrt (M * z) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) hZCastSucc2)
  have hOneLeSqrtMZ : (1 : ℝ) ≤ Real.sqrt (M * z) := by
    have e := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hOneLeMCast hZCastSucc2)
    rwa [Real.sqrt_one] at e
  have hOneLeSqrtMzEll : (1 : ℝ) ≤ Real.sqrt (M * z) * ℓ := one_le_mul_of_one_le_of_one_le hOneLeSqrtMZ hOneLeEll
  have hSqrtMUpper : Real.sqrt M ≤ 100 * Real.sqrt (M * z) * ℓ := by
    have := mul_le_mul_of_nonneg_left hOneLeEll (Real.sqrt_nonneg ((M : ℝ) * z))
    linarith
  have hOneLeSmallT : (1 : ℝ) ≤ t := le_trans hOneLeT hTLeCast
  have hbt : (b : ℝ) ≤ t * (100 * Real.sqrt (M * z) * ℓ + 1) := by
    have e := mul_le_mul_of_nonneg_left hSqrtMUpper htPos.le
    linarith
  set F := (t : ℝ) * (R + 100 * Real.sqrt (M * z) * ℓ + 5) with hFDef3
  have hF0 : 0 ≤ F := by
    have := Real.sqrt_nonneg ((M : ℝ) * z)
    have : 0 ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 := by linarith only [hSizePos2, hOneLeSqrtMzEll]
    exact mul_nonneg htPos.le this
  set R₀ : ℕ := b * ⌈F / b⌉₊ with hRZeroDef
  have hRZeroCast : (R₀ : ℝ) = b * ⌈F / b⌉₊ := by rw [hRZeroDef, Nat.cast_mul]
  have hFLeRZero : F ≤ R₀ := by
    rw [hRZeroCast]
    calc F = b * (F / b) := by field_simp
      _ ≤ b * ⌈F / b⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hbCastPos.le
  have hRZeroLeFAddB : (R₀ : ℝ) ≤ F + b := by
    rw [hRZeroCast]
    have e := Nat.ceil_lt_add_one (div_nonneg hF0 hbCastPos.le)
    calc (b : ℝ) * ⌈F / b⌉₊ ≤ b * (F / b + 1) := mul_le_mul_of_nonneg_left e.le hbCastPos.le
      _ = F + b := by field_simp
  have hRZeroBound : (R₀ : ℝ) ≤ t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
    have : F + t * (100 * Real.sqrt (M * z) * ℓ + 1) = t * (R + 200 * Real.sqrt (M * z) * ℓ + 6) := by
      rw [hFDef3]; ring
    linarith
  refine ⟨b, R₀, hb1, ⟨_, rfl⟩, hFLeRZero, hRZeroBound, ?_, ?_⟩
  · have hRZeroDivTBound : (R₀ : ℝ) / t ≤ R + 200 * Real.sqrt (M * z) * ℓ + 6 := by
      rw [div_le_iff₀ htPos]; linarith
    have hoLeOne : o ≤ 1 := by
      have : T ^ (-(1 / 2 : ℝ)) ≤ 1 := by rw [h2]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
      linarith
    have hδ1 : deltaR ≤ 1 := le_trans hδ (inv_le_one_of_one_le₀ hOneLeT)
    have hFiveDivTLeOne : 5 / (t : ℝ) ≤ 1 := by
      rw [div_le_one htPos]
      have : (100 : ℝ) ≤ T := le_trans hHundredLeU (by rw [hTEqUPow]; exact le_self_pow₀ hu1 (by norm_num))
      linarith
    linarith
  · intro quantity gramDefect η' S S' errorTerm2 hD hBAux hHalf hLow hThreeLtFour hle hS hEstimate
    have hKTPos : (0 : ℝ) < k * t := mul_pos (by linarith) htPos
    rw [div_le_iff₀ hKTPos]
    have hOneLeK : 1 ≤ k := by omega
    have hVarpiLeOne : ϖ ≤ 1 := by
      have e1 : (1 : ℝ) ≤ k * Θ ^ c := one_le_mul_of_one_le_of_one_le hOneLeKCast (one_le_pow₀ hOneLeTheta)
      have e2 := mul_le_mul_of_nonneg_right e1 hVarpiNonneg2
      linarith
    have hEtaPos : 0 < η := lt_of_lt_of_le (by rw [h2]; exact inv_pos.2 (pow_pos hu0 _)) hEtaLe
    have hEtaLeOne : η ≤ 1 := le_trans hEtaSmall (Real.rpow_le_one_of_one_le_of_nonpos hOneLeTheta (by simp))
    have hOneLeACast : (1 : ℝ) ≤ a := by exact_mod_cast hOneLeA3
    have haCastLeTwo : (a : ℝ) ≤ 2 := by exact_mod_cast hALeTwo2
    have hParameterEstimate2 := log_mul_quadratic_gap_le (c := c) (a := (a : ℝ)) hOneLeK htPos hhNonneg hhk hVarpiNonneg2 hVarpiLeOne hε0 hkAux4 hoOneNonneg hErrorLeOne hEtaPos hEtaLeOne hOneLeTheta
      (hScaledThetaPowLe (cN + 1) (by omega)) hOneLeMCast hmLeTheta hA1 hDeltaMap2 hOneLeACast haCastLeTwo hHalf hLow hBAux hThreeLtFour hle hS hEstimate
    have hCeilHnLtAddOne : (⌈Hn⌉₊ : ℝ) < Hn + 1 := Nat.ceil_lt_add_one (by linarith)
    have hHnLeCeil : Hn ≤ (⌈Hn⌉₊ : ℝ) := Nat.le_ceil Hn
    have hTwiceCeilHnPos : (0 : ℝ) < 2 * ⌈Hn⌉₊ := by linarith
    have hLogTwiceCeilHnNonneg : 0 ≤ Real.log (2 * ⌈Hn⌉₊) := Real.log_nonneg (by linarith)
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hL : Real.log (2 * ⌈Hn⌉₊) ≤ 2 * Θ := by
      have e1 : Real.log (2 * ⌈Hn⌉₊) ≤ Real.log (2 * (2 * Hn)) := Real.log_le_log hTwiceCeilHnPos (by linarith)
      rw [Real.log_mul (x := 2) (y := 2 * Hn) (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have hMCastNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hSqrtMLeM : Real.sqrt (M : ℝ) ≤ M := sqrt_le_self_of_one_le3 hOneLeMCast
    have hRLeThetaSqrtM : R ≤ Θ * Real.sqrt M := by
      have hSqrtMPos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 (by linarith)
      have := (div_le_iff₀ hSqrtMPos).1 hSqrtBound2
      linarith
    have hSqrtZLeTheta : Real.sqrt z ≤ Θ := le_trans (sqrt_le_self_of_one_le3 hZCastSucc2) hEAux9
    have hSqrtMzEllBound : Real.sqrt (M * z) * ℓ ≤ Θ ^ 2 * Real.sqrt M := by
      rw [Real.sqrt_mul hMCastNonneg]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hSqrtZLeTheta hSqrtMNonneg) hEllBound2 (by linarith) (mul_nonneg hSqrtMNonneg hThetaPos.le)
      have e : Real.sqrt (M : ℝ) * Θ * Θ = Θ ^ 2 * Real.sqrt M := by ring
      linarith
    have hρ : (R₀ : ℝ) ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by
      have hOneLeSqrtM : (1 : ℝ) ≤ Real.sqrt M := by
        have e := Real.sqrt_le_sqrt hOneLeMCast
        rwa [Real.sqrt_one] at e
      have hOneLeThetaSq : (1 : ℝ) ≤ Θ ^ 2 := one_le_pow₀ hOneLeTheta
      have i0 : Θ * Real.sqrt M ≤ Θ ^ 2 * Real.sqrt M :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeTheta (by norm_num)) hSqrtMNonneg
      have one_le_I_two : (1 : ℝ) ≤ Θ ^ 2 * Real.sqrt M := one_le_mul_of_one_le_of_one_le hOneLeThetaSq hOneLeSqrtM
      have alpha_add_three_le_two_pow_I_two : R + 200 * Real.sqrt (M * z) * ℓ + 6 ≤ 207 * Θ ^ 2 * Real.sqrt M := by linarith
      have := mul_le_mul_of_nonneg_left alpha_add_three_le_two_pow_I_two htPos.le
      linarith
    have hτ : (R₀ : ℝ) * k ^ 2 * Real.log (2 * ⌈Hn⌉₊) ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by
      have one_le_I_two := mul_le_mul hρ hL hLogTwiceCeilHnNonneg (by positivity)
      have alpha_add_three_le_two_pow_I_two := mul_le_mul_of_nonneg_left one_le_I_two (sq_nonneg (k : ℝ))
      have e : (k : ℝ) ^ 2 * (207 * Θ ^ 2 * Real.sqrt M * t * (2 * Θ)) =
          414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t := by ring
      linarith
    have hErrorSumNonneg : 0 ≤ (t : ℝ) * (o + 3 * deltaR) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M := by
      have := mul_nonneg htPos.le (by linarith : 0 ≤ o + 3 * deltaR)
      have hTwentyDivTNonneg : 0 ≤ 20 / T := div_nonneg (by norm_num) hTPos.le
      have := mul_nonneg (mul_nonneg htPos.le (by linarith : 0 ≤ ε + 9 * ϖ + 20 / T)) hSqrtMNonneg
      linarith
    have he₁ : Real.sqrt err / kFloor ≤ w := by
      rw [hwInv, Real.sqrt_div hErrNonneg]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hKFloorPos) (sqrt_le_self_of_one_le3 hOneLeScale3)
    have he₂ : err / (kFloor * b) ≤ w := by
      have e1 : err / (kFloor * b) = w ^ 2 / b := by
        rw [hwInv, Real.sq_sqrt (div_nonneg hErrNonneg hKFloorPos.le), div_div]
      rw [e1, div_le_iff₀ hbCastPos]
      have := mul_le_mul_of_nonneg_left hbw hw0
      linarith
    have hV0 : 0 ≤ T ^ (-(1 / 300 : ℝ)) := by rw [hNegRootEqInvUPow]; exact inv_nonneg.2 (pow_nonneg hu0.le _)
    have hInvUPowLeNegRoot : ∀ n : ℕ, 10 ≤ n → (u ^ n)⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := fun n hn => by
      rw [hNegRootEqInvUPow]; exact inv_anti₀ (pow_pos hu0 10) (pow_le_pow_right₀ hu1 hn)
    have hoAddTripleDeltaBound : o + 3 * deltaR ≤ 4 * T ^ (-(1 / 300 : ℝ)) := by
      have one_le_I_two : o ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← h2]; exact ho) (hInvUPowLeNegRoot 1500 (by norm_num))
      have alpha_add_three_le_two_pow_I_two : deltaR ≤ T ^ (-(1 / 300 : ℝ)) := le_trans (by rw [← hTEqUPow]; exact hδ) (hInvUPowLeNegRoot 3000 (by norm_num))
      linarith
    have hTwentyDivTLeScaledRoot : 20 / T ≤ 20 * T ^ (-(1 / 300 : ℝ)) := by
      have e : T⁻¹ ≤ T ^ (-(1 / 300 : ℝ)) := by
        calc T⁻¹ = (u ^ 3000)⁻¹ := by rw [← hTEqUPow]
          _ ≤ _ := hInvUPowLeNegRoot 3000 (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left e (by norm_num)
    have hVarpiLeSqrt : ϖ ≤ Real.sqrt ϖ := self_le_sqrt_of_unit_interval hVarpiNonneg2 hVarpiLeOne
    have hEtaQuarterNonneg : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hEtaPos.le _
    have hso := Real.sqrt_nonneg errorTerm11
    have hRootSumNonneg : 0 ≤ ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11 := by
      have := Real.sqrt_nonneg ϖ
      linarith
    have hEpsVarpiLeNineRootSum : ε + 9 * ϖ ≤ 9 * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11) := by linarith
    have hSqrtFactorK : Real.sqrt (k * (k * t) * h * ϖ) = k * Real.sqrt (t * h * ϖ) := by
      rw [show (k : ℝ) * (k * t) * h * ϖ = k ^ 2 * (t * h * ϖ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Nat.cast_nonneg _)]
    have hDivPowEqRpow : ((k : ℝ) * t + h) / u ^ 10 = (k * t + h) * T ^ (-(1 / 300 : ℝ)) := by
      rw [hNegRootEqInvUPow, div_eq_mul_inv]
    have hKSqrtMWBound : (k : ℝ) * Real.sqrt M * w ≤ Real.sqrt (Θ ^ scaleExponent3) * M *
        (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * T ^ (-(1 / 300 : ℝ)))) := by
      rw [hSqrtFactorK, ← hDivPowEqRpow]
      exact hSecondBound
    have hAuxEstimate := weighted_auxiliary_error_le hOneLeK htPos hhNonneg hOneLeMCast hOneLeTheta hkCastLeT hw0 hV0 hErrorNonneg18 hDeltaLower3 hoAddTripleDeltaBound hTwentyDivTLeScaledRoot hEpsVarpiLeNineRootSum hRootSumNonneg hKSqrtMWBound
    have hScaledTermNonneg : 0 ≤ ((k : ℝ) * t + h) * T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) htPos.le) hhNonneg) hV0
    have hScaledEstimate := combined_truncation_error_le (c := c) hOneLeK htPos hThetaPos hMCastNonneg (Nat.cast_nonneg R₀) hLogTwiceCeilHnNonneg hErrorSumNonneg hw0 he₁ he₂ hbLeWAddOne hτ hAuxEstimate hRootSumNonneg
      (Real.sqrt_nonneg _) hScaledTermNonneg (hScaledThetaPowLe (scaleExponent3 + 3) (by omega))
    have hCLeThetaPow : C ≤ Θ ^ absCeil := by
      have e1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) absCeil
      rw [show (1 : ℝ) + (Θ - 1) = Θ by ring] at e1
      have e2 : (0 : ℝ) ≤ absCeil := Nat.cast_nonneg absCeil
      have hMulOneLeMulThetaSubOne := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Θ - 1 by linarith) e2
      linarith [le_abs_self C]
    have hOneLeF : (1 : ℝ) ≤ F := by
      rw [hFDef3]
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R + 100 * Real.sqrt (M * z) * ℓ + 5 by linarith) htPos.le
      linarith
    have hs1 : (1 : ℝ) ≤ s := le_trans (one_le_pow₀ hu1) hs
    have hkLeS : (k : ℝ) ≤ s := le_trans (le_trans hku (pow_le_pow_right₀ hu1 (by norm_num))) hs
    have hScaledKThetaSqSqrtMLeT : (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t := by
      have a1 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hThetaPos.le hThetaLeU2 2
      have a2 : Real.sqrt M ≤ u ^ 3 := le_trans hSqrtMLeM hMLeUCube
      have a3 : (414 : ℝ) ≤ u ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeU 2)
      have hSquareLower : u ^ 10 ≤ T := by rw [hTEqUPow]; exact pow_le_pow_right₀ hu1 (by norm_num)
      have hu2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
      have hu3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg hu0.le 3
      calc (k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M)) = 414 * (k * Θ ^ 2 * Real.sqrt M) := by ring
        _ ≤ u ^ 2 * (u ^ 3 * u ^ 2 * u ^ 3) :=
          mul_le_mul a3 (mul_le_mul (mul_le_mul hku a1 (sq_nonneg _) hu3) a2 hSqrtMNonneg
            (mul_nonneg hu3 hu2)) (by positivity) hu2
        _ = u ^ 10 := by ring
        _ ≤ T := hSquareLower
        _ ≤ t := hTLeCast
    obtain ⟨hFirstEstimate, hSecondEstimate⟩ := log_radius_errors_le_quarter (c := c) (C := C) (a := (a : ℝ)) (H := (⌈Hn⌉₊ : ℝ)) hOneLeK htPos htEqSSq hs1 hkLeS
      hHundredLeTheta hOneLeMCast hCLeThetaPow (hScaledThetaPowLe (absCeil + 3) (by omega)) (hScaledThetaPowLe (absCeil + 5) (by omega)) (le_trans hku huCubeLeT) hΘ hρ
      (le_trans hOneLeF hFLeRZero) hOneLeACast haCastLeTwo (by linarith) hL hScaledKThetaSqSqrtMLeT
    have hCastTwiceRZero : ((2 * R₀ : ℕ) : ℝ) = 2 * R₀ := by rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [hCastTwiceRZero]
    have hTotalErrorBound : (D + errorTerm2 + A * h * errorFactor * Real.log a + M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ +
        η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11) + t + Real.sqrt (k * (k * t) * h * ϖ) +
        (k * t + h) * T ^ (-(1 / 300 : ℝ)))) * (k * t) =
        k * t * (D + errorTerm2) + k * t * (A * h * errorFactor * Real.log a) +
          k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11))) / 2 +
          k * t * (Θ ^ c * (M * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt errorTerm11) / 2 + t / 2 +
            Real.sqrt (k * (k * t) * h * ϖ) + (k * t + h) * T ^ (-(1 / 300 : ℝ))))) +
          k * t * (M * Θ ^ c * t) / 4 + k * t * (M * Θ ^ c * t) / 4 := by ring
    rw [hTotalErrorBound]
    linarith only [hD, hParameterEstimate2, hScaledEstimate, hFirstEstimate, hSecondEstimate]

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
