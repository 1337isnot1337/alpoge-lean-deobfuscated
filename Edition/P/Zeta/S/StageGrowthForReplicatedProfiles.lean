/- Reading edition
Specializes stage exponent growth to replicated profiles under uniform good modulus
conditions, quantitative scale bounds, and a lower bound on the initial exponent.
The shared field name `threshold_le_half` states false mathematics and cannot be
renamed in this module alone: here it gives a threshold lower bound on the height
parameter, not a bound by a half.
-/

module
public import P.Zeta.S.StageExponentGrowthConditions
public import P.Zeta.S.ShiftedProfileMassAndWeightBounds
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

set_option maxHeartbeats 800000 in
theorem apply_stage_growth_to_replicated : ∀ (c₂ : ℝ) (cG cS : ℕ), StageGrowthAt 1 c₂ cG →
    ∀ (ϑ A a₄ cubicCoeff : ℝ) (K cutBoxAtSix : ℕ), 0 < ϑ → 6 ≤ K → A + 1 ≤ K → 3 * K ≤ a₄ →
    1000 * (⌈a₄⌉₊ + cG + cS + 3 * K + 20) ≤ cutBoxAtSix →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : Setup2) (sc : InfiniteDepthScaling) (h : ℝ), sc.n = n → x ^ cutBoxAtSix ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → UniformGoodModuli w sc h η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ G' : ℕ) (componentBound : ℝ), r ≤ n → 1 ≤ N → 1 ≤ M' → UnitIntervalModel η g → (∀ t k, g t k ≤ r) →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ →
      ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 → K * max c₂ 0 / Real.log 2 * Real.log x ≤ G' →
      (r + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      componentBound ≤ cubicCoeff * n ^ 3 →
      ScaleBounds7 cG (x ^ K) sc h η (Fintype.card (Fin N × Fin M') * (r + 1)) →
      StageExpansion w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => e₀ + (G' + 1) * s) componentBound n
        (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-(K * c₂))) →
      ∃ (dyadicExponent : ℕ) (E ρ o ε : ℝ), (q : ℝ) * sc.T ^ 10 ≤ 2 ^ dyadicExponent ∧ (2 : ℝ) ^ dyadicExponent ≤ 2 * q * sc.T ^ 10 ∧
        0 ≤ E ∧ E ≤ max componentBound 0 + 1 ∧ E ≤ x ^ 6 ∧ 0 ≤ ρ ∧ ρ ≤ x ^ a₄ ∧ 0 ≤ o ∧ o ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ ε ∧ ε ≤ x ^ (-(A + 1)) ∧
        Nonempty (StageExpansion w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (plateauExponents e₀ dyadicExponent) E ρ o ε) := by
  intro c₂ cG cS hG ϑ A a₄ cubicCoeff K cutBoxAtSix hThetaPos hParameterCondition hAK hAFour hParameterLe B
  obtain ⟨x₁, hx₁⟩ := eventually_twice_n_log_cube_le_sq
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hThetaPos).eventually_ge_atTop ((cG : ℝ) + cS + 2))
  refine ⟨max (max x₁ x₂) (max (10 ^ 9) (max (|cubicCoeff| + 1) (10 * |B| + 1))), ?_⟩
  intro x hx η hη n hn1 hn2 w sc h hsn hT hYNonneg hTY hYBound hSup q _ hXSqLeLogQ hq3 r N M' g e₀ G' componentBound hr hN hM' hAdmissible hg
    hNM hIndexSumLe hG' he₀ hComponent hScaleBounds S
  obtain ⟨⟨hXOneLeX, hx₂'⟩, hxb, hxK, hxB⟩ :
      (x₁ ≤ x ∧ x₂ ≤ x) ∧ (10 : ℝ) ^ 9 ≤ x ∧ |cubicCoeff| + 1 ≤ x ∧ 10 * |B| + 1 ≤ x := by
    simpa only [max_le_iff] using hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hxb]
  have hx0 : (0 : ℝ) < x := by linarith only [hx1]
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLogXLeX : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith only [])
  have hCutLower : (1000 : ℝ) * ((⌈a₄⌉₊ : ℝ) + cG + cS + 3 * K + 20) ≤ cutBoxAtSix := by exact_mod_cast hParameterLe
  have hAFourLeCeil : a₄ ≤ (⌈a₄⌉₊ : ℝ) := Nat.le_ceil a₄
  have hCGNonneg : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hCSNonneg : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hCutMin : (20000 : ℝ) ≤ cutBoxAtSix := by
    linarith only [hCutLower, (Nat.cast_nonneg ⌈a₄⌉₊ : (0 : ℝ) ≤ ⌈a₄⌉₊), hCGNonneg, hCSNonneg, hK0]
  have hCutNeZero : cutBoxAtSix ≠ 0 := by omega
  have hXLeT : x ≤ sc.T := (le_self_pow₀ hx1 hCutNeZero).trans hT
  have hTPos : 0 < sc.T := by linarith only [hXLeT, hx0]
  have hOneLeT : 1 ≤ sc.T := by linarith only [hXLeT, hx1]
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogFiveNonneg : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hLogFiveLeLogT : Real.log 5 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith only [hXLeT, hxb])
  have hLogTwoLower : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hLogTwoUpper : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hLogTwoPos : 0 < Real.log 2 := by linarith only [hLogTwoLower]
  have hLogTLeAbsBMulX : Real.log sc.T ≤ |B| * x := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) hLogXNonneg
    have h2 : |B| * Real.log x ≤ |B| * x := mul_le_mul_of_nonneg_left hLogXLeX (abs_nonneg B)
    linarith only [h1, h2, hYBound, hTY]
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hrx : (r : ℝ) ≤ x := hrn.trans hnx
  have hCGCSLeN : (cG : ℝ) + cS + 2 ≤ n := (hx₂ x hx₂').trans hn1
  have hXRpowLeTRpow : ∀ p y : ℝ, 0 ≤ y → p ≤ (cutBoxAtSix : ℝ) * y → x ^ p ≤ sc.T ^ y := by
    intro p y hy hp
    calc x ^ p ≤ x ^ ((cutBoxAtSix : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le hx1 hp
      _ = (x ^ (cutBoxAtSix : ℝ)) ^ y := Real.rpow_mul hx0.le _ _
      _ = (x ^ cutBoxAtSix) ^ y := by rw [Real.rpow_natCast]
      _ ≤ sc.T ^ y := Real.rpow_le_rpow (pow_nonneg hx0.le _) hT hy
  have hXPowLeTRpow : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → (k : ℝ) ≤ (cutBoxAtSix : ℝ) * y → x ^ k ≤ sc.T ^ y := by
    intro k y hy hk
    rw [← Real.rpow_natCast]
    exact hXRpowLeTRpow _ _ hy hk
  have hXLeTPow : ∀ y : ℝ, 0 ≤ y → 1 ≤ (cutBoxAtSix : ℝ) * y → x ≤ sc.T ^ y := by
    intro y hy hk
    simpa using hXPowLeTRpow 1 y hy (by simpa using hk)
  have hXLeXPowK : x ≤ x ^ K := le_self_pow₀ hx1 (by omega)
  have hXSixLeXPowK : x ^ 6 ≤ x ^ K := pow_le_pow_right₀ hx1 hParameterCondition
  have hXPowKPos : 0 < x ^ K := pow_pos hx0 K
  have hΘ : (10 : ℝ) ^ 9 ≤ x ^ K := hxb.trans hXLeXPowK
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have hXCubeNonneg : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
  have hxx : (10 * |B| + 1) * x ≤ x * x := mul_le_mul_of_nonneg_right hxB hx0.le
  have hXXLeCube : x * x ≤ x ^ 3 := by
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := mul_le_mul_of_nonneg_left hx1 (mul_self_nonneg x)
      _ = x ^ 3 := by ring
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hQPos : (0 : ℝ) < q := by linarith only [hOneLeQ]
  have hTPowTenPos : (0 : ℝ) < sc.T ^ 10 := pow_pos hTPos 10
  have hOneLeQMulTPowTen : (1 : ℝ) ≤ q * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le hOneLeQ (one_le_pow₀ hOneLeT)
  obtain ⟨dyadicExponent, hDyadicLower, hDyadicUpper⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (q * sc.T ^ 10) by linarith only [hOneLeQMulTPowTen])
    (show (1 : ℝ) < 2 by norm_num)
  have hQMulTPowTenLeDyadic : (q : ℝ) * sc.T ^ 10 ≤ 2 ^ dyadicExponent := by rw [pow_succ (2 : ℝ) dyadicExponent] at hDyadicUpper; linarith only [hDyadicUpper]
  have hDyadicLeTwiceQMulTPowTen : (2 : ℝ) ^ dyadicExponent ≤ 2 * q * sc.T ^ 10 := by rw [mul_assoc]; exact hDyadicLower
  have hLogDyadic : Real.log ((2 : ℝ) ^ dyadicExponent) = dyadicExponent * Real.log 2 := Real.log_pow _ _
  have hDyadicLogBound : (dyadicExponent : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
    have h1 := Real.log_le_log (pow_pos two_pos dyadicExponent) hDyadicLeTwiceQMulTPowTen
    rw [hLogDyadic, Real.log_mul (mul_pos two_pos hQPos).ne' hTPowTenPos.ne', Real.log_mul two_ne_zero hQPos.ne',
      Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have hLogDyadicLower : Real.log q + 10 * Real.log sc.T ≤ (dyadicExponent : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by linarith only [hOneLeQMulTPowTen]) hQMulTPowTenLeDyadic
    rw [hLogDyadic, Real.log_mul hQPos.ne' hTPowTenPos.ne', Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have hLogDyadicLeCube : (dyadicExponent : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    linarith only [hDyadicLogBound, hq3, hLogTLeAbsBMulX, hxx, hXXLeCube, hLogTwoUpper, hx1]
  have hExponentLeCube : (dyadicExponent : ℝ) ≤ 3 * x ^ 3 := by
    have := mul_le_mul_of_nonneg_left hLogTwoLower.le (Nat.cast_nonneg dyadicExponent : (0 : ℝ) ≤ dyadicExponent)
    linarith only [this, hLogDyadicLeCube, hXCubeNonneg]
  have hSquareLeExponent : x ^ 2 ≤ dyadicExponent := by
    have := mul_le_mul_of_nonneg_left (hLogTwoUpper.le.trans (by norm_num) : Real.log 2 ≤ 1)
      (Nat.cast_nonneg dyadicExponent : (0 : ℝ) ≤ dyadicExponent)
    linarith only [this, hLogDyadicLower, hXSqLeLogQ, hLogTNonneg]
  have hExponentGap : e₀ + (G' + 1) * r ≤ dyadicExponent := by
    have : ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ dyadicExponent := hIndexSumLe.trans ((hx₁ x hXOneLeX n hn2).trans hSquareLeExponent)
    exact_mod_cast this
  have hEZeroLeExponent : e₀ ≤ dyadicExponent := le_trans (Nat.le_add_right _ _) hExponentGap
  have hlast : ∀ s, plateauExponents e₀ dyadicExponent s ≤ dyadicExponent := by
    intro s
    unfold plateauExponents
    split_ifs <;> omega
  have hTwiceXCubeLeTRpow : 2 * x ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : 2 * x ^ 3 ≤ x ^ 10 := by
      have h7 : x ≤ x ^ 7 := le_self_pow₀ hx1 (by norm_num)
      have e1 : x ^ 10 = x ^ 7 * x ^ 3 := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h7, hxb]) hXCubeNonneg
    exact h1.trans (hXPowLeTRpow 10 _ (by norm_num) (by push_cast; linarith only [hCutMin]))
  have ha0 : 0 < sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hTPos _
  have hab : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hb : sc.T ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hTPos.le]
    have hXLeTTenth : x ≤ sc.T ^ (1 / 10 : ℝ) := hXLeTPow _ (by norm_num) (by linarith only [hCutMin])
    have h4 : (1 / 4 : ℝ)⁻¹ ≤ sc.T ^ (1 / 10 : ℝ) := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
      linarith only [hXLeTTenth, hxb]
    exact inv_le_of_inv_le₀ (by norm_num) h4
  have hTNegThreeFifthsSplit : sc.T ^ (-(3 / 5 : ℝ)) = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add hTPos]
    congr 1
    norm_num
  have hInvTEqHalfPowers : sc.T⁻¹ = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hTPos, ← Real.rpow_neg_one]
    congr 1
    norm_num
  have hAMulBLe := mul_le_mul_of_nonneg_left hb ha0.le
  have hAMulALe := mul_le_mul_of_nonneg_left (hab.trans hb) ha0.le
  have hTNegThreeFifthsLeHalf : sc.T ^ (-(3 / 5 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 := by
    rw [hTNegThreeFifthsSplit]
    linarith only [hAMulBLe, ha0]
  have hTDecaySumLeInvSqrt : 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [hTNegThreeFifthsSplit, hInvTEqHalfPowers]
    linarith only [hAMulBLe, hAMulALe, ha0]
  have hTTwoThousandthPos : 0 < sc.T ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos hTPos _
  have hvx : x ≤ sc.T ^ (1 / 2000 : ℝ) := hXLeTPow _ (by norm_num) (by linarith only [hCutMin])
  have hTThousandthSplit : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hTPos]
    congr 1
    norm_num
  have hlv : Real.log sc.T = 2000 * Real.log (sc.T ^ (1 / 2000 : ℝ)) := by
    rw [Real.log_rpow hTPos]
    ring
  have hLogTRpowLeTRpow : Real.log (sc.T ^ (1 / 2000 : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    (Real.log_le_sub_one_of_pos hTTwoThousandthPos).trans (by linarith only [])
  have hXPowKCubeLeTRpow : (x ^ K) ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [← pow_mul]
    exact hXPowLeTRpow _ _ (by norm_num) (by push_cast; linarith only [hCutLower, hAFourLeCeil, hAFour, hCGNonneg, hCSNonneg, hK0])
  have hBillionMulLeSquare : 10 ^ 9 * sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hvx, hxb]) hTTwoThousandthPos.le
  have hw0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos hTPos _
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add hTPos, show (1 / 1000 : ℝ) + 999 / 1000 = 1 by norm_num, Real.rpow_one]
  have hXLeTNearFirstPower : x ≤ sc.T ^ (999 / 1000 : ℝ) := hXLeTPow _ (by norm_num) (by linarith only [hCutMin])
  have hTRpowMulFourLeProduct : sc.T ^ (1 / 1000 : ℝ) * 4 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [hXLeTNearFirstPower, hxb]) hw0.le
  have hUT : sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := by
    linarith only [hsplit, hTRpowMulFourLeProduct]
  have hU : 2 * sc.T ^ (1 / 2000 : ℝ) + (x ^ K) ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by
    linarith only [hTThousandthSplit, hlv, hLogTRpowLeTRpow, hXPowKCubeLeTRpow, hBillionMulLeSquare, hTTwoThousandthPos]
  have hNMLeXPowAFour : (N : ℝ) * M' ≤ x ^ a₄ := by exact_mod_cast hNM
  have hEightXLeXFourth : 8 * x ≤ x ^ 4 := by
    have e1 : x ^ 4 = x ^ 3 * x := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx3, hxb]) hx0.le
  have hXPowSplit : x ^ (a₄ + K + 4) = x ^ a₄ * x ^ K * x ^ 4 := by
    rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcard : (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hXPowAFourNonneg : 0 ≤ x ^ a₄ := Real.rpow_nonneg hx0.le _
    have h1 : (N : ℝ) * M' * ((r : ℝ) + 1) ≤ x ^ a₄ * (2 * x) :=
      mul_le_mul hNMLeXPowAFour (by linarith only [hrx, hx1]) (by linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) hXPowAFourNonneg
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [hXPowKPos] : (0 : ℝ) ≤ 4 * x ^ K)
    have h3 : x ^ a₄ * x ^ K * (8 * x) ≤ x ^ a₄ * x ^ K * x ^ 4 :=
      mul_le_mul_of_nonneg_left hEightXLeXFourth (mul_nonneg hXPowAFourNonneg hXPowKPos.le)
    have h4 : x ^ (a₄ + K + 4) ≤ sc.T ^ (1 / 1000 : ℝ) := hXRpowLeTRpow _ _ (by norm_num) (by linarith only [hCutLower, hAFourLeCeil, hCGNonneg, hCSNonneg, hK0])
    calc (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ x ^ a₄ * (2 * x) * (4 * x ^ K) := h2
      _ = x ^ a₄ * x ^ K * (8 * x) := by ring
      _ ≤ x ^ a₄ * x ^ K * x ^ 4 := h3
      _ = x ^ (a₄ + K + 4) := hXPowSplit.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have hHNonneg : 0 ≤ h := le_trans (pow_pos hTPos cG).le hScaleBounds.threshold_le_half
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 3
  have hKc : componentBound ≤ |cubicCoeff| * x ^ 3 :=
    hComponent.trans ((mul_le_mul_of_nonneg_right (le_abs_self cubicCoeff) (pow_nonneg (Nat.cast_nonneg _) 3)).trans
      (mul_le_mul_of_nonneg_left hn3 (abs_nonneg _)))
  have hmax : max componentBound 0 ≤ |cubicCoeff| * x ^ 3 := max_le hKc (mul_nonneg (abs_nonneg _) hXCubeNonneg)
  have hMaxCoeffAddOneLeXSix : max componentBound 0 + 1 ≤ x ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right (hxK.trans hx3) hXCubeNonneg
    have e1 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
    rw [e1]
    linarith only [h1, hmax, hx3, hx1]
  have hinv : 1 / x ^ K ≤ 1 := (div_le_one hXPowKPos).mpr (one_le_pow₀ hx1)
  have hD : stageDegreeBound2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) componentBound ≤
      stageDegreeBound2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max componentBound 0) := by
    unfold stageDegreeBound2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg hHNonneg (Nat.cast_nonneg _)))
  obtain ⟨S₁, -⟩ := ZetaTheory.WeightedStepFiberCompatibility.HasLocalProductExpansion.mono
    (D' := stageDegreeBound2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max componentBound 0))
    hD le_rfl le_rfl le_rfl S
  have : Nonempty (Fin N × Fin M') := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hKMaxCMulLogXLeGLogTwo : (K : ℝ) * max c₂ 0 * Real.log x ≤ G' * Real.log 2 := by
    have e1 : (K : ℝ) * max c₂ 0 / Real.log 2 * Real.log x = (K * max c₂ 0 * Real.log x) / Real.log 2 := by
      ring
    rw [e1, div_le_iff₀ hLogTwoPos] at hG'
    exact hG'
  have hXPowKRpowCLeTwoPowG : (x ^ K) ^ c₂ ≤ (2 : ℝ) ^ G' := by
    rw [Real.rpow_def_of_pos hXPowKPos, Real.log_pow, ← Real.rpow_natCast (2 : ℝ) G', Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (le_max_left c₂ 0) (mul_nonneg hK0 hLogXNonneg)
    linarith only [this, hKMaxCMulLogXLeGLogTwo]
  have hLogSumLePredELogTwo : ((r : ℝ) + 1) * Real.log 5 + ((cG : ℝ) + cS) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 := by
    push_cast at he₀
    linarith only [he₀]
  have hLinearLeExponent : ∀ s ≤ r, e₀ + (G' + 1) * s ≤ plateauExponents e₀ dyadicExponent s := by
    intro s hs
    unfold plateauExponents
    split_ifs with h0
    · subst h0
      simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G' + 1) hs) _) hExponentGap
  have hLogFiveAndCGLogTBound : ((r : ℝ) + 1) * Real.log 5 + (cG : ℝ) * Real.log sc.T ≤
      (((e₀ + (G' + 1) * 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    simp only [mul_zero, add_zero]
    linarith only [hLogSumLePredELogTwo, mul_nonneg hCSNonneg hLogTNonneg]
  have hRSqMulExponentLeXPowK : ∀ s ≤ r, (r : ℝ) ^ 2 * (plateauExponents e₀ dyadicExponent s : ℝ) ≤ x ^ K := by
    intro s _
    have h1 : ((plateauExponents e₀ dyadicExponent s : ℕ) : ℝ) ≤ dyadicExponent := by exact_mod_cast hlast s
    have h2 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrx 2
    have h3 : (r : ℝ) ^ 2 * (plateauExponents e₀ dyadicExponent s : ℝ) ≤ x ^ 2 * (3 * x ^ 3) :=
      mul_le_mul h2 (h1.trans hExponentLeCube) (Nat.cast_nonneg _) (pow_nonneg hx0.le 2)
    have h4 : x ^ 2 * (3 * x ^ 3) ≤ x ^ 6 := by
      have e1 : x ^ 6 = x * x ^ 5 := by ring
      have e2 : x ^ 2 * (3 * x ^ 3) = 3 * x ^ 5 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hxb]) (pow_nonneg hx0.le 5)
    linarith only [h3, h4, hXSixLeXPowK]
  have hXNegProductLePowNegC : x ^ (-((K : ℝ) * c₂)) ≤ (x ^ K) ^ (-c₂) :=
    le_of_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring)
  have hLogDyadicLeTRpow : ∀ s ≤ r, Real.log ((2 : ℝ) ^ plateauExponents e₀ dyadicExponent s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    have h1 : ((plateauExponents e₀ dyadicExponent s : ℕ) : ℝ) * Real.log 2 ≤ dyadicExponent * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlast s) hLogTwoPos.le
    linarith only [h1, hLogDyadicLeCube, hTwiceXCubeLeTRpow]
  have hCombinedLogBound : ∀ s ≤ r, (r : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (e₀ + (G' + 1) * s)) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ ((e₀ + (G' + 1) * s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hLogTwoPos.le
    linarith only [hLogSumLePredELogTwo, h2, hLogFiveNonneg]
  have hCGLeN : (cG : ℝ) ≤ n := by linarith only [hCGCSLeN, hCSNonneg]
  have hCSLeN : (cS : ℝ) ≤ n := by linarith only [hCGCSLeN, hCGNonneg]
  have hNMulLogYNonneg : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) hYNonneg.le
  have hLogTermsLeThreeNLogY : 2 * (sc.n : ℝ) * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY hCGNonneg
    have h2 := mul_le_mul_of_nonneg_right hCGLeN hYNonneg.le
    linarith only [h1, h2]
  have hThreeNLogYLeThreeXPowK : 3 * (n : ℝ) * Real.log sc.Y ≤ 3 * x ^ K := by
    have := hScaleBounds.secondUpperBound
    rw [hsn] at this
    linarith only [this]
  have hRLogFiveAddCSLogTBound : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    have h1 : (r : ℝ) * Real.log 5 ≤ n * Real.log sc.Y :=
      mul_le_mul hrn (hLogFiveLeLogT.trans hTY) hLogFiveNonneg (Nat.cast_nonneg _)
    have h2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y := mul_le_mul hCSLeN hTY hLogTNonneg (Nat.cast_nonneg _)
    linarith only [h1, h2, hNMulLogYNonneg]
  have hs1 : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY hCSNonneg
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) + cS ≤ 2 * n by linarith only [hCGCSLeN, hCGNonneg]) hYNonneg.le
    linarith only [h1, h2]
  have hrs : r ≤ sc.n := by rw [hsn]; exact hr
  obtain ⟨S', -⟩ := hG (x ^ K) hΘ w sc h η r (Fin N × Fin M') (fun α => g α.1)
    (fun s => e₀ + (G' + 1) * s) (plateauExponents e₀ dyadicExponent) G' (max componentBound 0) (n : ℝ) (sc.T ^ (-(3 / 5 : ℝ)))
    (x ^ (-((K : ℝ) * c₂))) (3 * (n : ℝ) * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T) 0
    ((r : ℝ) * Real.log 5 + cS * Real.log sc.T) hrs (fun ℓ k hk => hAdmissible ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k) hLinearLeExponent
    (by simp [plateauExponents]) hXPowKRpowCLeTwoPowG
    (by
      intro s _
      show e₀ + (G' + 1) * s + G' + 1 ≤ e₀ + (G' + 1) * (s + 1)
      exact le_of_eq (by ring))
    hLogFiveAndCGLogTBound hRSqMulExponentLeXPowK (hnx.trans hXLeXPowK) (le_max_right _ _) (by linarith only [hMaxCoeffAddOneLeXSix, hXSixLeXPowK]) hXNegProductLePowNegC (Real.rpow_pos_of_pos hTPos _).le hTNegThreeFifthsLeHalf hLogDyadicLeTRpow hCombinedLogBound
    hLogTermsLeThreeNLogY hThreeNLogYLeThreeXPowK (by linarith only []) le_rfl hU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hLogFiveNonneg) (mul_nonneg hCSNonneg hLogTNonneg)) hRLogFiveAddCSLogTBound
    (hSup r hrs _ _ hs1 hUT) hScaleBounds
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      linarith only [hcard])
    S₁
  refine ⟨dyadicExponent, max componentBound 0 + 1 / x ^ K, (x ^ K) ^ 3, 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹, (x ^ K) ^ (-(1 : ℝ)),
    hQMulTPowTenLeDyadic, hDyadicLeTwiceQMulTPowTen, add_nonneg (le_max_right _ _) (div_nonneg zero_le_one hXPowKPos.le), by linarith only [hinv], by linarith only [hinv, hMaxCoeffAddOneLeXSix],
    pow_nonneg hXPowKPos.le 3, ?_, add_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos hTPos _).le)
      (inv_nonneg.mpr hTPos.le), hTDecaySumLeInvSqrt, Real.rpow_nonneg hXPowKPos.le _, ?_, ⟨S'⟩⟩
  · rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hAFour])
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hAK])

end ZetaTheory.ProfileFamilyConstruction
