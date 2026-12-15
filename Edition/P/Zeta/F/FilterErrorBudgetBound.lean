/- Reading edition
Proves the algebraic error-aggregation inequality bounding the square-root combination of
entropy, binomial, and remainder terms by C r² √(ε κ) for sufficiently large C.
-/

module

public import P.Zeta.F.FilterKernelAndPlaceTransforms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter


theorem filter_error_budget_le : ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ (ε : ℝ) (r κ m : ℕ) (K e ν : ℝ), 0 < ε →
    ε ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ r → K = 5 * m → 0 ≤ e → e ≤ 1 → 0 ≤ ν → e * ν ≤ 1 →
    e + K * e + 2 * √(2 * K * (5 * κ * (tetrahedralNumber m : ℝ) * ε +
        15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) + 2 * e) + 2 * K * e * ν + K ^ 2 * e ^ 2) ≤
      C * r ^ 2 * √(ε * κ) := by
  refine ⟨108, ?_⟩
  intro C hC ε r κ m K e ν hε hEpsBound hκ hm hMLeR hK he0 he1 hν hENuLeOne
  have hε0 : 0 ≤ ε := hε.le
  have hM : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hMLeRReal : (m:ℝ) ≤ r := by exact_mod_cast hMLeR
  have hC' : (108:ℝ) ≤ C := by exact_mod_cast hC
  have hinv : (10:ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have hInvEpsSqLeKappa : ε⁻¹ ^ 2 ≤ (κ:ℝ) := by
    rw [hκ]
    exact Nat.le_ceil _
  have hEpsMulInv : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have hKappaNonneg : (0:ℝ) ≤ κ := Nat.cast_nonneg _
  have hx1 : ε⁻¹ ≤ ε * κ := by
    have h : ε * ε⁻¹ ^ 2 ≤ ε * κ := mul_le_mul_of_nonneg_left hInvEpsSqLeKappa hε0
    calc ε⁻¹ = ε * ε⁻¹ ^ 2 := by rw [pow_two, ← mul_assoc, hEpsMulInv, one_mul]
      _ ≤ _ := h
  have hKappaLeEpsKappaSq : (κ:ℝ) ≤ (ε * κ) ^ 2 := by
    have h1 : 1 ≤ ε ^ 2 * κ := by
      have h2 : ε ^ 2 * ε⁻¹ ^ 2 = 1 := by rw [← mul_pow, hEpsMulInv, one_pow]
      calc (1:ℝ) = ε ^ 2 * ε⁻¹ ^ 2 := h2.symm
        _ ≤ ε ^ 2 * κ := mul_le_mul_of_nonneg_left hInvEpsSqLeKappa (by positivity)
    calc (κ:ℝ) = 1 * κ := (one_mul _).symm
      _ ≤ (ε ^ 2 * κ) * κ := mul_le_mul_of_nonneg_right h1 hKappaNonneg
      _ = (ε * κ) ^ 2 := by ring
  have hChooseLeCube : (tetrahedralNumber m : ℝ) ≤ (m:ℝ) ^ 3 := by
    have hSixMulChooseEq : 6 * tetrahedralNumber m = (m + 2) * (m + 1) * m := by
      have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h
      rw [tetrahedralNumber]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul] at h
      have e1 : m + 2 - 2 = m := by omega
      have e2 : m + 2 - 1 = m + 1 := by omega
      rw [e1, e2, Nat.sub_zero] at h
      linarith
    have hSixMulChooseRealEq : (6:ℝ) * (tetrahedralNumber m : ℝ) = ((m:ℝ) + 2) * ((m:ℝ) + 1) * m := by exact_mod_cast hSixMulChooseEq
    have a2 : (m:ℝ) ^ 2 ≤ (m:ℝ) ^ 3 := by
      calc (m:ℝ) ^ 2 = 1 * (m:ℝ) ^ 2 := (one_mul _).symm
        _ ≤ (m:ℝ) * (m:ℝ) ^ 2 := mul_le_mul_of_nonneg_right hM (by positivity)
        _ = (m:ℝ) ^ 3 := by ring
    have a1 : (m:ℝ) ≤ (m:ℝ) ^ 2 := by nlinarith
    have h7 : ((m:ℝ) + 2) * ((m:ℝ) + 1) * m = (m:ℝ) ^ 3 + 3 * (m:ℝ) ^ 2 + 2 * m := by ring
    linarith
  have hpos : (0:ℝ) < 4 * (((m + 1) * κ : ℕ) : ℝ) := by
    have hKappaPos2 : 0 < κ := by
      have h : (0:ℝ) < κ := lt_of_lt_of_le (by positivity) hInvEpsSqLeKappa
      exact_mod_cast h
    positivity
  have hL : Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) ≤ 8 * m + 4 * (ε * κ) := by
    rw [Real.log_le_iff_le_exp hpos]
    push_cast
    have e1 : 1 + 8 * (m:ℝ) ≤ Real.exp (8 * m) := by linarith [Real.add_one_le_exp (8 * (m:ℝ))]
    have e2 : 1 + 2 * (ε * κ) ≤ Real.exp (2 * (ε * κ)) := by
      linarith [Real.add_one_le_exp (2 * (ε * (κ:ℝ)))]
    have hsplit : Real.exp (8 * m + 4 * (ε * κ)) =
        Real.exp (8 * m) * (Real.exp (2 * (ε * κ)) * Real.exp (2 * (ε * κ))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [hsplit]
    have hTenLeX : 10 ≤ ε * (κ:ℝ) := le_trans hinv hx1
    calc 4 * (((m:ℝ) + 1) * κ) ≤ 4 * ((m:ℝ) + 1) * (ε * κ) ^ 2 := by nlinarith
      _ ≤ (1 + 8 * m) * ((1 + 2 * (ε * κ)) * (1 + 2 * (ε * κ))) := by nlinarith
      _ ≤ _ := mul_le_mul e1 (mul_le_mul e2 e2 (by linarith) (by positivity))
          (by positivity) (by positivity)
  have hTenLeX : 10 ≤ ε * (κ:ℝ) := le_trans hinv hx1
  set x := ε * (κ:ℝ) with hxDef
  set M : ℝ := (m:ℝ) with hMDef
  set L := Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) with hLDef
  set N : ℝ := (tetrahedralNumber m : ℝ) with hNSpec
  have hMNonneg : 0 ≤ M := by linarith
  have hMLeSq : M ≤ M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hM hMNonneg
    linarith [sq M]
  have hSqLeCube : M ^ 2 ≤ M ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hM (sq_nonneg M)
    have h2 : M * M ^ 2 = M ^ 3 := by ring
    linarith
  have hMCubeLeFourth : M ^ 3 ≤ M ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hM (show 0 ≤ M ^ 3 by positivity)
    have h2 : M * M ^ 3 = M ^ 4 := by ring
    linarith
  have hMFourthNonneg : 0 ≤ M ^ 4 := by positivity
  have hMFourthMul : M ^ 4 * 1 ≤ M ^ 4 * x := mul_le_mul_of_nonneg_left (by linarith) hMFourthNonneg
  have hNNonneg : 0 ≤ N := Nat.cast_nonneg _
  have t1 : 2 * K * (5 * κ * N * ε) ≤ 50 * (M ^ 4 * x) := by
    have h : 2 * K * (5 * κ * N * ε) = 50 * (M * N * x) := by rw [hK, hxDef]; ring
    rw [h]
    have h2 : M * N ≤ M * M ^ 3 := mul_le_mul_of_nonneg_left hChooseLeCube (by linarith)
    have h3 : M * N * x ≤ M * M ^ 3 * x := mul_le_mul_of_nonneg_right h2 (by linarith)
    have h4 : M * M ^ 3 * x = M ^ 4 * x := by ring
    linarith
  have t2 : 2 * K * (15 * M * (L + 4)) ≤ 2400 * (M ^ 4 * x) := by
    have h : 2 * K * (15 * M * (L + 4)) = 150 * (M ^ 2 * (L + 4)) := by rw [hK]; ring
    rw [h]
    have h2 : M ^ 2 * (L + 4) ≤ M ^ 2 * (8 * M + 4 * x + 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : M ^ 2 * x ≤ M ^ 4 * x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 : M ^ 2 * (8 * M + 4 * x + 4) = 8 * M ^ 3 + 4 * (M ^ 2 * x) + 4 * M ^ 2 := by ring
    linarith
  have hTwoKMulTwoELe : 2 * K * (2 * e) ≤ 20 * (M ^ 4 * x) := by
    have h : 2 * K * (2 * e) = 20 * (M * e) := by rw [hK]; ring
    rw [h]
    have h2 : M * e ≤ M * 1 := mul_le_mul_of_nonneg_left he1 (by linarith)
    linarith
  have hTwoKENuLe : 2 * K * e * ν ≤ 10 * (M ^ 4 * x) := by
    have h : 2 * K * e * ν = 10 * (M * (e * ν)) := by rw [hK]; ring
    rw [h]
    have h2 : M * (e * ν) ≤ M * 1 := mul_le_mul_of_nonneg_left hENuLeOne (by linarith)
    linarith
  have hKSqESqLe : K ^ 2 * e ^ 2 ≤ 25 * (M ^ 4 * x) := by
    have h : K ^ 2 * e ^ 2 = 25 * (M ^ 2 * e ^ 2) := by rw [hK]; ring
    rw [h]
    have hESqLeOne : e ^ 2 ≤ 1 := by
      have h1 : e * e ≤ 1 * 1 := mul_le_mul he1 he1 he0 (by norm_num)
      linarith [sq e]
    have h2 : M ^ 2 * e ^ 2 ≤ M ^ 2 * 1 := mul_le_mul_of_nonneg_left hESqLeOne (by positivity)
    linarith
  have hI : 2 * K * (5 * κ * N * ε + 15 * M * (L + 4) + 2 * e) + 2 * K * e * ν + K ^ 2 * e ^ 2
      ≤ 2601 * (M ^ 4 * x) := by
    have h : 2 * K * (5 * κ * N * ε + 15 * M * (L + 4) + 2 * e) =
        2 * K * (5 * κ * N * ε) + 2 * K * (15 * M * (L + 4)) + 2 * K * (2 * e) := by ring
    rw [h]
    linarith
  have hs1 : 1 ≤ √x := by
    rw [show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : √x ^ 2 = x := Real.sq_sqrt (by linarith)
  have hSqrtBound : √(2 * K * (5 * κ * N * ε + 15 * M * (L + 4) + 2 * e) + 2 * K * e * ν + K ^ 2 * e ^ 2)
      ≤ 51 * M ^ 2 * √x := by
    rw [show 51 * M ^ 2 * √x = √((51 * M ^ 2 * √x) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    calc _ ≤ 2601 * (M ^ 4 * x) := hI
      _ = (51 * M ^ 2 * √x) ^ 2 := by rw [mul_pow, hsq]; ring
  have hKELeFiveM : K * e ≤ 5 * M := by
    rw [hK]
    have h := mul_le_mul_of_nonneg_left he1 (show (0:ℝ) ≤ 5 * M by linarith)
    linarith
  have hMs : M ^ 2 * 1 ≤ M ^ 2 * √x := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have hMSqLeRSq : M ^ 2 ≤ (r:ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hMLeRReal 2
  have hMSqMulSqrt : M ^ 2 * √x ≤ (r:ℝ) ^ 2 * √x := mul_le_mul_of_nonneg_right hMSqLeRSq (by linarith)
  have hfin : e + K * e + 2 * (51 * M ^ 2 * √x) ≤ 108 * ((r:ℝ) ^ 2 * √x) := by
    have h1 : 2 * (51 * M ^ 2 * √x) = 102 * (M ^ 2 * √x) := by ring
    linarith
  have hScaledRSqSqrtLe : 108 * ((r:ℝ) ^ 2 * √x) ≤ (C:ℝ) * (r:ℝ) ^ 2 * √x := by
    have h0 : 0 ≤ (r:ℝ) ^ 2 * √x := by positivity
    have h1 := mul_le_mul_of_nonneg_right hC' h0
    have h2 : (C:ℝ) * ((r:ℝ) ^ 2 * √x) = (C:ℝ) * (r:ℝ) ^ 2 * √x := by ring
    linarith
  linarith [hSqrtBound]

end ZetaTheory.Filter
