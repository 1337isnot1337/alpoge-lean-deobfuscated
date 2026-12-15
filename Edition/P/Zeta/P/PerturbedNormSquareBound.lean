/- Reading edition
Real arithmetic lemma showing that if x exceeds y by explicit square root error terms and
y² ≤ P0 + ε, then x² ≤ P0 + 4000000A/√t + T^(−c1).
-/

module
public import P.Zeta.O.OppositeCellStability

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.EnergyBounds

theorem norm_sq_le_of_perturbation {x y P₀ A F M t T ε : ℝ} {c₁ c₂ : ℕ} (hT : 2 ≤ T) (hc : 2 * c₁ + 60 ≤ c₂)
    (hε : ε = (T ^ c₂)⁻¹) (ht : 1 ≤ t) (hM : 0 ≤ M) (hF : 0 ≤ F) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 1 ≤ A) (hMFLe : M * F ≤ A) (hFAddOneLeTwoA : F + 1 ≤ 2 * A) (hFLeT3 : F ≤ T)
    (hYSqLeBaseAddEps : y ^ 2 ≤ P₀ + ε) (hyA : y ^ 2 ≤ 4 * A) (hyT : y ^ 2 ≤ T ^ 2)
    (hxy : x ≤ y + 100 * (ε + √(ε + 100 * M * F / t) + √((ε + ε + 1 / t) * (F + 1)) + ε + 1 / t)) :
    x ^ 2 ≤ P₀ + 4000000 * A / √t + (T ^ c₁)⁻¹ := by
  have hTPos : 0 < T := by linarith
  have hTNeZero : T ≠ 0 := hTPos.ne'
  have htPos : 0 < t := by linarith
  have hε0 : 0 ≤ ε := by rw [hε]; exact inv_nonneg.2 (pow_nonneg hTPos.le _)
  set s := √ε with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = ε := Real.sq_sqrt hε0
  have hq : ε ≤ ((T ^ (c₁ + 30))⁻¹) ^ 2 := by
    rw [hε, inv_pow, ← pow_mul]
    exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ (by linarith) (by omega))
  have hsq : s ≤ (T ^ (c₁ + 30))⁻¹ := by
    calc s = √ε := hs
      _ ≤ √(((T ^ (c₁ + 30))⁻¹) ^ 2) := Real.sqrt_le_sqrt hq
      _ = (T ^ (c₁ + 30))⁻¹ := Real.sqrt_sq (inv_nonneg.2 (pow_nonneg hTPos.le _))
  have hs1 : s ≤ 1 := hsq.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))
  have hss' : s ^ 2 ≤ s := by
    rw [pow_two]; calc s * s ≤ s * 1 := mul_le_mul_of_nonneg_left hs1 hs0
      _ = s := mul_one s
  have hEpsLeS : ε ≤ s := by rw [← hss]; exact hss'
  set r := 1 / √t with hr
  have hst : 0 < √t := Real.sqrt_pos.2 htPos
  have hr0 : 0 < r := by rw [hr]; positivity
  have hRSqEqInvT : r ^ 2 = 1 / t := by rw [hr, div_pow, Real.sq_sqrt htPos.le, one_pow]
  have hOneLeSqrtT : 1 ≤ √t := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √t := Real.sqrt_le_sqrt ht
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hst]; exact hOneLeSqrtT
  have hrr' : r ^ 2 ≤ r := by
    rw [pow_two]; calc r * r ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr0.le
      _ = r := mul_one r
  set a := √A with ha
  have hOneLeA : 1 ≤ a := by
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √A := Real.sqrt_le_sqrt hA
  have hASq : a ^ 2 = A := Real.sq_sqrt (by linarith)
  have hR1 : √(ε + 100 * M * F / t) ≤ s + 10 * a * r := by
    have h1 : 100 * M * F / t = 100 * (M * F) * r ^ 2 := by rw [hRSqEqInvT]; ring
    have h2 : 100 * (M * F) * r ^ 2 ≤ 100 * A * r ^ 2 := by
      have := mul_le_mul_of_nonneg_right hMFLe (sq_nonneg r)
      linarith
    have h3 : 0 ≤ s * a * r := by positivity
    have hASqRSq : a ^ 2 * r ^ 2 = A * r ^ 2 := by rw [hASq]
    calc √(ε + 100 * M * F / t) ≤ √((s + 10 * a * r) ^ 2) := Real.sqrt_le_sqrt (by
          rw [h1]; linarith [h2, h3, hss, hASqRSq])
      _ = s + 10 * a * r := Real.sqrt_sq (by positivity)
  have hSqrtProductBound : √((ε + ε + 1 / t) * (F + 1)) ≤ 2 * T * s + 2 * a * r := by
    have hFLeT : F + 1 ≤ T + 1 := by linarith
    have hTLeSq : 2 * (T + 1) ≤ 4 * T ^ 2 := by nlinarith
    have e1 : (ε + ε) * (F + 1) ≤ 4 * T ^ 2 * s ^ 2 := by
      have k1_2 := mul_le_mul_of_nonneg_left hFLeT (by positivity : (0 : ℝ) ≤ 2 * s ^ 2)
      have k2 := mul_le_mul_of_nonneg_right hTLeSq (sq_nonneg s)
      rw [← hss]; linarith [k1_2, k2]
    have e2 : 1 / t * (F + 1) ≤ 4 * a ^ 2 * r ^ 2 := by
      have k1_2 := mul_le_mul_of_nonneg_left hFAddOneLeTwoA (sq_nonneg r)
      have k2 : 0 ≤ A * r ^ 2 := by positivity
      rw [← hRSqEqInvT, hASq]; linarith [k1_2, k2]
    have h3 : 0 ≤ T * s * a * r := by positivity
    calc √((ε + ε + 1 / t) * (F + 1)) ≤ √((2 * T * s + 2 * a * r) ^ 2) := Real.sqrt_le_sqrt (by linarith [e1, e2, h3])
      _ = 2 * T * s + 2 * a * r := Real.sqrt_sq (by positivity)
  have h1t : 1 / t ≤ a * r := by
    rw [← hRSqEqInvT]; linarith [hrr', le_mul_of_one_le_left hr0.le hOneLeA]
  have hTs : 2 * s ≤ T * s := mul_le_mul_of_nonneg_right hT hs0
  have hxD : x ≤ y + 350 * T * s + 1300 * a * r := by linarith [hxy, hR1, hSqrtProductBound, hEpsLeS, h1t, hTs]
  have hTwoASq : (2 * a) ^ 2 = 4 * A := by rw [mul_pow, hASq]; norm_num
  have hYLeTwoA : y ≤ 2 * a := (pow_le_pow_iff_left₀ hy (by linarith) two_ne_zero).1 (by rw [hTwoASq]; exact hyA)
  have hyLeT : y ≤ T := (pow_le_pow_iff_left₀ hy hTPos.le two_ne_zero).1 hyT
  have hx2 : x ^ 2 ≤ (y + 350 * T * s + 1300 * a * r) ^ 2 := pow_le_pow_left₀ hx hxD 2
  have hAmGm : 2 * (350 * T * s) * (1300 * a * r) ≤ (350 * T * s) ^ 2 + (1300 * a * r) ^ 2 := by
    linarith [sq_nonneg (350 * T * s - 1300 * a * r)]
  have hYMulFactorLeTMulFactor : y * (700 * T * s) ≤ T * (700 * T * s) := mul_le_mul_of_nonneg_right hyLeT (by positivity)
  have hSSqLe : T ^ 2 * s ^ 2 ≤ T ^ 2 * s := mul_le_mul_of_nonneg_left hss' (sq_nonneg T)
  have hYMulLeA : y * (2600 * a * r) ≤ 2 * a * (2600 * a * r) := mul_le_mul_of_nonneg_right hYLeTwoA (by positivity)
  have hRSqLe : a ^ 2 * r ^ 2 ≤ a ^ 2 * r := mul_le_mul_of_nonneg_left hrr' (sq_nonneg a)
  have hSLeTSqMulS : s ≤ T ^ 2 * s := le_mul_of_one_le_left hs0 (one_le_pow₀ (by linarith))
  have hAMulRNonneg : 0 ≤ A * r := by positivity
  have hXSqUpperBound : x ^ 2 ≤ P₀ + 250000 * T ^ 2 * s + 4000000 * (A * r) := by
    have hASqMulREq : a ^ 2 * r = A * r := by rw [hASq]
    have hTSqMulSNonneg : 0 ≤ T ^ 2 * s := by positivity
    linarith [hx2, hAmGm, hYMulFactorLeTMulFactor, hSSqLe, hYMulLeA, hRSqLe, hSLeTSqMulS, hYSqLeBaseAddEps, hEpsLeS, hASqMulREq, hAMulRNonneg, hTSqMulSNonneg]
  have hTPowAddThirty : T ^ (c₁ + 30) = T ^ c₁ * (T ^ 2 * T ^ 28) := by
    rw [← pow_add, ← pow_add]
  have hCoeffLeTPowTwentyEight : (250000 : ℝ) ≤ T ^ 28 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 28)
  have hScaledTSqSLeInvPow : 250000 * T ^ 2 * s ≤ (T ^ c₁)⁻¹ := by
    calc 250000 * T ^ 2 * s ≤ 250000 * T ^ 2 * (T ^ (c₁ + 30))⁻¹ :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ c₁)⁻¹ * (250000 / T ^ 28) := by
        rw [hTPowAddThirty]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 hCoeffLeTPowTwentyEight) (inv_nonneg.2 (pow_nonneg hTPos.le _))
      _ = (T ^ c₁)⁻¹ := mul_one _
  have hfin : 4000000 * A / √t = 4000000 * (A * r) := by rw [hr]; ring
  rw [hfin]
  linarith

end ZetaTheory.IsAdmissibleZeta.EnergyBounds
