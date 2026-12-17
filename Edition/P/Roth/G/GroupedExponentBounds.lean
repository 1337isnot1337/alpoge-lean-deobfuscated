/- Reading edition
Bounds the grouped exponent and a remainder term for integers n, r and v. If v ≤ r², the block count
is one and the grouped exponent is v. Otherwise the block count is v / r and the grouped exponent is
r. No prime occurs in the file. The shared name `groupedExponent2` is the block count.
-/

module
public import P.Roth.F.FactorAuxiliaryAndCountingReductions

@[expose] public section

namespace ArithmeticCore.Roth2

theorem grouped_exponent_bounds : groupedExponentBounds := by
  intro n r v hn hr hnr hv2
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hQuotientNonneg : (0 : ℝ) ≤ n * v / r := by positivity
  by_cases h : v ≤ r ^ 2
  · have hk : groupedExponent2 r v = 1 := by rw [groupedExponent2, if_pos h]
    have he : groupedExponent r v = v := by rw [groupedExponent, hk, Nat.div_one]
    refine ⟨by rw [he]; exact h, by  rw [hk, he, one_mul], ?_⟩
    rw [hk, he, one_mul, ← tsub_tsub_eq_min v (n - 1), Nat.cast_sub (Nat.sub_le v (n - 1))]
    linarith
  · push_neg at h
    obtain ⟨k, hKEqDiv⟩ : ∃ k, k = v / r := ⟨_, rfl⟩
    have hk : groupedExponent2 r v = k := by rw [groupedExponent2, if_neg (not_le.mpr h), hKEqDiv]
    have hdm : r * k + v % r = v := by rw [hKEqDiv]; exact Nat.div_add_mod v r
    have hModLtR : v % r < r := Nat.mod_lt v (by omega)
    have hRSqLeV : r * r ≤ v := by nlinarith
    have hrk : r ≤ k := by
      rw [hKEqDiv]; exact (Nat.le_div_iff_mul_le (by omega)).2 hRSqLeV
    have hlo : r * k ≤ v := by omega
    have hhi : v < (r + 1) * k := by nlinarith
    have he : groupedExponent r v = r := by
      rw [groupedExponent, hk]
      have hKPos : 0 < k := by omega
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hKPos).2 hhi)
      · exact (Nat.le_div_iff_mul_le hKPos).2 hlo
    have hrv : r ≤ v := by nlinarith
    have hMinEqPred : min v (n - 1) = n - 1 := min_eq_right (by omega)
    refine ⟨by rw [he]; nlinarith, by rw [hk, he, mul_comm]; exact hlo, ?_⟩
    rw [hk, he, hMinEqPred, Nat.cast_mul, Nat.cast_sub (show n - 1 ≤ r by omega), Nat.cast_sub hn, Nat.cast_one]
    have hv' : (v : ℝ) = r * k + (v % r : ℕ) := by exact_mod_cast hdm.symm
    have hs : ((v % r : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast hModLtR
    have hRLeKReal : (r : ℝ) ≤ k := by exact_mod_cast hrk
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hRKMulLeVReal : (r : ℝ) * k ≤ v := by exact_mod_cast hlo
    have hnk : (n : ℝ) * k ≤ n * v / r := by
      rw [le_div_iff₀ hr0]
      nlinarith [mul_le_mul_of_nonneg_left hRKMulLeVReal (by linarith : (0 : ℝ) ≤ n)]
    nlinarith

end ArithmeticCore.Roth2
