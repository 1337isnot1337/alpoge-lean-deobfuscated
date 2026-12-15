/- Reading edition
P.M27249 · Why does Axᵐ − Byⁿ = k have only finitely many solutions, with m and n varying?

Here A, B and k are fixed and nonzero, all four unknowns are at least 2, and (m, n) ≠ (2, 2).
The hypothesis is the weighted gap of P.M21766 at the single value ε = 1/11.

Where 1/11 comes from (source lines 8–21 and 44–48). One exponent is at least 3 and the other
at least 2, so 1/m + 1/n ≤ 1/3 + 1/2 = 5/6. At ε = 1/11 the exponent of M satisfies
  1 − (12/11)(1/m + 1/n) ≥ 1 − (12/11)(5/6) = 1/11.
Since M ≥ 1, the weighted gap gives M^(1/11) ≤ C, where C = K (rad(AB) |k|)^(12/11). This C
does not depend on x, y, m or n. So M ≤ C¹¹ ≤ N for a fixed natural number N (lines 25–26 and
49–51).

From M to the four unknowns (lines 34–41 and 52–58). As |A| ≥ 1 and |B| ≥ 1, both xᵐ and yⁿ are
at most M ≤ N. Then x ≤ xᵐ ≤ N, and x ≥ 2 gives m < 2ᵐ ≤ xᵐ ≤ N. This is how the exponents are
bounded too. The same holds for y and n. All solutions lie in the finite set of (x, y, m, n)
with every entry at most N.

The bound 5/6 fails for m = n = 2. There the exponent would be 1 − 12/11 = −1/11, and the
inequality would not bound M. The exclusion is needed for the result too: x² − 2y² = 1 has
infinitely many solutions.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

private theorem inv_add_inv_le_five_sixths {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : (m, n) ≠ (2, 2)) : (1 : ℝ) / m + 1 / n ≤ 5 / 6 := by
  have hNotBoth : ¬(m = 2 ∧ n = 2) := fun h => hmn (by rw [h.1, h.2])
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases (by omega : 3 ≤ m ∨ 3 ≤ n) with h | h
  · have h3 : (3 : ℝ) ≤ m := by exact_mod_cast h
    have : (1 : ℝ) / m ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    have : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn'
    linarith
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h
    have : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm'
    have : (1 : ℝ) / n ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    linarith

theorem power_difference_finite_of_weighted_gap : PowerDifferenceFiniteOfWeightedGap := by
  rintro ⟨K, hK⟩ A B k hA hB hk
  set C : ℝ := K * ((integerRadical (A * B) : ℝ) * |(k : ℝ)|) ^ (1 + 1 / 11 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_ge (C ^ 11)
  refine (Set.finite_Iic ((N, N, N, N) : ℕ × ℕ × ℕ × ℕ)).subset ?_
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hmn, heq⟩
  dsimp only at hx hy hm hn hmn heq
  have h := hK A B x y m n hA hB (by omega) (by omega) (by omega) (by omega) (heq ▸ hk)
  rw [heq] at h
  push_cast at h
  set M := max |(A : ℝ) * (x : ℝ) ^ m| |(B : ℝ) * (y : ℝ) ^ n|
  have hA1 : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
  have hB1 : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
  have hxm : (x : ℝ) ^ m ≤ |(A : ℝ) * (x : ℝ) ^ m| := by
    rw [abs_mul, abs_of_nonneg (a := (x : ℝ) ^ m) (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hA1
  have hyPowLe : (y : ℝ) ^ n ≤ |(B : ℝ) * (y : ℝ) ^ n| := by
    rw [abs_mul, abs_of_nonneg (a := (y : ℝ) ^ n) (by positivity)]
    exact le_mul_of_one_le_left (by positivity) hB1
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hM1 : 1 ≤ M := le_max_of_le_left ((one_le_pow₀ hx1).trans hxm)
  have hMRpowLe : M ^ ((11 : ℕ)⁻¹ : ℝ) ≤ C := by
    refine (Real.rpow_le_rpow_of_exponent_le hM1 ?_).trans h
    have := inv_add_inv_le_five_sixths hm hn hmn
    push_cast
    linarith
  have hMN : M ≤ N := by
    rw [← Real.rpow_inv_natCast_pow (by positivity : 0 ≤ M) (by norm_num : (11 : ℕ) ≠ 0)]
    exact (pow_le_pow_left₀ (by positivity) hMRpowLe 11).trans hN
  have hxPowLe : x ^ m ≤ N := by exact_mod_cast hxm.trans ((le_max_left _ _).trans hMN)
  have hyPowLeN : y ^ n ≤ N := by exact_mod_cast hyPowLe.trans ((le_max_right _ _).trans hMN)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Nat.le_self_pow (by omega) x).trans hxPowLe
  · exact (Nat.le_self_pow (by omega) y).trans hyPowLeN
  · exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hx m)).trans hxPowLe
  · exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hy n)).trans hyPowLeN

end ArithmeticResults
