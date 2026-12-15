/- Reading edition
P.M86338 · How does abc bound three consecutive powerful numbers?

A positive integer is powerful if p² divides it for every prime p that divides it. Suppose n,
n + 1 and n + 2 are powerful, and assume the abc inequality for coprime positive integers at
ε = 1/6 with constant K. The result is n + 1 ≤ K⁴.

For a powerful m we have rad(m)² ≤ m. Let N = n + 1 and let R be the radical of n(n + 2)N². The
square on N does not change the radical, so
  R² ≤ n(n + 1)(n + 2) ≤ N³,
because n(n + 2) = N² − 1 (source lines 11–26). On the other hand, 1 + n(n + 2) = N² is an abc
triple with no common factor (lines 31–35). Therefore
  N² ≤ K R^(7/6) ≤ K N^(7/4), since (3/2)(7/6) = 7/4
(lines 41–48). This leaves N^(1/4) ≤ K, and the fourth power is the claim (lines 53–62). The
argument needs (3/2)(1 + ε) < 2, that is ε < 1/3, to leave a positive power of N.

The numbers 8 = 2³ and 9 = 3² are powerful, but 10 is not.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

@[expose] public section

namespace ArithmeticResults

open StatementData

private theorem radical_powerful_triple_sq_le (hRadical18 : NaturalRadicalProperties) (hKFullBound2 : KFullRadicalPowerBound)
    {n : ℕ} (h0 : IsPowerful2 n) (h1 : IsPowerful2 (n + 1)) (h2 : IsPowerful2 (n + 2)) :
    abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2 ≤ (n + 1) ^ 3 := by
  obtain ⟨hmul, hRadicalPow, -, -⟩ := hRadical18
  have hRadFactorLe : abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ≤ abcRadical n * abcRadical (n + 2) * abcRadical (n + 1) := by
    rw [one_mul]
    calc abcRadical (n * (n + 2) * (n + 1) ^ 2) ≤ abcRadical (n * (n + 2)) * abcRadical ((n + 1) ^ 2) := hmul _ _
      _ ≤ abcRadical n * abcRadical (n + 2) * abcRadical (n + 1) := by
        rw [hRadicalPow _ _ two_pos]
        exact Nat.mul_le_mul_right _ (hmul _ _)
  calc abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2
      ≤ (abcRadical n * abcRadical (n + 2) * abcRadical (n + 1)) ^ 2 := Nat.pow_le_pow_left hRadFactorLe 2
    _ = abcRadical n ^ 2 * abcRadical (n + 2) ^ 2 * abcRadical (n + 1) ^ 2 := by ring
    _ ≤ n * (n + 2) * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (hKFullBound2 2 n h0) (hKFullBound2 2 _ h2)) (hKFullBound2 2 _ h1)
    _ ≤ (n + 1) ^ 3 := by nlinarith

theorem powerful_triple_consequence : PowerfulTripleBoundOfNaturalAbc := by
  intro hRadical18 hKFullBound2 K habc n h0 h1 h2
  have hR := radical_powerful_triple_sq_le hRadical18 hKFullBound2 h0 h1 h2
  have hAbcApp := habc 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (Nat.mul_pos h0.1 (by omega))
    (Nat.coprime_one_left _) (by ring)
  have hSqLeRad : ((n : ℝ) + 1) ^ 2 ≤
      K * (abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
    exact_mod_cast hAbcApp
  have hcast : (abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast hR
  set R := abcRadical (1 * (n * (n + 2)) * (n + 1) ^ 2)
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hRadRpowLe : (R : ℝ) ^ (1 + 1 / 6 : ℝ) ≤ N ^ (7 / 4 : ℝ) := by
    calc (R : ℝ) ^ (1 + 1 / 6 : ℝ) = ((R : ℝ) ^ 2) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (N ^ 3) ^ (7 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      _ = N ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          norm_num
  have hK : 0 ≤ K := by
    by_contra hK
    have := Real.rpow_nonneg (Nat.cast_nonneg R) (1 + 1 / 6 : ℝ)
    nlinarith
  have hNRootLeK : N ^ (1 / 4 : ℝ) ≤ K := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN (7 / 4 : ℝ))
    calc N ^ (1 / 4 : ℝ) * N ^ (7 / 4 : ℝ) = N ^ 2 := by
          rw [← Real.rpow_add hN]
          norm_num
      _ ≤ K * N ^ (7 / 4 : ℝ) := hSqLeRad.trans (mul_le_mul_of_nonneg_left hRadRpowLe hK)
  calc ((n + 1 : ℕ) : ℝ) = (N ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num [N]
    _ ≤ K ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) hNRootLeK 4

end ArithmeticResults
