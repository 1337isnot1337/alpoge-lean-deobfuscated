/- Reading edition
P.M41169 · Why is n! + b powerful for only finitely many n?

Fix an integer b ≠ 0. A positive integer is powerful if p² divides it for every prime p that
divides it. For b = 1, for example, 4! + 1 = 5², 5! + 1 = 11² and 7! + 1 = 71² are powerful. The
hypothesis is the bound of P.M33532 at ε = 1/4 with some constant K.

Let F = n!, B = |b| and r = rad(|n! + b|), and suppose |n! + b| is powerful. Then n! + b ≠ 0,
so the bound applies, and r² ≤ |n! + b| (source lines 15–17). For B ≤ n! this gives r² ≤ 2F
(lines 18–24). The eighth power of the bound of P.M33532 has integer exponents, because
8 · (5/4) = 10:
  F⁸ ≤ (KB)⁸ (4ⁿ B r)¹⁰ ≤ (KB)⁸ B¹⁰ (4¹⁰)ⁿ (2F)⁵
(lines 30–43). Cancelling F⁵ leaves F³ ≤ C (4¹⁰)ⁿ with C = 32 (KB)⁸ B¹⁰, which does not depend
on n. A positive power of F remains because r is at most about the square root of F: in the
bound for F it contributes the exponent (1/2)(5/4) = 5/8, which is less than 1.

A factorial eventually exceeds any fixed exponential. Choose N with (C + 1)(4¹⁰)ⁿ < n! for all
n ≥ N (lines 50–52 and 61). If n ≥ N and n ≥ B, then B ≤ n ≤ n! and the two estimates give
n! ≤ (n!)³ ≤ C (4¹⁰)ⁿ < n!, a contradiction (lines 54–63). So every n with |n! + b| powerful
is below max(N, B). Both N and this bound depend on b and K.
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData Filter

private lemma factorial_cube_le_of_powerful_shift (hPowerfulRadical : KFullRadicalPowerBound) {K : ℝ}
    (hK : ShiftedFactorialRadicalInequalityAt (1 / 4) K) {b : ℤ} (hb : b ≠ 0) {n : ℕ}
    (hn : IsPowerful2 ((n.factorial : ℤ) + b).natAbs) (hBLe21 : b.natAbs ≤ n.factorial) :
    (n.factorial : ℝ) ^ 3 ≤ 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10 * (4 ^ 10 : ℝ) ^ n := by
  set m := ((n.factorial : ℤ) + b).natAbs with hm
  have hSumNe : (n.factorial : ℤ) + b ≠ 0 := fun h =>
    hn.1.ne' (by rw [hm, h]; rfl)
  have hRadSqLe : abcRadical m ^ 2 ≤ m := hPowerfulRadical 2 m hn
  have hmLe : m ≤ n.factorial + b.natAbs := by simpa using Int.natAbs_add_le (n.factorial : ℤ) b
  have hB : (b.natAbs : ℝ) = |(b : ℝ)| := by push_cast [Nat.cast_natAbs]; rfl
  have hbLe : |(b : ℝ)| ≤ n.factorial := by rw [← hB]; exact_mod_cast hBLe21
  have hr : (abcRadical m : ℝ) ^ 2 ≤ 2 * n.factorial := by
    have : (m : ℝ) ≤ n.factorial + |(b : ℝ)| := by rw [← hB]; exact_mod_cast hmLe
    have h2 : ((abcRadical m : ℕ) : ℝ) ^ 2 ≤ m := by exact_mod_cast hRadSqLe
    linarith
  set F : ℝ := (n.factorial : ℝ)
  set B : ℝ := |(b : ℝ)|
  set r : ℝ := (abcRadical m : ℝ)
  have hF : 0 < F := by positivity
  have hX : 0 ≤ 4 ^ n * B * r := by positivity
  have hFPowLe : F ^ 8 ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
    calc F ^ 8 ≤ (K * B * (4 ^ n * B * r) ^ (1 + 1 / 4 : ℝ)) ^ 8 :=
          pow_le_pow_left₀ hF.le (hK b n hb hSumNe) 8
      _ = (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 + 1 / 4 : ℝ)) 8, ← Real.rpow_mul hX]
          norm_num
  have h5 : (r ^ 2) ^ 5 ≤ (2 * F) ^ 5 := pow_le_pow_left₀ (by positivity) hr 5
  have key : F ^ 5 * F ^ 3 ≤ F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by
    calc F ^ 5 * F ^ 3 = F ^ 8 := by ring
      _ ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := hFPowLe
      _ = (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (r ^ 2) ^ 5 := by
          rw [← pow_mul, mul_comm 10 n, pow_mul]; ring
      _ ≤ (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (2 * F) ^ 5 := by gcongr
      _ = F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

theorem powerful_factorial_finite_of_bound : PowerfulFactorialFiniteOfBound := by
  rintro hPowerfulRadical ⟨K, hK⟩ b hb
  set C : ℝ := 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10
  have hC : 0 < C + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (FloorSemiring.tendsto_pow_div_factorial_atTop (4 ^ 10 : ℝ)).eventually_lt_const
      (one_div_pos.2 hC)
  refine (Set.finite_lt_nat (max N b.natAbs)).subset fun n hn => ?_
  by_contra hlt
  have hNLe : N ≤ n := le_of_max_le_left (not_lt.1 hlt)
  have hBLe21 : b.natAbs ≤ n.factorial := (le_of_max_le_right (not_lt.1 hlt)).trans n.self_le_factorial
  have hMain := factorial_cube_le_of_powerful_shift hPowerfulRadical hK hb hn hBLe21
  have hlt' := hN n hNLe
  have hF : (0 : ℝ) < n.factorial := by positivity
  have hFactOneLe : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_lt_div_iff₀ hF hC, one_mul] at hlt'
  have : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 3 := le_self_pow₀ hFactOneLe (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 ^ 10) n]

end ArithmeticResults

end
