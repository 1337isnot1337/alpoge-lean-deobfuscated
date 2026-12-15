/- Reading edition
P.M40797 · Why is aⁿ + b powerful for only finitely many n?

Fix a ≥ 2 and an integer b ≠ 0. A positive integer m is powerful if p² divides m for every prime
p dividing m. Here m = |aⁿ + b|. There are two hypotheses: rad(m)² ≤ m for powerful m, and the
lower bound of P.M99474 for the radical, used only with δ = 1/4.

The two bounds for R = rad(aⁿ + b) grow at different rates. The lower bound is R ≥ c a^(3n/4).
If m is powerful, then
  R² ≤ m ≤ aⁿ + |b| ≤ aⁿ (1 + |b|),
so R grows at most like a^(n/2). To compare them, put t = a^(n/4) (source lines 12–27). Then
  c² t⁶ ≤ R² ≤ t⁴ (1 + |b|)
(lines 28–41). Dividing by t⁴ gives t² ≤ (1 + |b|)/c², and therefore
  aⁿ = t⁴ ≤ ((1 + |b|)/c²)²
(lines 43–47). The right side does not depend on n. Since n < 2ⁿ ≤ aⁿ, only finitely many n
remain (lines 52–58).

Powerful values do occur, for example 2³ + 1 = 9. The assumption b ≠ 0 is needed, because aⁿ
itself is powerful for every n ≥ 2. The lower bound requires aⁿ + b ≠ 0. This holds because a
powerful number is positive by definition (line 53).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

private theorem pow_le_of_powerful_shift_radical_lower (hFullRadical : KFullRadicalPowerBound) {a : ℕ} (ha : 2 ≤ a)
    {b : ℤ} {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : IsPowerful2 ((a : ℤ) ^ n + b).natAbs)
    (hRadicalLower : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 4)) ≤ integerRadical ((a : ℤ) ^ n + b)) :
    (a : ℝ) ^ n ≤ ((1 + |(b : ℝ)|) / c ^ 2) ^ 2 := by
  set t : ℝ := (a : ℝ) ^ ((n : ℝ) / 4) with ht
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hOneLeT : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a)) (by positivity)
  have htPow (k : ℕ) : t ^ k = (a : ℝ) ^ ((n : ℝ) / 4 * k) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
  have h4 : (a : ℝ) ^ n = t ^ 4 := by
    rw [htPow, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : c * t ^ 3 ≤ integerRadical ((a : ℤ) ^ n + b) := by
    convert hRadicalLower using 3
    rw [htPow]
    congr 1
    push_cast
    ring
  have hsq : (integerRadical ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) := by
    have hle : (integerRadical ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ (((a : ℤ) ^ n + b).natAbs : ℝ) := by
      exact_mod_cast hFullRadical 2 _ hn
    rw [Nat.cast_natAbs, Int.cast_abs] at hle
    push_cast at hle
    have hb := abs_add_le ((a : ℝ) ^ n) (b : ℝ)
    rw [abs_of_nonneg (pow_nonneg ha0 n), h4] at hb
    rw [h4] at hle
    nlinarith [abs_nonneg (b : ℝ), one_le_pow₀ (n := 4) hOneLeT]
  have htFourPos : 0 < t ^ 4 := by positivity
  have hct : c ^ 2 * t ^ 2 ≤ 1 + |(b : ℝ)| := by
    have hSqLe : (c * t ^ 3) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) :=
      (pow_le_pow_left₀ (by positivity) h3 2).trans hsq
    have : t ^ 4 * (c ^ 2 * t ^ 2) ≤ t ^ 4 * (1 + |(b : ℝ)|) := by nlinarith
    exact le_of_mul_le_mul_left this htFourPos
  have htSqLe : t ^ 2 ≤ (1 + |(b : ℝ)|) / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [h4, show t ^ 4 = (t ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) htSqLe 2

theorem powerful_power_finite_of_radical_lower : PowerfulPowerFiniteOfRadicalLower := by
  intro hFullRadical hRadicalLower a ha b hb
  obtain ⟨c, hc, hbound⟩ := hRadicalLower a ha b hb (1 / 4) (by norm_num)
  refine (Set.finite_Iic ⌈((1 + |(b : ℝ)|) / c ^ 2) ^ 2⌉₊).subset fun n hn => ?_
  have hPowAddNe : (a : ℤ) ^ n + b ≠ 0 := Int.natAbs_pos.mp hn.1
  have hle := pow_le_of_powerful_shift_radical_lower hFullRadical ha hc hn (hbound n hPowAddNe)
  have hlt : (n : ℝ) < (a : ℝ) ^ n :=
    calc (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ (a : ℝ) ^ n := pow_le_pow_left₀ zero_le_two (by exact_mod_cast ha) n
  exact Nat.cast_le.mp ((hlt.trans_le hle).le.trans (Nat.le_ceil _))

end ArithmeticResults
