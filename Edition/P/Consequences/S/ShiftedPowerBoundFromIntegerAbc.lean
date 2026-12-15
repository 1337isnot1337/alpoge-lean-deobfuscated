/- Reading edition
P.M29486 · What does abc say about the radical of aⁿ + b?

Let a ≥ 2, let b ≠ 0 be an integer and suppose aⁿ + b ≠ 0. Assume the integer abc inequality
for some ε > 0 with a constant K, and the usual properties of rad, the product of the distinct
prime divisors. The result is
  aⁿ ≤ K |b| (a |b| rad(aⁿ + b))^(1 + ε).

Apply abc to aⁿ + b + c = 0 with c = −(aⁿ + b). All three numbers are nonzero. Let g be the
gcd of aⁿ and b, and let ρ be the radical of the product of the three quotients by g. Then abc
gives aⁿ ≤ K g ρ^(1 + ε).

The factor g divides b, so g ≤ |b| (source line 45). The quotients are treated one by one
(lines 46–55). A divisor of a nonzero number has at most the same radical. So aⁿ/g contributes
at most rad(aⁿ) ≤ a, and c/g contributes at most rad(aⁿ + b). For b/g we use
rad(b/g) ≤ |b/g| ≤ |b|. Hence ρ ≤ a |b| rad(aⁿ + b). On the right,
the exponent n now occurs only inside rad(aⁿ + b).

For 2⁵ + 4 = 36 we have g = 4 and the quotients 8, 1, −9. So ρ = 6, while the bound is
2 · 4 · rad(36) = 48. The loss does not matter when a and b are fixed and n grows.

Inserting the bounds needs K ≥ 0. This is not assumed. It follows from 0 < aⁿ ≤ K g ρ^(1 + ε)
(lines 64–70). P.M99474 solves the inequality for rad(aⁿ + b).
-/

module
public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private theorem integer_radical_mul_le (h : NaturalRadicalProperties) (x y : ℤ) :
    integerRadical (x * y) ≤ integerRadical x * integerRadical y := by
  unfold integerRadical
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem integer_radical_le_of_dvd (h : NaturalRadicalProperties) {x y : ℤ} (hxy : x ∣ y) (hy : y ≠ 0) :
    integerRadical x ≤ integerRadical y :=
  h.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hxy) (Int.natAbs_ne_zero.mpr hy)

private theorem integer_radical_le_nat_abs (h : NaturalRadicalProperties) {x : ℤ} (hx : x ≠ 0) : integerRadical x ≤ x.natAbs :=
  h.2.2.1 _ (Int.natAbs_pos.mpr hx)

private theorem integer_radical_nat_pow_le (h : NaturalRadicalProperties) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    integerRadical ((a : ℤ) ^ n) ≤ a := by
  unfold integerRadical
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (h.2.2.1 1 one_pos).trans ha
  · rw [h.2.1 _ _ hn]
    exact h.2.2.1 _ ha

private theorem int_div_dvd_of_dvd {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

theorem shifted_power_bound_of_integer_abc : ShiftedPowerBoundOfIntegerAbc := by
  intro hRadicalProps ε K hε hK a b n ha hb hsum
  set c : ℤ := -((a : ℤ) ^ n + b)
  set g : ℕ := Int.gcd ((a : ℤ) ^ n) b
  have hPowNe : (a : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : a ≠ 0))
  have hc : c ≠ 0 := neg_ne_zero.mpr hsum
  have key := hK ((a : ℤ) ^ n) b c (by ring) hPowNe hb hc
  have hga : (g : ℤ) ∣ (a : ℤ) ^ n := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right _ _
  have hgDvdC : (g : ℤ) ∣ c := (dvd_add hga hgb).neg_right
  have hgLeB : g ≤ b.natAbs := Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hR : integerRadical ((a : ℤ) ^ n / g * (b / g) * (c / g)) ≤
      a * b.natAbs * integerRadical ((a : ℤ) ^ n + b) := by
    refine (integer_radical_mul_le hRadicalProps _ _).trans (Nat.mul_le_mul ((integer_radical_mul_le hRadicalProps _ _).trans
      (Nat.mul_le_mul ?_ ?_)) ?_)
    · exact (integer_radical_le_of_dvd hRadicalProps (int_div_dvd_of_dvd hga) hPowNe).trans (integer_radical_nat_pow_le hRadicalProps (by omega) n)
    · refine (integer_radical_le_nat_abs hRadicalProps ?_).trans
        (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr (int_div_dvd_of_dvd hgb)))
      exact fun h0 ↦ hb (by rw [← Int.ediv_mul_cancel hgb, h0, zero_mul])
    · refine (integer_radical_le_of_dvd hRadicalProps (int_div_dvd_of_dvd hgDvdC) hc).trans_eq ?_
      simp only [integerRadical, c, Int.natAbs_neg]
  have hNatAbsCast : ((b.natAbs : ℕ) : ℝ) = |(b : ℝ)| := by simp
  have hmax : (a : ℝ) ^ n ≤ ((max |(a : ℤ) ^ n| (max |b| |c|) : ℤ) : ℝ) := by
    have h : (a : ℤ) ^ n ≤ max |(a : ℤ) ^ n| (max |b| |c|) := le_max_of_le_left (le_abs_self _)
    exact_mod_cast h
  have hg' : (g : ℝ) ≤ |(b : ℝ)| := by rw [← hNatAbsCast]; exact_mod_cast hgLeB
  have hR' : (integerRadical ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ≤
      (a : ℝ) * |(b : ℝ)| * integerRadical ((a : ℤ) ^ n + b) := by
    rw [← hNatAbsCast]; exact_mod_cast hR
  have hKPos : 0 < K := by
    by_contra hK0
    have : K * g * (integerRadical ((a : ℤ) ^ n / g * (b / g) * (c / g)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hK0)
        (Nat.cast_nonneg _)) (by positivity)
    have : (0 : ℝ) < a ^ n := by positivity
    linarith
  refine hmax.trans (key.trans ?_)
  gcongr

end ArithmeticResults
