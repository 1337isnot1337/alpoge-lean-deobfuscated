/- Reading edition
P.M33532 · What does abc say about the radical of n! + b?

Let b and n! + b be nonzero integers, and assume the integer abc inequality for some ε > 0 with
constant K. The result is
  n! ≤ K|b| (4ⁿ |b| rad(n! + b))^(1 + ε).

Apply abc to n! + b − (n! + b) = 0 (source line 43). All three terms are nonzero by hypothesis.
They may have a common factor, so let g = gcd(n!, b). The integer form of abc contains g as a
factor and the radical of the product of the three quotients by g. Since b ≠ 0, g ≤ |b|
(lines 49–51), which gives the first |b|.

The quotients are treated one at a time (lines 18–32).
  n!/g divides n!, so its primes are at most n and its radical is at most 4ⁿ by P.M30532.
  b/g divides b, so its radical is at most |b|.
  (n! + b)/g divides n! + b, so its radical is at most rad(n! + b).
The radical of a product is at most the product of the radicals (lines 35–38). These bounds may
be inserted into abc because K ≥ 0: abc bounds a positive number by K times a nonnegative one
(lines 55–60).

For n = 4 and b = 3 the triple is 24, 3, −27 and g = 3. The quotients 8, 1, −9 have radical 6,
while 4⁴ · 3 · rad(27) = 2304. P.M41169 uses the inequality when n! + b is powerful.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData Nat

private lemma radical_factorial_shift_triple_le (hRadicalProperties : NaturalRadicalProperties) (hprim : SmoothRadicalBound) {b : ℤ} {n : ℕ}
    (hb : b ≠ 0) (hnb : (n ! : ℤ) + b ≠ 0) :
    integerRadical ((n ! : ℤ) / (Int.gcd (n ! : ℤ) b : ℤ) * (b / (Int.gcd (n ! : ℤ) b : ℤ)) *
        (-((n ! : ℤ) + b) / (Int.gcd (n ! : ℤ) b : ℤ))) ≤
      4 ^ n * b.natAbs * integerRadical ((n ! : ℤ) + b) := by
  obtain ⟨hmul, -, hle, hdvd⟩ := hRadicalProperties
  set g : ℤ := (Int.gcd (n ! : ℤ) b : ℤ)
  have hfac : ((n ! : ℤ) / g).natAbs ∣ n ! :=
    Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd (Int.gcd_dvd_left _ _))
  have hb' : (b / g).natAbs ∣ b.natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd (Int.gcd_dvd_right _ _))
  have hc : (-((n ! : ℤ) + b) / g).natAbs ∣ ((n ! : ℤ) + b).natAbs := by
    rw [← Int.natAbs_neg ((n ! : ℤ) + b)]
    exact Int.natAbs_dvd_natAbs.mpr
      (Int.ediv_dvd_of_dvd (dvd_neg.mpr (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _))))
  have h1 : abcRadical ((n ! : ℤ) / g).natAbs ≤ 4 ^ n :=
    hprim _ n (ne_zero_of_dvd_ne_zero n.factorial_ne_zero hfac) fun p hp hpd ↦
      (hp.dvd_factorial).mp (hpd.trans hfac)
  have h2 : abcRadical (b / g).natAbs ≤ b.natAbs :=
    (hdvd _ _ hb' (Int.natAbs_ne_zero.mpr hb)).trans (hle _ (Int.natAbs_pos.mpr hb))
  have h3 : abcRadical (-((n ! : ℤ) + b) / g).natAbs ≤ abcRadical ((n ! : ℤ) + b).natAbs :=
    hdvd _ _ hc (Int.natAbs_ne_zero.mpr hnb)
  simp only [integerRadical, Int.natAbs_mul]
  set c : ℤ := -((n ! : ℤ) + b)
  calc _ ≤ abcRadical (((n ! : ℤ) / g).natAbs * (b / g).natAbs) * abcRadical (c / g).natAbs := hmul _ _
    _ ≤ abcRadical ((n ! : ℤ) / g).natAbs * abcRadical (b / g).natAbs * abcRadical (c / g).natAbs :=
        Nat.mul_le_mul_right _ (hmul _ _)
    _ ≤ _ := by gcongr

theorem factorial_shift_radical_consequence : ShiftedFactorialBoundOfIntegerAbc := by
  intro hRadicalProperties hprim ε K hε hE b n hb hnb
  have hfac : (n ! : ℤ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have key := hE (n ! : ℤ) b (-((n ! : ℤ) + b)) (by ring) hfac hb (neg_ne_zero.mpr hnb)
  have hR := radical_factorial_shift_triple_le hRadicalProperties hprim hb hnb
  have hFactLeMax : (n ! : ℝ) ≤ ((max |(n ! : ℤ)| (max |b| |-((n ! : ℤ) + b)|) : ℤ) : ℝ) := by
    have : (n ! : ℤ) ≤ max |(n ! : ℤ)| (max |b| |-((n ! : ℤ) + b)|) :=
      (le_abs_self _).trans (le_max_left _ _)
    exact_mod_cast this
  have hg : (Int.gcd (n ! : ℤ) b : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast Nat.gcd_le_right _ (Int.natAbs_pos.mpr hb)
  have hpos : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  set g : ℤ := (Int.gcd (n ! : ℤ) b : ℤ)
  set R : ℝ := (integerRadical ((n ! : ℤ) / g * (b / g) * (-((n ! : ℤ) + b) / g)) : ℝ) with hRDef
  have hK : 0 ≤ K := by
    by_contra! hK
    have : K * (Int.gcd (n ! : ℤ) b : ℝ) * R ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK.le (by positivity))
        (Real.rpow_nonneg (by positivity) (1 + ε))
    linarith [hFactLeMax.trans key]
  have hR' : R ≤ (4 : ℝ) ^ n * |(b : ℝ)| * integerRadical ((n ! : ℤ) + b) := by
    rw [hRDef, ← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast hR
  calc (n ! : ℝ) ≤ _ := hFactLeMax.trans key
    _ ≤ _ := by gcongr

end ArithmeticResults
