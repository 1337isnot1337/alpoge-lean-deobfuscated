/- Reading edition
P.M19354 · What does abc say about z^d + r = c · n! ?

Let z, r and c be nonzero integers and d ≥ 1. The integer abc inequality with ε > 0
and constant K gives
  |z|^d ≤ K (|z| |r| |c| 4^n)^(1 + ε).
On the right, |z| appears without the exponent d, and n! is replaced by 4^n.

Apply abc to z^d, r and −c · n!, which have sum 0. Let g be the gcd of the first two. It
divides the third as well. The radical (the product of the distinct primes) of the three
quotients by g is bounded factor by factor (source lines 16–63).
- rad(z^d/g) ≤ rad(z^d) = rad(z) ≤ |z| (lines 30–34).
- g · rad(r/g) ≤ g · |r/g| = |r|. This uses up the factor g in the abc inequality (lines
  35–44).
- rad(c · n!/g) ≤ rad(c) rad(n!) ≤ |c| 4^n. Every prime dividing n! is at most n, and the
  product of these primes is at most 4^n by P.M30532 (lines 45–53).

For 11² − 1 = 5! we have g = 1, and the radical of 121 · 1 · 120 is 11 · 30 = 330. The bound
is 11 · 4⁵ = 11264.

The abc inequality contains g · ρ^(1 + ε), where ρ is the radical above. Since g ≥ 1, this is
at most (gρ)^(1 + ε), and the bound for gρ applies (lines 65–78). Here K ≥ 0, because
|z|^d is positive. The same step occurs in P.M21766. P.M62777 takes r = R(z),
with R the remainder of P.M13568.
-/

module

public import P.Consequences.A.AbcCorollaryBoundsAndImplications

public section

namespace ArithmeticResults

open StatementData

private lemma integer_radical_mul_three_le (hmul : ∀ m n : ℕ, abcRadical (m * n) ≤ abcRadical m * abcRadical n) (x y w : ℤ) :
    integerRadical (x * y * w) ≤ integerRadical x * integerRadical y * integerRadical w := by
  simp only [integerRadical, Int.natAbs_mul]
  exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))

private lemma gcd_mul_radical_le (hRad : NaturalRadicalProperties) (hprim : SmoothRadicalBound) {z r c : ℤ}
    {d n : ℕ} (hd : 1 ≤ d) (hz : z ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (h : z ^ d + r = c * (n.factorial : ℤ)) :
    Int.gcd (z ^ d) r * integerRadical (z ^ d / (Int.gcd (z ^ d) r : ℤ) * (r / (Int.gcd (z ^ d) r : ℤ)) *
      (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) ≤
        z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := by
  obtain ⟨hmul, hRadAux, hle, hmono⟩ := hRad
  have hga : (Int.gcd (z ^ d) r : ℤ) ∣ z ^ d := Int.gcd_dvd_left ..
  have hgb : (Int.gcd (z ^ d) r : ℤ) ∣ r := Int.gcd_dvd_right ..
  have hGcdDvd : (Int.gcd (z ^ d) r : ℤ) ∣ -(c * (n.factorial : ℤ)) := by
    rw [dvd_neg, ← h]
    exact dvd_add hga hgb
  have hRhsNeZero : -(c * (n.factorial : ℤ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero))
  have h₁ : integerRadical (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ z.natAbs :=
    calc integerRadical (z ^ d / (Int.gcd (z ^ d) r : ℤ)) ≤ integerRadical (z ^ d) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd hga)) (by simp [hz])
      _ = abcRadical z.natAbs := by rw [integerRadical, Int.natAbs_pow, hRadAux _ _ hd]
      _ ≤ z.natAbs := hle _ (Int.natAbs_pos.mpr hz)
  have h₂ : Int.gcd (z ^ d) r * integerRadical (r / (Int.gcd (z ^ d) r : ℤ)) ≤ r.natAbs := by
    have hq : r / (Int.gcd (z ^ d) r : ℤ) ≠ 0 := by
      intro h0
      exact hr (by rw [← Int.mul_ediv_cancel' hgb, h0, mul_zero])
    calc Int.gcd (z ^ d) r * integerRadical (r / (Int.gcd (z ^ d) r : ℤ))
        ≤ Int.gcd (z ^ d) r * (r / (Int.gcd (z ^ d) r : ℤ)).natAbs :=
          Nat.mul_le_mul_left _ (hle _ (Int.natAbs_pos.mpr hq))
      _ = r.natAbs := by
          conv_rhs => rw [← Int.mul_ediv_cancel' hgb]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
  have h₃ : integerRadical (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) ≤ c.natAbs * 4 ^ n :=
    calc integerRadical (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))
        ≤ integerRadical (-(c * (n.factorial : ℤ))) :=
          hmono _ _ (Int.natAbs_dvd_natAbs.mpr (Int.ediv_dvd_of_dvd hGcdDvd)) (by simpa using hRhsNeZero)
      _ ≤ abcRadical c.natAbs * abcRadical n.factorial := by
          simpa [integerRadical, Int.natAbs_mul] using hmul c.natAbs n.factorial
      _ ≤ c.natAbs * 4 ^ n :=
          Nat.mul_le_mul (hle _ (Int.natAbs_pos.mpr hc))
            (hprim _ _ n.factorial_ne_zero fun p hp hpd => (hp.dvd_factorial).mp hpd)
  calc Int.gcd (z ^ d) r * integerRadical (z ^ d / (Int.gcd (z ^ d) r : ℤ) *
        (r / (Int.gcd (z ^ d) r : ℤ)) * (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)))
      ≤ Int.gcd (z ^ d) r * (integerRadical (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          integerRadical (r / (Int.gcd (z ^ d) r : ℤ)) *
          integerRadical (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ))) :=
        Nat.mul_le_mul_left _ (integer_radical_mul_three_le hmul _ _ _)
    _ = integerRadical (z ^ d / (Int.gcd (z ^ d) r : ℤ)) *
          (Int.gcd (z ^ d) r * integerRadical (r / (Int.gcd (z ^ d) r : ℤ))) *
          integerRadical (-(c * (n.factorial : ℤ)) / (Int.gcd (z ^ d) r : ℤ)) := by ring
    _ ≤ z.natAbs * r.natAbs * (c.natAbs * 4 ^ n) := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

private lemma absorb_gcd_into_rpow_bound {ε K M g R X : ℝ} (hε : 0 < ε) (hM : 0 < M) (hg : 1 ≤ g)
    (hR : 0 ≤ R) (hX : g * R ≤ X) (h : M ≤ K * g * R ^ (1 + ε)) : M ≤ K * X ^ (1 + ε) := by
  have hb : g * R ^ (1 + ε) ≤ X ^ (1 + ε) :=
    calc g * R ^ (1 + ε) ≤ g ^ (1 + ε) * R ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hg (by linarith)) (by positivity)
      _ = (g * R) ^ (1 + ε) := (Real.mul_rpow (by positivity) hR).symm
      _ ≤ X ^ (1 + ε) := Real.rpow_le_rpow (by positivity) hX (by linarith)
  have hK : 0 ≤ K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hK).le (by positivity : 0 ≤ g * R ^ (1 + ε))
    rw [← mul_assoc] at this
    linarith
  calc M ≤ K * (g * R ^ (1 + ε)) := by rwa [← mul_assoc]
    _ ≤ K * X ^ (1 + ε) := mul_le_mul_of_nonneg_left hb hK

theorem factorial_bound_of_triple_bound : PowerFactorialBoundOfIntegerAbc := by
  intro hRad hprim ε K hε hK z r c d n hd hz hr hc h
  have key := hK (z ^ d) r (-(c * (n.factorial : ℤ))) (by rw [← h]; ring) (pow_ne_zero _ hz) hr
    (neg_ne_zero.mpr (mul_ne_zero hc (by exact_mod_cast n.factorial_ne_zero)))
  have hAbsPowLe : |(z : ℝ)| ^ d ≤ ((max |z ^ d| (max |r| |-(c * (n.factorial : ℤ))|) : ℤ) : ℝ) := by
    rw [← abs_pow]
    exact_mod_cast le_max_left _ _
  have hRadCast := (Nat.cast_le (α := ℝ)).mpr (gcd_mul_radical_le hRad hprim hd hz hr hc h)
  push_cast [Nat.cast_natAbs, Int.cast_abs] at hRadCast
  refine absorb_gcd_into_rpow_bound hε (pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hz)) _) ?_
    (Nat.cast_nonneg _) (hRadCast.trans_eq (by ring)) (hAbsPowLe.trans key)
  exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hr

end ArithmeticResults
