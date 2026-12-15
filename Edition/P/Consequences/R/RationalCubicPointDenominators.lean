/- Reading edition
Shows that rational solutions of y² = x³ + Ax + B with integral coefficients have x
denominator b² and integral b³y by comparing reduced denominators.
-/

module
public import P.Consequences.E.EllipticIntegralityAndPrimitiveDivisors

namespace ArithmeticResults

private lemma cubic_eval_eq_num_div_den_cube (A B : ℤ) (x : ℚ) :
    x ^ 3 + A * x + B =
      ((x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 : ℤ) : ℚ) /
        (((x.den : ℤ) ^ 3 : ℤ) : ℚ) := by
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have hD : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  rw [eq_div_iff (by positivity)]
  push_cast
  rw [hx]
  ring

private lemma cubic_num_coprime_den_cube (A B : ℤ) (x : ℚ) :
    IsCoprime (x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3)
      ((x.den : ℤ) ^ 3) := by
  have h : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using x.reduced
  apply IsCoprime.pow_right
  have hsum : x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 =
      x.num ^ 3 + (A * x.num * x.den + B * x.den ^ 2) * x.den := by ring
  rw [hsum]
  exact (h.pow_left (m := 3)).add_mul_right_left _

private lemma y_den_sq_eq_x_den_cube (A B : ℤ) (x y : ℚ) (h : y ^ 2 = x ^ 3 + A * x + B) :
    y.den ^ 2 = x.den ^ 3 := by
  have h1 : (y ^ 2).den = y.den ^ 2 := Rat.den_pow y 2
  have h2 : (x ^ 3 + A * x + B).den = x.den ^ 3 := by
    rw [cubic_eval_eq_num_div_den_cube]
    have hc := Int.isCoprime_iff_gcd_eq_one.mp (cubic_num_coprime_den_cube A B x)
    have := Rat.den_div_eq_of_coprime (by positivity) hc
    exact_mod_cast this
  rw [← h1, ← h2, h]

public theorem rational_cubic_point_denominators : DenominatorIsSquare := by
  intro A B x y h
  have he := y_den_sq_eq_x_den_cube A B x y h
  have hD : 0 < x.den := x.den_pos
  have hdvd : x.den ∣ y.den := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, he]
    exact pow_dvd_pow _ (by norm_num)
  obtain ⟨f, hf⟩ := hdvd
  have hDeg4 : x.den = f ^ 2 := by
    rw [hf] at he
    have h2 : x.den ^ 2 * f ^ 2 = x.den ^ 2 * x.den := by rw [← mul_pow, he]; ring
    exact (Nat.eq_of_mul_eq_mul_left (by positivity) h2).symm
  refine ⟨f, hDeg4, y.num, ?_⟩
  have hyEq2 : y.den = f ^ 3 := by rw [hf, hDeg4]; ring
  have hy : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  rw [hy, hyEq2]
  push_cast
  ring

end ArithmeticResults
