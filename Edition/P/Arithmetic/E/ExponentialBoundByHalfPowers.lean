/- Reading edition
Develops a power comparison for positive natural bases that absorbs the factor 2A in 2ABⁿ
whenever the comparison exponent k satisfies n ≤ 2k.
-/

module
public import P.Arithmetic.F.FactorialAndPowerShiftStatements

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace HalfExponentPowerBound

theorem mul_pow_le_mul_sq_pow_of_le_twice (a b k n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 1 ≤ k) (hn : n ≤ 2 * k) :
    2 * a * b ^ n ≤ (2 * a * b ^ 2) ^ k := by
  rw [mul_pow, ← pow_mul]
  apply Nat.mul_le_mul
  · calc 2 * a = (2 * a) ^ 1 := (pow_one _).symm
      _ ≤ (2 * a) ^ k := Nat.pow_le_pow_right (by omega) hk
  · exact Nat.pow_le_pow_right hb (by omega)

end HalfExponentPowerBound

open HalfExponentPowerBound in
theorem half_exponent_power_bound : HalfExponentPowerBound := by
  intro A B n hA hB hn
  set h := n / 2 with hh
  have hOneLeBSq : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ hB
  have hc : 1 ≤ A * B ^ 2 := Nat.mul_le_mul hA hOneLeBSq
  have hn' : 4 * (A * B ^ 2) ≤ n := by rw [← mul_assoc]; exact hn
  clear hn
  have hOneLeProdPow : 1 ≤ A * B ^ n := Nat.mul_le_mul hA (Nat.one_le_pow _ _ hB)
  have hTwoABLe : 2 * A * B ^ 2 ≤ h + 1 := by
    have e2 : 2 * A * B ^ 2 = 2 * (A * B ^ 2) := by ring
    rw [e2]
    omega
  have hk : 1 ≤ n - h := by omega
  have hNLeTwice : n ≤ 2 * (n - h) := by omega
  have hsum : h + (n - h) = n := by omega
  have hfac : h.factorial * (h + 1) ^ (n - h) ≤ n.factorial := by
    have key : h.factorial * (h + 1) ^ (n - h) ≤ (h + (n - h)).factorial :=
      Nat.factorial_mul_pow_le_factorial
    rwa [hsum] at key
  have hPowLe : (2 * A * B ^ 2) ^ (n - h) ≤ (h + 1) ^ (n - h) := Nat.pow_le_pow_left hTwoABLe _
  have hBound := mul_pow_le_mul_sq_pow_of_le_twice A B (n - h) n hA hB hk hNLeTwice
  have hf1 : (h + 1) ^ (n - h) ≤ h.factorial * (h + 1) ^ (n - h) :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos h)
  have : 2 * A * B ^ n = 2 * (A * B ^ n) := by ring
  omega

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
