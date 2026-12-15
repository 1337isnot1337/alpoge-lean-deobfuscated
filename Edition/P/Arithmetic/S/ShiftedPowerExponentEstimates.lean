/- Reading edition
Combines nonvanishing of a shifted power, exponential growth and an integer reformulation
of a real estimate to derive a threshold depending on the base and shift.
-/

module
public import P.Arithmetic.F.FactorialAndPowerShiftStatements

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

namespace PowerShiftRadicalFromAbc

theorem pow_add_ne_zero_of_natAbs_le {a : ℕ} (ha : 2 ≤ a) {b : ℤ} {n : ℕ} (hn : b.natAbs ≤ n) :
    (a : ℤ) ^ n + b ≠ 0 := by
  intro h
  have hb : ((a : ℤ) ^ n).natAbs = b.natAbs := by
    rw [show (a : ℤ) ^ n = -b by omega, Int.natAbs_neg]
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hb
  have := Nat.lt_pow_self (n := n) (show 1 < a by omega)
  omega

theorem sq_le_pow_of_twice_le {a m n : ℕ} (ha : 2 ≤ a) (hn : 2 * m ≤ n) : m ^ 2 ≤ a ^ n := by
  have h1 : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
  calc m ^ 2 ≤ (2 ^ m) ^ 2 := Nat.pow_le_pow_left h1.le 2
    _ = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    _ ≤ a ^ n := Nat.pow_le_pow_left ha n

theorem nat_pow_le_of_real_radical_estimate {K₀ a n r : ℕ} {b : ℤ}
    (h : (a : ℝ) ^ n ≤ (K₀ : ℝ) * |(b : ℝ)| * ((a : ℝ) * |(b : ℝ)| * (r : ℝ)) ^ ((1 : ℝ) + 1)) :
    a ^ n ≤ (K₀ + 1) * b.natAbs ^ 3 * a ^ 2 * r ^ 2 := by
  have hB : |(b : ℝ)| = (b.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hB, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have hle : (a : ℝ) ^ n ≤ (((K₀ + 1) * b.natAbs ^ 3 * a ^ 2 * r ^ 2 : ℕ) : ℝ) := by
    refine h.trans ?_
    push_cast
    have : (0 : ℝ) ≤ (b.natAbs : ℝ) ^ 3 * (a : ℝ) ^ 2 * (r : ℝ) ^ 2 := by positivity
    nlinarith
  exact_mod_cast hle

end PowerShiftRadicalFromAbc

open PowerShiftRadicalFromAbc in
theorem shifted_power_bound_of_radical : PowerShiftRadicalFromAbc := by
  intro hMemRadical K₀ hK a ha b hb n hn
  unfold shiftedPowerPrimeThreshold at hn
  set A := (K₀ + 1) * b.natAbs ^ 3 * a ^ 2
  have hNonzero := pow_add_ne_zero_of_natAbs_le ha (show b.natAbs ≤ n by omega)
  set P := largestPrimeFactor ((a : ℤ) ^ n + b).natAbs
  have hR : integerRadical ((a : ℤ) ^ n + b) ≤ 4 ^ P := hMemRadical _
  have h1 : a ^ n ≤ A * integerRadical ((a : ℤ) ^ n + b) ^ 2 :=
    nat_pow_le_of_real_radical_estimate (by exact_mod_cast hK a b n ha hb hNonzero)
  have h2 : A ^ 2 ≤ a ^ n := sq_le_pow_of_twice_le ha (by omega)
  have hpos : 0 < a ^ n := pow_pos (by omega) n
  set R := integerRadical ((a : ℤ) ^ n + b)
  have h3 : a ^ n ≤ R ^ 4 := by
    have : a ^ n * a ^ n ≤ a ^ n * R ^ 4 :=
      calc a ^ n * a ^ n ≤ (A * R ^ 2) * (A * R ^ 2) := Nat.mul_le_mul h1 h1
        _ = A ^ 2 * R ^ 4 := by ring
        _ ≤ a ^ n * R ^ 4 := Nat.mul_le_mul_right _ h2
    exact Nat.le_of_mul_le_mul_left this hpos
  have h4 : 2 ^ n ≤ 2 ^ (8 * P) :=
    calc 2 ^ n ≤ a ^ n := Nat.pow_le_pow_left ha n
      _ ≤ R ^ 4 := h3
      _ ≤ (4 ^ P) ^ 4 := Nat.pow_le_pow_left hR 4
      _ = 2 ^ (8 * P) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
