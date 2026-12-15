/- Reading edition
Counts multiples of prime powers in complete residue ranges to show that the joint
divisibility conditions on two coordinates have density p⁻⁽ⁱ⁺ʲ⁾.
-/

module
public import P.Consequences.L.LatticeCountsAndLocalDensityStatements

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open Finset

private lemma indicator_and_eq_mul (P Q : Prop) :
    realIndicator (P ∧ Q) = realIndicator P * realIndicator Q := by
  unfold realIndicator
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma filter_pow_dvd_eq_map_mul {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    {a ∈ range (p ^ M) | p ^ i ∣ a} =
      (range (p ^ (M - i))).map ⟨(p ^ i * ·), mul_right_injective₀ (pow_pos hp i).ne'⟩ := by
  have hpos : 0 < p ^ i := pow_pos hp i
  have hM : p ^ M = p ^ i * p ^ (M - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  ext a
  simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk, hM]
  constructor
  · rintro ⟨ha, c, rfl⟩
    exact ⟨c, (Nat.mul_lt_mul_left hpos).1 ha, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(Nat.mul_lt_mul_left hpos).2 hc, dvd_mul_right _ _⟩

private lemma sum_pow_dvd_indicator {p : ℕ} (hp : 1 ≤ p) {i M : ℕ} (h : i ≤ M) :
    ∑ a ∈ range (p ^ M), realIndicator ((p : ℤ) ^ i ∣ (a : ℤ)) = (p : ℝ) ^ (M - i) := by
  classical
  simp only [realIndicator, ← Nat.cast_pow, Int.natCast_dvd_natCast]
  rw [sum_boole, filter_pow_dvd_eq_map_mul hp h, card_map, card_range, Nat.cast_pow]

theorem joint_divisibility_average : CoefficientDivisibilityDensity := by
  intro p hp i j M hi hj
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [residuePairAverage, HasCoefficientDivisibility, indicator_and_eq_mul]
  rw [← sum_mul_sum, sum_pow_dvd_indicator hp hi, sum_pow_dvd_indicator hp hj,
    Nat.cast_pow, div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hp0)) (pow_ne_zero _ hp0), one_mul,
    ← pow_add, ← pow_add, ← pow_mul]
  congr 1
  omega

end ArithmeticResults.ConductorCount2
