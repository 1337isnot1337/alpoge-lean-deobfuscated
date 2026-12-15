/- Reading edition
Proves elementary power inequalities and monotonicity for the base growth function, then
shows by induction that iterates of it satisfy a shift bound by a power of the shift plus
two.
-/

module

public import P.Vojta.W.WittIdentityAndHeightTransferHypothesesPart2

@[expose] public section

namespace ArithmeticCore.V.FourPointHypotheses

private lemma two_mul_add_seven_le_two_pow_add_six (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma two_mul_base_mul_exp_le_pow {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := two_mul_add_seven_le_two_pow_add_six n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma pow_mul_pow_le_pow_pow {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have hCLeYPowC : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left hCLeYPowC E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (two_mul_base_mul_exp_le_pow hc hE)

private lemma monotone_base_growth (a : ℕ) : Monotone (baseGrowth a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma seven_le_add_ten_sq (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma one_le_base_growth_iterate_succ (a i b : ℕ) : 1 ≤ (baseGrowth a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma base_growth_add_le_pow (a b Q : ℕ) : baseGrowth a (b + Q) ≤ (Q + 2) ^ baseGrowth a b := by
  unfold baseGrowth
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (pow_mul_pow_le_pow_pow (by omega) (by omega) (by omega) (seven_le_add_ten_sq a))

private lemma base_growth_le_pow_of_le_pow (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    baseGrowth a x ≤ y ^ baseGrowth a M := by
  have hTwoLeYPowM : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc baseGrowth a x ≤ baseGrowth a (y ^ M) := monotone_base_growth a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ baseGrowth a M := pow_mul_pow_le_pow_pow hy (by omega) (by omega) (seven_le_add_ten_sq a)

theorem iterated_base_growth_add_bound : IteratedBaseGrowthAddBound := by
  intro a i b Q
  induction i with
  | zero => simpa using base_growth_add_le_pow a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (baseGrowth a) (i + 1) b]
    exact base_growth_le_pow_of_le_pow a (by omega) (one_le_base_growth_iterate_succ a i b) ih

end ArithmeticCore.V.FourPointHypotheses
