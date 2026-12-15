import Statements.AbcInequalityRationals
import Mathlib

/-!
# From rational abc to radicals of Fibonacci numbers

Every bound below starts from `NaturalInequalityAt ε K`, the abc inequality for coprime
natural numbers `a + b = c` with one exponent `1 + ε` and one constant `K`. It is the
definition used in the public statement `AbcInequalityRationals.Statement`.
-/

open AbcInequalityRationals.AbcStatement

namespace FibonacciRadical

/-! ## Two facts about radicals -/

lemma radical_pos (m : ℕ) : 0 < naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- To bound a radical, it is enough to find a number divisible by the same primes. -/
lemma radical_le_of_primes {m M : ℕ} (hM : 0 < M) (primes : ∀ p, p.Prime → p ∣ m → p ∣ M) :
    naturalRadical m ≤ M :=
  Nat.le_of_dvd hM <| Finset.prod_primes_dvd M
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).prime)
    (fun p hp => primes p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))

lemma prime_dvd_radical {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) (div : p ∣ m) :
    p ∣ naturalRadical m :=
  Finset.dvd_prod_of_mem _ (hp.mem_primeFactors div hm)

/-! ## abc for two numbers with a common factor -/

/-- The triple `1 + 1 = 2` shows that an abc constant is positive. -/
lemma constant_pos {ε K : ℝ} (abc : NaturalInequalityAt ε K) : 0 < K := by
  have two := abc 1 1 2 one_pos one_pos (by decide) rfl
  by_contra nonpos
  have : K * (naturalRadical (1 * 1 * 2) : ℝ) ^ (1 + ε) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (not_lt.1 nonpos) (by positivity)
  norm_num at two
  norm_num at this
  linarith

-- Project 05 · P.M00895 · lines 67–93 · adapted
-- The terms are positive here, so the case split on signs in lines 12–65 is not needed.
/-- Divide by the common factor, apply abc, and multiply back. The factor appears once on
the right, outside the power. -/
theorem abc_with_common_factor {ε K : ℝ} (hε : 0 < ε) (abc : NaturalInequalityAt ε K)
    {a b M : ℕ} (ha : 0 < a) (hb : 0 < b) (hM : 0 < M)
    (primes : ∀ p, p.Prime → p ∣ a * b * (a + b) → p ∣ M) :
    ((a + b : ℕ) : ℝ) ≤ K * Nat.gcd a b * (M : ℝ) ^ (1 + ε) := by
  have hK := constant_pos abc
  obtain ⟨u, v, coprime, hu, hv⟩ := Nat.exists_coprime a b
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  generalize Nat.gcd a b = g at *
  subst hu hv
  have small : naturalRadical (u * v * (u + v)) ≤ M :=
    radical_le_of_primes hM fun p hp div => primes p hp <| div.trans ⟨g ^ 3, by ring⟩
  have key := abc u v (u + v) (Nat.pos_of_mul_pos_right ha) (Nat.pos_of_mul_pos_right hb)
    coprime rfl
  calc ((u * g + v * g : ℕ) : ℝ) = g * ((u + v : ℕ) : ℝ) := by push_cast; ring
    _ ≤ g * (K * (naturalRadical (u * v * (u + v)) : ℝ) ^ (1 + ε)) := by gcongr
    _ ≤ g * (K * (M : ℝ) ^ (1 + ε)) := by gcongr
    _ = K * g * (M : ℝ) ^ (1 + ε) := by ring

/-! ## Squares of Fibonacci and Lucas numbers differ by four -/

/-- The Lucas numbers `2, 1, 3, 4, 7, 11, 18, …`. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

lemma lucas_add_fib (n : ℕ) : lucas n + Nat.fib n = 2 * Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    rw [lucas, Nat.fib_add_two (n := n + 1)]
    have := Nat.fib_add_two (n := n)
    omega

-- Project 05 · P.M30871 · lines 8–18 · adapted
theorem lucas_sq (n : ℕ) : (lucas n : ℤ) ^ 2 = 5 * (Nat.fib n : ℤ) ^ 2 + 4 * (-1) ^ n := by
  have step (n : ℕ) : (Nat.fib (n + 1) : ℤ) ^ 2 - Nat.fib (n + 1) * Nat.fib n -
      (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.fib_add_two, pow_succ]
      push_cast
      linear_combination -ih
  have line : (lucas n : ℤ) = 2 * Nat.fib (n + 1) - Nat.fib n := by
    have := lucas_add_fib n
    omega
  rw [line]
  linear_combination 4 * step n

/-- The parity of `n` decides on which side of the sum the number 4 stands. -/
theorem lucas_sum (n : ℕ) :
    5 * Nat.fib n ^ 2 + 4 = lucas n ^ 2 ∨ lucas n ^ 2 + 4 = 5 * Nat.fib n ^ 2 := by
  have square := lucas_sq n
  rcases n.even_or_odd with even | odd
  · left
    rw [even.neg_one_pow] at square
    zify
    linarith
  · right
    rw [odd.neg_one_pow] at square
    zify
    linarith

/-- The common factor is 4 when `3 ∣ n` and 1 otherwise. -/
theorem common_factor (n : ℕ) : Nat.gcd (5 * Nat.fib n ^ 2) 4 = if 3 ∣ n then 4 else 1 := by
  have even_iff : 2 ∣ Nat.fib n ↔ 3 ∣ n := by
    refine ⟨fun two => ?_, fun three => Nat.fib_dvd 3 n three⟩
    have same := Nat.fib_gcd 3 n
    rw [show Nat.fib 3 = 2 from rfl, Nat.gcd_eq_left two] at same
    rcases (Nat.dvd_prime Nat.prime_three).1 (Nat.gcd_dvd_left 3 n) with one | three
    · simp [one] at same
    · exact Nat.gcd_eq_left_iff_dvd.1 three
  split_ifs with three
  · obtain ⟨k, hk⟩ := even_iff.2 three
    exact Nat.gcd_eq_right ⟨5 * k ^ 2, by rw [hk]; ring⟩
  · have odd : Nat.Coprime (Nat.fib n) 2 :=
      ((Nat.prime_two.coprime_iff_not_dvd).2 fun two => three (even_iff.1 two)).symm
    exact Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow 2 2 odd)

lemma lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => exact two_pos
  | one => exact one_pos
  | more n h₀ _ => exact Nat.add_pos_left h₀ _

lemma lucas_le {n : ℕ} (hn : 1 ≤ n) : lucas n ≤ 3 * Nat.fib n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have sum : lucas (m + 1) + Nat.fib (m + 1) = 2 * Nat.fib (m + 2) := lucas_add_fib (m + 1)
  have next := Nat.fib_add_two (n := m)
  have mono := Nat.fib_le_fib_succ (n := m)
  omega

/-! ## The radical bound -/

-- Project 05 · P.M79643 · lines 10–88 · adapted
-- The source bounds F² through the integer form of abc. This keeps the factor 5 on the left.
/-- All primes of `5F² · L² · 4` divide `10 · L · rad F`, which is at most `30 · F · rad F`. -/
theorem fib_sq_le {ε K : ℝ} (hε : 0 < ε) (abc : NaturalInequalityAt ε K) {n : ℕ} (hn : 1 ≤ n) :
    5 * (Nat.fib n : ℝ) ^ 2 ≤
      4 * K * (30 * Nat.fib n * naturalRadical (Nat.fib n)) ^ (1 + ε) := by
  have hK := constant_pos abc
  have hF : 0 < Nat.fib n := Nat.fib_pos.2 hn
  have hL := lucas_pos n
  have hR := radical_pos (Nat.fib n)
  have sum := lucas_sum n
  have short := lucas_le hn
  have support (p : ℕ) (hp : p.Prime) (div : p ∣ 5 * Nat.fib n ^ 2 * lucas n ^ 2 * 4) :
      p ∣ 10 * lucas n * naturalRadical (Nat.fib n) := by
    rcases hp.dvd_mul.1 div with div | four
    · rcases hp.dvd_mul.1 div with div | inL
      · rcases hp.dvd_mul.1 div with five | inF
        · exact ((five.trans (by norm_num)).mul_right _).mul_right _
        · exact (prime_dvd_radical hp hF.ne' (hp.dvd_of_dvd_pow inF)).mul_left _
      · exact ((hp.dvd_of_dvd_pow inL).mul_left _).mul_right _
    · have two : p ∣ 2 := hp.dvd_of_dvd_pow (n := 2) (by simpa using four)
      exact ((two.trans (by norm_num)).mul_right _).mul_right _
  generalize Nat.fib n = F at *
  generalize lucas n = L at *
  have hM : 0 < 10 * L * naturalRadical F := by positivity
  have main : 5 * (F : ℝ) ^ 2 ≤ K * 4 * ((10 * L * naturalRadical F : ℕ) : ℝ) ^ (1 + ε) := by
    -- In both cases the other term of the sum is 4, so the common factor divides 4.
    rcases sum with sum | sum
    · have bound := abc_with_common_factor hε abc (a := 5 * F ^ 2) (b := 4) (by positivity)
        (by norm_num) hM fun p hp div => support p hp (by rw [sum] at div; convert div using 1; ring)
      have common : Nat.gcd (5 * F ^ 2) 4 ≤ 4 := Nat.gcd_le_right _ (by norm_num)
      calc 5 * (F : ℝ) ^ 2 ≤ ((5 * F ^ 2 + 4 : ℕ) : ℝ) := by push_cast; linarith
        _ ≤ _ := bound
        _ ≤ _ := by gcongr; exact_mod_cast common
    · have bound := abc_with_common_factor hε abc (a := L ^ 2) (b := 4) (by positivity)
        (by norm_num) hM fun p hp div => support p hp (by rw [sum] at div; convert div using 1; ring)
      have common : Nat.gcd (L ^ 2) 4 ≤ 4 := Nat.gcd_le_right _ (by norm_num)
      calc 5 * (F : ℝ) ^ 2 = ((L ^ 2 + 4 : ℕ) : ℝ) := by rw [sum]; push_cast; ring
        _ ≤ _ := bound
        _ ≤ _ := by gcongr; exact_mod_cast common
  have size : ((10 * L * naturalRadical F : ℕ) : ℝ) ≤ 30 * F * naturalRadical F := by
    have : (L : ℝ) ≤ 3 * F := by exact_mod_cast short
    push_cast
    calc 10 * (L : ℝ) * naturalRadical F ≤ 10 * (3 * F) * naturalRadical F := by gcongr
      _ = _ := by ring
  calc 5 * (F : ℝ) ^ 2 ≤ _ := main
    _ ≤ K * 4 * (30 * F * naturalRadical F) ^ (1 + ε) := by gcongr
    _ = _ := by ring

-- Project 05 · P.M24302 · lines 17–47 · adapted
/-- Solve the previous inequality for the radical. The exponent on the left is below 1 and
tends to 1 as `ε` tends to 0. -/
theorem radical_bound {ε K : ℝ} (hε : 0 < ε) (abc : NaturalInequalityAt ε K) {n : ℕ}
    (hn : 1 ≤ n) : (Nat.fib n : ℝ) ^ ((1 - ε) / (1 + ε)) ≤
      30 * (4 * K / 5) ^ (1 + ε)⁻¹ * naturalRadical (Nat.fib n) := by
  have hK := constant_pos abc
  have hF : (0 : ℝ) < Nat.fib n := by exact_mod_cast Nat.fib_pos.2 hn
  have square := fib_sq_le hε abc hn
  have hR : (0 : ℝ) ≤ naturalRadical (Nat.fib n) := by positivity
  generalize (naturalRadical (Nat.fib n) : ℝ) = R at *
  generalize (Nat.fib n : ℝ) = F at *
  have root : (F ^ 2) ^ (1 + ε)⁻¹ ≤ (4 * K / 5) ^ (1 + ε)⁻¹ * (30 * F * R) := by
    calc (F ^ 2) ^ (1 + ε)⁻¹ ≤ (4 * K / 5 * (30 * F * R) ^ (1 + ε)) ^ (1 + ε)⁻¹ := by
          gcongr
          linarith
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.rpow_rpow_inv (by positivity) (by positivity)]
  have split : F ^ ((1 - ε) / (1 + ε)) * F = (F ^ 2) ^ (1 + ε)⁻¹ := by
    rw [← Real.rpow_add_one hF.ne', ← Real.rpow_natCast_mul hF.le]
    congr 1
    field_simp
    push_cast
    ring
  refine le_of_mul_le_mul_right ?_ hF
  calc F ^ ((1 - ε) / (1 + ε)) * F ≤ _ := split.trans_le root
    _ = _ := by ring

-- Project 05 · P.M24302 · lines 17–47 · adapted
/-- The form used in the source: every exponent `1 - δ` below 1 is allowed. -/
theorem radical_lower (abc : ∀ ε > 0, ∃ K, NaturalInequalityAt ε K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      c * (Nat.fib n : ℝ) ^ (1 - δ) ≤ naturalRadical (Nat.fib n) := by
  obtain ⟨K, hK⟩ := abc (δ / 2) (half_pos hδ)
  have pos := constant_pos hK
  have hC : 0 < 30 * (4 * K / 5) ^ (1 + δ / 2)⁻¹ := by positivity
  refine ⟨(30 * (4 * K / 5) ^ (1 + δ / 2)⁻¹)⁻¹, inv_pos.2 hC, fun n hn => ?_⟩
  rw [inv_mul_le_iff₀ hC]
  refine le_trans ?_ (radical_bound (half_pos hδ) hK hn)
  have one : (1 : ℝ) ≤ Nat.fib n := by exact_mod_cast Nat.fib_pos.2 hn
  refine Real.rpow_le_rpow_of_exponent_le one ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg δ]

/-! ## The constants of the published statement -/

lemma one_le_tower (x : ℕ) : 1 ≤ tower 3 x := Nat.one_le_two_pow

/-- The published family, read at `ε = 1 / (k + 1)`. The exponent becomes `k / (k + 2)`. -/
theorem explicit_radical_bound (abc : AbcInequalityRationals.Statement) (k : ℕ) {n : ℕ}
    (hn : 1 ≤ n) : (Nat.fib n : ℝ) ^ ((k : ℝ) / (k + 2)) ≤
      30 * (tower 3 (12 * k + 90) : ℕ) * naturalRadical (Nat.fib n) := by
  have bound := radical_bound (by positivity) (abc k) hn
  have exponent : (1 - 1 / ((k : ℝ) + 1)) / (1 + 1 / (k + 1)) = k / (k + 2) := by
    field_simp
    ring
  rw [exponent] at bound
  refine bound.trans ?_
  have large : (1 : ℝ) ≤ (tower 3 (12 * k + 90) : ℕ) := by exact_mod_cast one_le_tower _
  generalize ((tower 3 (12 * k + 90) : ℕ) : ℝ) = T at *
  gcongr
  calc (4 * T / 5) ^ (1 + 1 / ((k : ℝ) + 1))⁻¹ ≤ T ^ (1 + 1 / ((k : ℝ) + 1))⁻¹ := by
        gcongr
        linarith
    _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le large <|
        inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
    _ = T := Real.rpow_one T

end FibonacciRadical
