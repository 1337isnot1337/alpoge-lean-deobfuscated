import RationalAbc.WitnessSelection

/-!
# The second scale and the exceptional-prime budget

The local scale is the square root of the second quadratic mass.
The original witness already bounds it on both sides. The list of
tests can lose at most 4 Q J⁶ primes, and another 2 Q J + 1 losses
cover the divisors and the distinguished prime. The lower bound
J⁹ / 2 absorbs the combined loss.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal Real
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

variable {A : ArithmeticData} {n Q b C : ℕ} {J t : ℝ} {S : SizeWitness A n}

-- Project 11 · P.M14276 · lines 65–72, 88, 147–152
-- These are the numerical consequences needed for selecting the two primes.
theorem Preconditions.ranges (pre : Preconditions S b C J t Q) :
    (Q : ℝ) ≤ J ∧ 2 * (Q : ℝ) ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) ≤ J ^ 2 := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have hQt : (Q : ℝ) ^ 2 ≤ t :=
    (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Q) (by norm_num : 2 ≤ 200)).trans pre.power
  have ht : 1 ≤ t := by nlinarith
  have hJ := pre.scale.J_large
  have hb := pre.scale.b_large
  have hl : t ^ b ≤ J := (pow_le_pow_right₀ ht (by omega : b ≤ 10 * (b + 30))).trans pre.scale.short_power_le
  have hl' : t ≤ t ^ b := le_self_pow₀ ht (by omega)
  rw [pre.num.lam]
  have hceil : t ^ b ≤ (⌈t ^ b⌉₊ : ℝ) := Nat.le_ceil _
  have hround : (⌈t ^ b⌉₊ : ℝ) < t ^ b + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [hQ, hQt, hJ, hl, hl', hceil, hround]

-- Project 11 · P.M93290 · lines 92–100
-- Project 11 · P.M39455 · lines 86–95
theorem Preconditions.scale_bounds (pre : Preconditions S b C J t Q) {P : Nat.Primes}
    (hP : P ∈ S.primes) :
    (√S.κ') ^ 2 = S.κ' ∧ (Q : ℝ) ≤ √S.κ' ∧ (√S.κ') ^ 3 ≤ (P : ℕ) := by
  obtain ⟨-, hlow, hupp⟩ := pre.ranges
  obtain ⟨h₁, h₂, -, h₃⟩ := pre.num.mass
  have hl : 0 ≤ (S.lam : ℝ) := S.lam.2
  have hJ := pre.scale.J_large
  refine ⟨Real.sq_sqrt (S.mass_nonneg.trans h₂), Real.le_sqrt_of_sq_le ?_, ?_⟩
  · nlinarith [pow_le_pow_left₀ (show 0 ≤ 2 * (Q : ℝ) by positivity) hlow 2]
  · have hroot : √S.κ' ≤ (S.lam : ℝ) := Real.sqrt_le_iff.2 ⟨hl, by nlinarith⟩
    calc (√S.κ') ^ 3 ≤ (J ^ 2) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hroot.trans hupp) 3
      _ = J ^ 6 := by ring
      _ ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ _ := (pre.num.prime_range P hP).1

-- Project 11 · P.M99090 · lines 176–190, directly from the witness bound.
theorem Preconditions.room (pre : Preconditions S b C J t Q) {k : ℕ} (hk : k ≤ Q) :
    (k : ℝ) * (4 * J ^ 6) + 2 * ((Q : ℝ) * J) + 1 < S.primes.card := by
  have hQ := pre.ranges.1
  have hJ := pre.scale.J_large
  have hJ₁ : 1 ≤ J := by linarith
  have hJ₀ : 0 < J := by linarith
  have hkJ : (k : ℝ) ≤ J := (Nat.cast_le.2 hk).trans hQ
  have h₁ : (k : ℝ) * (4 * J ^ 6) ≤ J * (4 * J ^ 6) :=
    mul_le_mul_of_nonneg_right hkJ (by positivity)
  have h₂ : (Q : ℝ) * J ≤ J ^ 7 :=
    (mul_le_mul_of_nonneg_right hQ hJ₀.le).trans (by
      rw [← sq]
      exact pow_le_pow_right₀ hJ₁ (by norm_num))
  have h₃ : 1 ≤ J ^ 7 := one_le_pow₀ hJ₁
  have h₄ := mul_lt_mul_of_pos_left (show (14 : ℝ) < J ^ 2 by nlinarith)
    (show 0 < J ^ 7 by positivity)
  linarith [pre.num.count_lower]

-- Project 11 · P.M39455 · lines 109–113
theorem rank_precision {m : ℕ} (hm1 : 1 ≤ m) (hQ : Q = 100 * m ^ 3) :
    (6 : ℝ) / (Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := hm1
  have hq : 0 < Q := by rw [hQ]; positivity
  have hQ_real : (Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have hm6 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
  rw [div_le_div_iff₀ (by positivity) (by positivity), hQ_real]
  nlinarith [mul_le_mul_of_nonneg_left hm6 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]

end Selection

end RationalAbcReading.Preliminary
