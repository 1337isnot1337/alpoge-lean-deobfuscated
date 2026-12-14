import Mathlib
import RationalAbc.Size

/-!
# Rational abc from a logarithmic bound above a cutoff

Reading edition of the last reduction in project 11, Alpöge–Anonymous–Claude.
The input is a family of bounds for large c. This excerpt explains how they
give the published inequality for *all* c. Constructing the family is upstream.

The two helper lemmas and the reduction proof follow P.M86911, lines 5–54.
The final specialization adapts P.M12451, lines 31–35, with the cutoff made
an explicit parameter. This edition has not been compiled.
-/

namespace RationalAbcReading

-- Multiply the distinct prime divisors, counting each just once.
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

-- Iterate x ↦ 2^x exactly h times.
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

-- The public goal, with ε = 1/(n+1) and an explicit constant.
def AbcInequality : Prop := ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

-- The estimate is only needed when log c reaches B. See P.M41697, lines 104–105.
def LogRadicalAbove (j B : ℕ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → B ≤ Real.log c →
  (1 - 1 / j) * Real.log c < Real.log (naturalRadical (a * b * c))

-- P.M09223, lines 52–53. Pay one extra exponential to remove the cutoff.
def ThresholdReduction : Prop := ∀ n B x : ℕ, B ≤ tower 2 x → LogRadicalAbove (n + 2) B →
  NaturalInequalityAt (1 / (n + 1)) (tower 3 (x + 1) : ℕ)

-- The small-c case will use c < exp B ≤ 4^B.
private lemma exp_le_four_pow (B : ℕ) : Real.exp B ≤ (4 : ℝ) ^ B := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) B

-- Increasing the top argument by one squares the double exponential.
-- This absorbs 2 * B in the exponent of 4^B.
private lemma four_pow_le_tower (B x : ℕ) (hB : B ≤ tower 2 x) :
    4 ^ B ≤ tower 3 (x + 1) := by
  have hB' : B ≤ 2 ^ 2 ^ x := by simpa [tower] using hB
  have h1 : 2 ≤ 2 ^ 2 ^ x :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have h2 : 2 ^ 2 ^ (x + 1) = 2 ^ 2 ^ x * 2 ^ 2 ^ x := by rw [pow_succ, pow_mul, sq]
  have hT : 2 * B ≤ 2 ^ 2 ^ (x + 1) := by rw [h2]; nlinarith
  simp only [tower]
  calc 4 ^ B = 2 ^ (2 * B) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) hT

-- Combine the two regimes. Each one bounds c by one factor of the target.
-- The other factor is always at least one.
theorem abc_of_log_radical_bound : ThresholdReduction := by
  intro n B x hB hAbove a b c ha hb hab hc
  set R : ℕ := naturalRadical (a * b * c) with hR
  set K : ℕ := tower 3 (x + 1) with hKdef
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hRadPos : 0 < R := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hRadPos
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hRadPow : (1 : ℝ) ≤ (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    Real.one_le_rpow hR1 (by linarith)
  have hK : (4 : ℝ) ^ B ≤ (K : ℝ) := by exact_mod_cast four_pow_le_tower B x hB
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := (one_le_pow₀ (by norm_num)).trans hK
  -- Separate the two bounds before combining them.
  have hc : (c : ℝ) ≤ (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ∨ (c : ℝ) ≤ K := by
    rcases lt_or_ge (Real.log c) B with hlt | hLarge
    -- Below the cutoff, the tower constant alone covers c.
    · right
      have h1 : (c : ℝ) < Real.exp B := (Real.log_lt_iff_lt_exp hc0).1 hlt
      linarith [exp_le_four_pow B]
    -- Above the cutoff, the radical alone suffices.
    · left
      have h := hAbove a b c ha hb hab hc hLarge
      push_cast at h
      -- Choosing j = n + 2 makes the exponents reciprocal.
      have hExponents : (1 + 1 / ((n : ℝ) + 1)) * (1 - 1 / ((n : ℝ) + 2)) = 1 := by
        field_simp
        ring
      have hLogBound : Real.log c ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log R :=
        calc Real.log c = (1 + 1 / ((n : ℝ) + 1)) * ((1 - 1 / ((n : ℝ) + 2)) * Real.log c) := by
              rw [← mul_assoc, hExponents, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by linarith)
      rw [← Real.log_le_log_iff hc0 (by positivity), Real.log_rpow (by positivity)]
      exact hLogBound
  -- Restore the missing factor in each case.
  rcases hc with hc | hc
  · calc (c : ℝ) ≤ 1 * (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by rw [one_mul]; exact hc
      _ ≤ _ := by gcongr
  · calc (c : ℝ) ≤ K * 1 := by rw [mul_one]; exact hc
      _ ≤ _ := by gcongr

/-- Choose j = n + 2. The constant comes from 12 * (n + 2) + 65 + 1 = 12 * n + 90.
The hypotheses are precisely the two upstream estimates still needed here. -/
theorem abc_of_threshold_family (cutoff : ℕ → ℕ)
    (hAbove : ∀ j, 2 ≤ j → LogRadicalAbove j (cutoff j))
    (hSize : ∀ j, 2 ≤ j → cutoff j ≤ tower 2 (12 * j + 65)) :
    AbcInequality := by
  intro n
  have hj : 2 ≤ n + 2 := by omega
  have step := abc_of_log_radical_bound n (cutoff (n + 2)) (12 * (n + 2) + 65)
    (hSize _ hj) (hAbove _ hj)
  rw [show 12 * (n + 2) + 65 + 1 = 12 * n + 90 by omega] at step
  exact step

end RationalAbcReading
