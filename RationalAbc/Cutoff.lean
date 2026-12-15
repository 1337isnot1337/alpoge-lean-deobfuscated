import RationalAbc.Height
import RationalAbc.Reduction
import RationalAbc.Growth

/-!
# Why the top argument is 12j + 65

Write q = ⌊j/11⌋ and h = 4j − q − 2. Bounding the polynomial on blocks
of eleven costs 3q in the exponent. The cube of the depth contributes 3h.
The q terms cancel, leaving 54 + 15 + 1 + 3(4j − 2) = 12j + 64.
The published bound leaves one extra unit in this last exponent.
-/

namespace RationalAbcReading

-- Project 11 · P.M12451 · lines 19–19
def CutoffBound : Prop := ∀ j : ℕ, 2 ≤ j → cutoffAt (heightEnvelope explicitGrowth) j ≤ tower 2 (12 * j + 65)

-- Project 11 · P.M12451 · lines 23–23
def CutoffReduction : Prop := SizeBound → HeightBound → CutoffBound

-- Project 11 · P.M74499 · lines 69–78
-- Bound j²(j + 300) at the right endpoint 11q + 10 of each block.
theorem polynomial_factor_bound (j : ℕ) : j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

-- Project 11 · P.M74499 · lines 80–117 · adapted
-- Compare the exponents 7 · 200 and (D + 1)² before applying the bound on m.
-- At the explicit growth function we may take K = 2^26 times (depth + 1).
theorem cutoff_of_height : CutoffReduction := by
  intro hSize hHeight j hj
  have hMinExponent : 6 ≤ depthExponent j := by unfold depthExponent; omega
  have hDepth : 64 ≤ depth j := (Nat.pow_le_pow_right (by norm_num) hMinExponent : 2 ^ 6 ≤ 2 ^ depthExponent j)
  have hDepthCube : (depth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * depthExponent j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * depth j ^ 3
    generalize depth j = D at hDepth
    nlinarith [Nat.mul_le_mul_right (D * D) hDepth, Nat.mul_le_mul_right D hDepth]
  have H := hHeight hSize explicitGrowth (2 ^ 26 * (depth j + 1)) j hj (by omega) fun m hm => by
    generalize depth j = D at hDepth hm
    have sq : 7 * 200 ≤ (D + 1) ^ 2 := by nlinarith
    have h₁ : 100 ^ 200 ≤ m :=
      calc 100 ^ 200 ≤ (2 ^ 7) ^ 200 := Nat.pow_le_pow_left (by norm_num) 200
        _ ≤ 2 ^ (D + 1) ^ 2 := by rw [← pow_mul]; gcongr
        _ ≤ m := hm
    have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
      calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) := Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
          rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
        _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
    -- The powers used to bound the base sum to 1 + 600 + 200 = 801.
    have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1 : 0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold growthParameter orderCutoff
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  -- Combine the quadratic factor from the height with the linear one from K.
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (depth j + 1) ^ 2 * (2 ^ 26 * (depth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (depth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * depthExponent j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (polynomial_factor_bound j)) hDepthCube
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * depthExponent j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) := Nat.pow_le_pow_right (by norm_num) (by unfold depthExponent; omega)

-- Project 11 · P.M95433 · lines 25–26 · adapted
-- Assemble the two numerical inputs independently of the certificate argument.
theorem cutoff_bound : CutoffBound :=
  cutoff_of_height instanceSize_bound height_bound

end RationalAbcReading
