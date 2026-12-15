import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import RationalAbc.Size

/-!
# From polynomial growth to a bound on the cutoff

Put n = depth j + 1 and k = instanceSize j. Only the growth of L n m
for m ≥ 2^(n²) matters. The lower bound on the auxiliary height ensures
we can apply this hypothesis. Its upper bound controls the cost of doing so.

The definitions build the four-argument envelope from the inside out.
The final estimate is uniform in the choice of L and the exponent K.
-/

namespace RationalAbcReading

-- Project 11 · P.M09223 · lines 20–22
def amplificationFactor (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def squareEnvelope (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

-- Project 11 · P.M67108 · lines 6–13
-- The squared radius grows at most linearly in the binary logarithm.
def logRadius (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def auxiliaryHeight (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * logRadius (c * n) ^ 2) *
  (128 * n ^ 3 * logRadius (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
-- The argument passed to L includes the square of the auxiliary height.
def scaledGrowth (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * auxiliaryHeight c n E ^ 2)
def inputScale (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def amplifiedGrowth (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (inputScale s k) (amplificationFactor a s n k) + 1) * amplificationFactor a s n k
-- Apply the outer square only after the two inner changes of scale.
def heightEnvelope (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := squareEnvelope (amplifiedGrowth (scaledGrowth L))

-- Project 11 · P.M67108 · lines 95–97
def HeightBound : Prop := SizeBound → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (depth j + 1) ^ 2 ≤ m → L (depth j + 1) m ≤ m ^ K) →
  cutoffAt (heightEnvelope L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (depth j + 1) ^ 2 * K)

-- Project 11 · P.M06157 · lines 5–108
-- Record how multiplication, powers and addition change a binary exponent.
section BinaryEstimates
variable {x y a b : ℕ}
private theorem mul_le_two_pow (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_le_two_pow (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem raise_exponent (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_two_pow (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := raise_exponent h' hab
  rw [pow_succ]
  omega
private theorem succ_le_two_pow (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := add_le_two_pow h (b := 0) le_rfl (Nat.zero_le a)
end BinaryEstimates

theorem logRadius_sq_le {b x : ℕ} (h : 6 * b ≤ 2 ^ x) : logRadius b ^ 2 ≤ 8 * x + 26 := by
  have h₁ : Nat.log 2 (6 * b) ≤ x := (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two x)
  have h₂ := Nat.sqrt_le' (Nat.log 2 (6 * b) + 1)
  unfold logRadius
  generalize Nat.sqrt (Nat.log 2 (6 * b) + 1) = r at h₂
  have h₃ : (2 * r + 3) ^ 2 ≤ 8 * r ^ 2 + 18 := by
    zify
    nlinarith [sq_nonneg (2 * (r : ℤ) - 3)]
  omega

-- The first exponential factor already clears the threshold for L.
theorem auxiliaryHeight_lower {c n E : ℕ} (hc : 0 < c) (hn : 0 < n) (hE : 0 < E) :
    2 ^ n ^ 2 ≤ auxiliaryHeight c n E := by
  have pos : 0 < logRadius (c * n) := Nat.succ_pos _
  have h : n ^ 2 ≤ c * (Nat.log 2 n + 2) * n ^ 2 * logRadius (c * n) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact ((Nat.pow_le_pow_right two_pos h).trans (Nat.le_mul_of_pos_left _ four_pos)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

-- Track the exponential and polynomial factors separately before multiplying.
theorem auxiliaryHeight_upper {c n E j : ℕ} (hj : 2 ≤ j) (hc : c ≤ 2 ^ 17 * j) (hn : 65 ≤ n) (hn' : n < 2 ^ (4 * j - 1))
    (hE : E ≤ 2 ^ (7700 * (j * n))) :
    auxiliaryHeight c n E ≤ 2 ^ (2 ^ 17 * ((160 * j + 31517) * (j * n * (j * n)))) := by
  have hMinProduct : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have hb : c * n ≤ 2 ^ (17 + j + (4 * j - 1)) :=
    mul_le_two_pow (hc.trans (mul_le_two_pow (le_refl (2 ^ 17)) Nat.lt_two_pow_self.le)) hn'.le
  have hd : logRadius (c * n) ^ 2 ≤ 40 * j + 178 :=
    (logRadius_sq_le (mul_le_two_pow (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
  have hl : Nat.log 2 n + 2 ≤ 4 * j := by
    have := Nat.log_lt_of_lt_pow (by omega) hn'
    omega
  have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * logRadius (c * n) ^ 2 ≤ 2 ^ 17 * ((160 * j + 712) * (j * n * (j * n))) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hl)) hd).trans_eq (by ring)
  have h₂ : 128 * n ^ 3 * logRadius (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤ 2 ^ (30804 * (j * n)) :=
    raise_exponent (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 128 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow hn'.le 3))
      (hd.trans Nat.lt_two_pow_self.le)) (pow_le_two_pow hb 4)) (pow_le_two_pow hE 4)) (by omega)
  have h₃ : 30804 * (j * n) * (c * n) ≤ 2 ^ 17 * (30804 * (j * n * (j * n))) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hc)).trans_eq (by ring)
  have h₄ : 0 < j * n * (j * n) := by positivity
  refine raise_exponent (mul_le_two_pow (mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (pow_le_two_pow h₂ _)) ?_
  have e : (160 * j + 31517) * (j * n * (j * n)) = (160 * j + 712) * (j * n * (j * n)) + 30805 * (j * n * (j * n)) := by
    ring
  omega

-- Substitute n and k, then estimate each input to the envelope.
theorem height_bound : HeightBound := by
  intro hS L K j hj hK hL
  have hk := hS j hj
  have hn : 65 ≤ depth j + 1 := Nat.succ_le_succ ((show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ depthExponent j by unfold depthExponent; omega)))
  have hn' : depth j + 1 < 2 ^ (4 * j - 1) := by
    have h : 2 ^ (depthExponent j + 1) ≤ 2 ^ (4 * j - 1) :=
      Nat.pow_le_pow_right two_pos (by unfold depthExponent; omega)
    rw [pow_succ] at h
    unfold depth at hn ⊢
    omega
  simp only [cutoffAt, heightEnvelope, squareEnvelope, amplifiedGrowth, scaledGrowth]
  generalize depth j + 1 = n at *
  generalize instanceSize j = k at *
  obtain ⟨a, ha, a₁, a₂⟩ : ∃ a, (4 * 2 + 2) * (3 * rankParameter j + 5) = a ∧ 0 < a ∧ a ≤ 18030 * j :=
    ⟨_, rfl, by omega, by unfold rankParameter; omega⟩
  rw [ha]
  rw [mul_assoc] at hk
  have hMinProduct : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have hSizePow := pow_le_two_pow hk 8
  -- Raising k to the eighth power costs 384jn in the exponent.
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * (j * n)) :=
    raise_exponent (add_le_two_pow (mul_le_two_pow (show 2 ≤ 2 ^ 1 by norm_num) (mul_le_two_pow (show 1000 ≤ 2 ^ 10 by norm_num) hSizePow))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : amplificationFactor a 2 n (1000 * k ^ 8) ≤ 2 ^ (1068999085 * (j * n * (j * n))) := by
    have h₁ : (2 * 2 + 3) * a * n ≤ 126210 * (j * n) :=
      (Nat.mul_le_mul_right n (show (2 * 2 + 3) * a ≤ 126210 * j by omega)).trans_eq (mul_assoc _ _ _)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * a * n) + 10 * (2 + 2) ≤ 2776621 * (j * n) := by omega
    exact raise_exponent (pow_le_two_pow hX _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  have hD := auxiliaryHeight_upper (c := (2 * 2 + 3) * a) (E := inputScale 2 (1000 * k ^ 8)) hj (by omega) hn hn'
    (raise_exponent (pow_le_two_pow hX (4 * 2 + 12)) (by omega))
  -- The lower bound will justify invoking the hypothesis on L.
  have hD' := auxiliaryHeight_lower (c := (2 * 2 + 3) * a) (n := n) (E := inputScale 2 (1000 * k ^ 8))
    (by omega) (by omega) (Nat.pow_pos (by omega))
  generalize amplificationFactor a 2 n (1000 * k ^ 8) = R at *
  generalize auxiliaryHeight ((2 * 2 + 3) * a) n (inputScale 2 (1000 * k ^ 8)) = D at *
  have hProductLeSquare : j * n ≤ j * n * (j * n) := Nat.le_mul_self _
  have e₁ : 2 ^ 28 * j ^ 2 * (j + 300) * n ^ 2 * K = 2 ^ 28 * ((j * (j * n * (j * n)) + 300 * (j * n * (j * n))) * K) := by
    ring
  rw [show (160 * j + 31517) * (j * n * (j * n)) = 160 * (j * (j * n * (j * n))) + 31517 * (j * n * (j * n)) by ring] at hD
  generalize j * n * (j * n) = U at *
  have hm : (R + 1) * D ^ 2 ≤ 2 ^ (41943040 * (j * U + 300 * U)) := raise_exponent (mul_le_two_pow (succ_le_two_pow hR) (pow_le_two_pow hD 2)) (by omega)
  -- Apply polynomial growth only after checking the argument is large enough.
  have hGrowth := (hL _ (hD'.trans ((Nat.le_self_pow two_ne_zero D).trans (Nat.le_mul_of_pos_left _ R.succ_pos)))).trans
    (pow_le_two_pow hm K)
  have hW : j * U + 300 * U ≤ (j * U + 300 * U) * K := Nat.le_mul_of_pos_right _ hK
  rw [mul_assoc] at hGrowth
  refine raise_exponent (add_le_two_pow (pow_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) hSizePow)
    (succ_le_two_pow (mul_le_two_pow (succ_le_two_pow hGrowth) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) ?_
  rw [e₁]
  omega

end RationalAbcReading
