/- Reading edition
Bounds code size, certificate depth, certificate degree and enlarged growth by powers of
two to establish the explicit coefficient bound.
-/

import P.PrimeSelection.U.UniformHeightConductorParameters
import P.PrimeSelection.E.ExplicitPowerOfTwoBounds
import P.PrimeSelection.I.IntermediateScaleAndCutoffBounds

namespace ArithmeticCore.PrimeBounds
open E AuxiliaryPolynomials

section BasicProperties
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
end BasicProperties

private theorem le_two_pow_self (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem code_size_le_two_pow {k x : ℕ} (hx : 1 ≤ x) (hk : k ≤ 2 ^ x) : ArithBounds.IntegralCoordinateTransfer.transferBound k ≤ 2 ^ (9 * x + 23) := by
  have k2 : k + 2 ≤ 2 ^ (x + 1) := add_le_two_pow hk (show 2 ≤ 2 ^ 1 by norm_num) hx
  have k1_2 : k + 1 ≤ 2 ^ (x + 1) := succ_le_two_pow hk
  have c : 16 ≤ 2 ^ 4 := by norm_num
  exact raise_exponent (mul_le_two_pow (mul_le_two_pow (show 32 ≤ 2 ^ 5 by norm_num) (pow_le_two_pow k1_2 2)) (add_le_two_pow (add_le_two_pow
    (mul_le_two_pow (mul_le_two_pow (show 128 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow k2 2)) (pow_le_two_pow k2 5)) (mul_le_two_pow c (pow_le_two_pow k2 5)) (by omega))
    (mul_le_two_pow c (pow_le_two_pow k1_2 3)) (by omega))) (by omega)

theorem certificate_depth_bounds {l : ℕ} (hl : 16 ≤ l) : 4 * l ≤ certificateDepth l ∧ 4 * (certificateDepth l + 1) ≤ 2 ^ l := by
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 8 := ⟨l - 8, by omega⟩
  have h := le_two_pow_self j
  rw [certificateDepth, show j + 8 - 3 = j + 5 from rfl, pow_add, pow_add]
  omega

theorem certificate_degree_le_two_pow {l : ℕ} (hl : 16 ≤ l) : certificateDegreeBound2 l ≤ 2 ^ (10 * (l * (certificateDepth l + 1))) := by
  obtain ⟨h₁, h₂⟩ := certificate_depth_bounds hl
  have hN : ambientDegree l ≤ 2 ^ (1 + l + l * 2) :=
    mul_le_two_pow (show 16 * l + 34 ≤ 2 ^ (1 + l) by rw [pow_add]; omega) (pow_le_two_pow (show certificateDepth l + 1 ≤ 2 ^ l by omega) 2)
  unfold certificateDegreeBound2 PolynomialElimination.certificateDegreeBound
  generalize certificateDepth l = m at *
  refine raise_exponent (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 2 * (m + 1) + 2 ≤ 2 ^ l by omega) hN)
    ((Nat.factorial_le_pow _).trans (pow_le_two_pow (show 2 * m ≤ 2 ^ l by omega) _))) (pow_le_two_pow (succ_le_two_pow hN) _)) ?_
  have : 2 * m ≤ l * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

theorem quadratic_base_le_power {d P : ℕ} (hP : 2 ≤ P) (hd : d + 1 ≤ P) :
    ArithBounds.IntegralCoordinateTransfer.transferBound (HeightElimination.requiredDegree d (88 * P) 4 (800 * P) (certificateDepth (800 * P)) (certificateDegreeBound2 (800 * P))) ≤
      2 ^ (2 ^ 17 * (P * (certificateDepth (800 * P) + 1))) := by
  obtain ⟨h₁, h₂⟩ := certificate_depth_bounds (show 16 ≤ 800 * P by omega)
  have hκ := certificate_degree_le_two_pow (show 16 ≤ 800 * P by omega)
  rw [mul_assoc 800] at hκ
  unfold HeightElimination.requiredDegree HeightElimination.baseMultiplicity HeightElimination.finiteRenamingGroup
  generalize certificateDegreeBound2 (800 * P) = κ at *
  generalize certificateDepth (800 * P) = m at *
  have u : P * 6401 ≤ P * (m + 1) := Nat.mul_le_mul_left P (by omega)
  have h₃ : (3 + d) * (d + 1) ≤ P * (m + 1) := (mul_comm _ _).trans_le (Nat.mul_le_mul hd (by omega))
  have hT := mul_le_two_pow (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num) (pow_le_two_pow (show m + 1 ≤ 2 ^ (800 * P) by omega) 2))
    (le_two_pow_self (800 * P + 4 + 1))
  have hG := mul_le_two_pow (raise_exponent (pow_le_two_pow (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num) (le_two_pow_self d)) (d + 1)) h₃) (succ_le_two_pow hκ)
  have hk := mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 100 ≤ 2 ^ 7 by norm_num) (le_two_pow_self d)) (pow_le_two_pow (le_two_pow_self (88 * P)) 4))
    ((add_comm _ _).trans_le (add_le_two_pow hG hT (by omega)))
  exact raise_exponent (code_size_le_two_pow (by omega) hk) (by omega)

theorem enlarged_growth_le_two_pow {a s n k P : ℕ} (hP : 2 ≤ P) (hs : s ≤ P) (ha : a ≤ 2 ^ 15 * P ^ 3) (hn : 0 < n)
    (hn' : 4 * n ≤ 2 ^ (800 * P)) (hk : k ≤ 2 ^ (2 ^ 17 * (P * n))) :
    enlargeGrowth explicitGrowth a s n k ≤ 2 ^ (2 ^ 85 * (P ^ 7 * n ^ 2 * n)) := by
  simp only [enlargeGrowth, AbcCriteria.squareEnvelope, amplifiedGrowth, scaledGrowth, AbcCriteria.amplificationFactor]
  obtain ⟨c, hc, c₁⟩ : ∃ c, (2 * s + 3) * ((4 * s + 2) * a) = c ∧ c ≤ 2 ^ 20 * P ^ 5 := by
    refine ⟨_, rfl, (Nat.mul_le_mul (show _ ≤ 4 * P by omega) (Nat.mul_le_mul (show _ ≤ 8 * P by omega) ha)).trans_eq ?_⟩
    ring
  rw [hc]
  have coordGrading : n ≤ 2 ^ (800 * P) := by omega
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P hn
  have hUnit2 : P * n ≤ P * n * P := Nat.le_mul_of_pos_right _ (by omega)
  have hMulBound7 := pow_le_two_pow hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (2 ^ 21 * (P * n)) :=
    raise_exponent (add_le_two_pow (mul_le_two_pow (show 2 ≤ 2 ^ 1 by norm_num) (mul_le_two_pow (show 1000 ≤ 2 ^ 10 by norm_num) hMulBound7))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) ≤ 2 ^ (2 ^ 45 * (P ^ 7 * n ^ 2)) := by
    have h₁ : (4 * s + 14) * (c * n) ≤ 11 * 2 ^ 20 * (P * n * P ^ 5) :=
      (Nat.mul_le_mul (show _ ≤ 11 * P by omega) (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    have h₂ : P * n ≤ P * n * P ^ 5 := Nat.le_mul_of_pos_right _ (by positivity)
    have h₃ : (4 * s + 14) * (c * n) + 10 * (s + 2) ≤ 2 ^ 24 * (P * n * P ^ 5) := by omega
    exact raise_exponent (pow_le_two_pow hX _) ((Nat.mul_le_mul_left _ h₃).trans_eq (by ring))
  have hE : inputScale s (1000 * k ^ 8) ≤ 2 ^ (2 ^ 25 * (P * n * P)) :=
    raise_exponent (pow_le_two_pow hX _) ((Nat.mul_le_mul_left _ (show 4 * s + 12 ≤ 16 * P by omega)).trans_eq (by ring))
  have hExponentPos : 0 < P ^ 7 * n ^ 2 := by positivity
  have hD : auxiliaryHeight c n (inputScale s (1000 * k ^ 8)) ≤ 2 ^ (2 ^ 49 * (P ^ 7 * n ^ 2)) := by
    have hb := mul_le_two_pow (c₁.trans (mul_le_two_pow (le_refl (2 ^ 20)) (pow_le_two_pow (le_two_pow_self P) 5))) coordGrading
    have hd : logRadius (c * n) ^ 2 ≤ 2 ^ 13 * P :=
      (logRadius_sq_le (mul_le_two_pow (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 2 ^ 10 * P := by
      have := (Nat.log_mono_right (b := 2) coordGrading).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * logRadius (c * n) ^ 2 ≤ 2 ^ 43 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ hl)) hd).trans_eq (by ring)
    have h₂ := raise_exponent (b := 2 ^ 28 * (P * n * P)) (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 128 ≤ 2 ^ 7 by norm_num)
      (pow_le_two_pow coordGrading 3)) (hd.trans (le_two_pow_self _))) (pow_le_two_pow hb 4)) (pow_le_two_pow hE 4)) (by omega)
    have h₃ : 2 ^ 28 * (P * n * P) * (c * n) ≤ 2 ^ 48 * (P ^ 7 * n ^ 2) :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n c₁)).trans_eq (by ring)
    exact raise_exponent (mul_le_two_pow (mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁)) (pow_le_two_pow h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * s + 14) * (c * n) + 10 * (s + 2)) = R at hR ⊢
  generalize auxiliaryHeight c n (inputScale s (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 7 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have w₂ : P * n ≤ P ^ 7 * n ^ 2 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) P) (Nat.le_self_pow two_ne_zero n)
  generalize P ^ 7 * n ^ 2 = W at *
  have hQ := raise_exponent (b := 2 ^ 62 * W) (mul_le_two_pow (pow_le_two_pow (mul_le_two_pow (show 100 ≤ 2 ^ 7 by norm_num)
    (pow_le_two_pow (mul_le_two_pow (succ_le_two_pow hR) (pow_le_two_pow hD 2)) 3)) 200) (pow_le_two_pow (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2))) (by omega)
  have hL : explicitGrowth n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 83 * (W * n)) :=
    raise_exponent (pow_le_two_pow hQ _) ((Nat.mul_le_mul_left _ (growthExponent_le_linear hn)).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W hn
  exact raise_exponent (pow_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) hMulBound7) (succ_le_two_pow (mul_le_two_pow (succ_le_two_pow hL) hR))) 2)
    (by omega)

theorem explicit_coefficient_bound : explicitTowerComparison := by
  intro d t
  obtain ⟨P, hParam3⟩ : ∃ P, P = 2 ^ d * (t + 2) := ⟨_, rfl⟩
  have el : HeightElimination.lambdaNNReal 4 d t = 800 * P := by rw [HeightElimination.lambdaNNReal, hParam3]; ring
  have invLogPow : HeightElimination.exponentR d t = 88 * P := by rw [HeightElimination.exponentR, hParam3]; ring
  have hd : 2 * (d + 1) ≤ P := hParam3 ▸ (mul_comm _ _).trans_le (Nat.mul_le_mul Nat.lt_two_pow_self (by omega))
  have hk := quadratic_base_le_power (d := d) (P := P) (by omega) (by omega)
  obtain ⟨-, hn⟩ := certificate_depth_bounds (show 16 ≤ 800 * P by omega)
  have ha : (17 + 3 * (88 * P) ^ 2) * d ≤ 2 ^ 15 * P ^ 3 := by
    have : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact (Nat.mul_le_mul (show _ ≤ 2 ^ 15 * P ^ 2 by rw [mul_pow]; omega) (show d ≤ P by omega)).trans_eq (by ring)
  have hB := enlarged_growth_le_two_pow (s := d + 1) (n := certificateDepth (800 * P) + 1) (by omega) (by omega) ha (Nat.succ_pos _) hn hk
  simp only [heightConductorParameter, primeSelectionBudget, certificateCodeSize, degreeBudget2, encodedLevelBound, HeightElimination.heightThreshold2, ArithBounds.NumberFieldReduction2.heightThreshold3, ArithBounds.NumberFieldReduction2.bezoutConstant, el, invLogPow]
  rw [mul_assoc 2500, ← hParam3]
  generalize enlargeGrowth explicitGrowth _ _ _ _ = B at hB ⊢
  generalize ArithBounds.IntegralCoordinateTransfer.transferBound _ = k at hk ⊢
  have n0 : 0 < certificateDepth (800 * P) + 1 := Nat.succ_pos _
  generalize certificateDepth (800 * P) + 1 = n at *
  have u : P ≤ P * n := Nat.le_mul_of_pos_right P n0
  have w : P * n ≤ P ^ 7 * n ^ 2 * n :=
    Nat.mul_le_mul_right n ((Nat.le_self_pow (by norm_num) P).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have coordGrading : n ≤ 2 ^ (800 * P) := by omega
  have top : 2 ^ 86 * (P ^ 7 * n ^ 2 * n) ≤ 2 ^ (2500 * P) :=
    raise_exponent (mul_le_two_pow (le_refl (2 ^ 86)) (mul_le_two_pow (mul_le_two_pow (pow_le_two_pow (le_two_pow_self P) 7) (pow_le_two_pow coordGrading 2)) coordGrading)) (by omega)
  generalize P ^ 7 * n ^ 2 * n = V at *
  have c : 100 ≤ 2 ^ 7 := by norm_num
  have hC := mul_le_two_pow (le_two_pow_self (88 * P)) (mul_le_two_pow c ((add_comm _ _).trans_le (add_le_two_pow
    (mul_le_two_pow (le_two_pow_self (d + 1)) (pow_le_two_pow (le_two_pow_self (88 * P)) 4)) (mul_le_two_pow c (pow_le_two_pow (le_two_pow_self (d + 1)) 3)) (by omega))))
  have h₁ := (add_comm _ _).trans_le (add_le_two_pow hB hC (by omega))
  have h₂ := (add_comm _ _).trans_le (add_le_two_pow (mul_le_two_pow (succ_le_two_pow hB) hk) h₁ (by omega))
  exact raise_exponent (succ_le_two_pow h₂) (le_trans (by omega) top)

end ArithmeticCore.PrimeBounds
