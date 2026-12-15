/- Reading edition
Combines bounds on the depth exponent, an auxiliary size parameter and the polynomial
elimination certificate degree to establish the required size estimate.
-/

import P.Abc.P.ParameterChoiceExports

namespace ArithBounds.Abc.TwoStageMethod
open ArithmeticCore

private lemma depthExponent_bounds {j : ℕ} (hj : 2 ≤ j) :
    6 ≤ depthExponent j ∧ depthExponent j + 2 ≤ 4 * j ∧ j ≤ depthExponent j := by
  unfold depthExponent; omega

private lemma linear_le_two_pow (L : ℕ) : 2 * L + 5 ≤ 2 ^ (L + 3) := by
  have h := Nat.lt_two_pow_self (n := L)
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; omega

private lemma ambientDegree_le_two_pow (L : ℕ) :
    2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2) ≤ 2 ^
        (3 * L + 16) := by
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hU : 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ (2 * L + 8) := by
    have : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by rw [pow_succ]; omega
    calc 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ 6 * (2 ^ (L + 1)) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (2 * L + 8) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hA : 20 * (2 * L + 5) + 77 ≤ 2 ^ (L + 8) := by
    have := linear_le_two_pow L
    rw [pow_add] at this ⊢; omega
  calc 2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2)
      = 40 * (2 ^ L + 1) ^ 2 * (20 * (2 * L + 5) + 77) := by ring
    _ ≤ 2 ^ (2 * L + 8) * 2 ^ (L + 8) := Nat.mul_le_mul hU hA
    _ = 2 ^ (3 * L + 16) := by rw [← pow_add]; ring_nf

private lemma certificateDegree_le_two_pow (L N : ℕ) (hN : N ≤ 2 ^ (3 * L + 16)) :
    PolynomialElimination.certificateDegreeBound 2 (2 ^ L) N ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := by
  unfold PolynomialElimination.certificateDegreeBound
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 3) = 8 * 2 ^ L := by ring
  have hShiftPowerOfTwo : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have ha : 2 * (2 ^ L + 1) + 2 ≤ 2 ^ (L + 3) := by omega
  have hf : (2 * 2 ^ L).factorial ≤ 2 ^ ((L + 1) * (2 * 2 ^ L)) := by
    calc (2 * 2 ^ L).factorial ≤ (2 * 2 ^ L) ^ (2 * 2 ^ L) := Nat.factorial_le_pow _
      _ = 2 ^ ((L + 1) * (2 * 2 ^ L)) := by rw [pow_mul 2 (L + 1), ← hShiftPowerOfTwo]
  have hp : (N + 1) ^ (2 * 2 ^ L) ≤ (2 ^ (3 * L + 17)) ^ (2 * 2 ^ L) := Nat.pow_le_pow_left hN1 _
  calc (2 * (2 ^ L + 1) + 2) * N * (2 * 2 ^ L).factorial * (N + 1) ^ (2 * 2 ^ L)
      ≤ 2 ^ (L + 3) * 2 ^ (3 * L + 16) * 2 ^ ((L + 1) * (2 * 2 ^ L)) * (2 ^ (3 * L + 17)) ^
          (2 * 2 ^ L) := by
        gcongr
    _ = 2 ^ (L + 3 + (3 * L + 16) + (L + 1) * (2 * 2 ^ L) + (3 * L + 17) * (2 * 2 ^ L)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.pow_le_pow_right
        (by norm_num) (by ring_nf; omega)

theorem instanceSize_bound : SizeBound := by
  intro j hj
  obtain ⟨hDepthExpLower, h4, hIndexLeDepthExponent⟩ := depthExponent_bounds hj
  have hN := ambientDegree_le_two_pow (depthExponent j)
  have hs : size j = (600 * j + 2) ^ 3 * (2 * (10 * (40 * (2 ^ depthExponent j + 1) ^ 2) *
      (2 * depthExponent j + 5)) +
      77 * (40 * (2 ^ depthExponent j + 1) ^ 2) + 1) + 4 * PolynomialElimination.certificateDegreeBound 2 (2 ^ depthExponent j)
      (2 * (10 * (40 * (2 ^ depthExponent j + 1) ^ 2) * (2 * depthExponent j + 5)) + 77 *
          (40 * (2 ^ depthExponent j + 1) ^ 2)) + 2 :=
    rfl
  rw [hs, show depth j = 2 ^ depthExponent j from rfl]
  generalize 2 * (10 * (40 * (2 ^ depthExponent j + 1) ^ 2) * (2 * depthExponent j + 5)) +
    77 * (40 * (2 ^ depthExponent j + 1) ^ 2) = N at hN ⊢
  generalize depthExponent j = L at *
  have hκ := certificateDegree_le_two_pow L N hN
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hLLtTwoPow : L < 2 ^ L := Nat.lt_two_pow_self
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 10) = 1024 * 2 ^ L := by ring
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have hr : 600 * j + 2 ≤ 2 ^ (L + 10) := by omega
  have hE : 6 * L + 47 ≤ (4 * L + 19) * (2 * 2 ^ L + 1) := by nlinarith
  have hF : (4 * L + 19) * (2 * 2 ^ L + 1) + 3 ≤ 48 * j * (2 ^ L + 1) := by
    generalize 2 ^ L = d at *
    have hSixMulDLe : 6 * d ≤ L * d := Nat.mul_le_mul_right d hDepthExpLower
    have hMulSuccDLe : (L + 2) * (d + 1) ≤ 4 * j * (d + 1) := Nat.mul_le_mul_right (d + 1) h4
    nlinarith
  have hPolynomialPartLePow : (600 * j + 2) ^ 3 * (N + 1) ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) :=
    calc (600 * j + 2) ^ 3 * (N + 1) ≤ (2 ^ (L + 10)) ^ 3 * 2 ^ (3 * L + 17) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hN1
      _ = 2 ^ (6 * L + 47) := by
        have h : (L + 10) * 3 + (3 * L + 17) = 6 * L + 47 := by ring
        rw [← pow_mul, ← pow_add, h]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hE
  have hOneLePow : 1 ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.one_le_two_pow
  have hShiftPowerOfTwo : 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) = 8 * 2 ^
      ((4 * L + 19) * (2 * 2 ^ L + 1)) := by ring
  calc _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hF

end ArithBounds.Abc.TwoStageMethod
