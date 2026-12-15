/- Reading edition
Bounds sums, products and powers by successive iterates of an admissible growth function
to establish the degree one forward growth estimate.
-/

import P.Arithmetic.D.DegreeOneHeightReductionComponents

namespace ArithmeticCore.UniformExplicitBoundsForm
open ArithmeticCore.V.FourPointHypotheses

section BasicProperties
variable {M x y i j : ℕ}

private theorem add_le_pow_max_succ3 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem mul_le_pow_add_of_le_pow3 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem pow_le_pow_mul_of_le (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end BasicProperties

section OrderedLevels
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem le_growth_of_le_pow2 (hG : IsGrowthFunction a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hHundredLeSq : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hHundredLeSq)
    _ ≤ G b := hG.2 b

private theorem le_iterate_succ_of_le_pow (hG : IsGrowthFunction a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact le_growth_of_le_pow2 hG hE hx

private theorem monotone_growth_iterate (hG : IsGrowthFunction a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => le_iterate_succ_of_le_pow hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem growth_le_iterate_succ_of_le_iterate2 (hG : IsGrowthFunction a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem le_shifted_iterate_pow_one_of_le_iterate2 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem succ_le_shifted_iterate {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem le_shifted_iterate_pow_one_of_le_param2 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem four_le_shifted_iterate_sq {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem eight_le_shifted_iterate_cube {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end OrderedLevels

theorem forward_step_growth_bound : degreeOneForwardGrowthBound := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : IsGrowthFunction a G := hS.1
  have mono := monotone_growth_iterate (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hkReal : k ≤ G^[0] s := hk
  have hsBound2 : s + a ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hs0) (le_shifted_iterate_pow_one_of_le_param2 le_rfl))
  have hEnlargedLeG : s + n * k ≤ G^[1] s :=
    le_iterate_succ_of_le_pow hG 0 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hs0)
      (mul_le_pow_add_of_le_pow3 (le_shifted_iterate_pow_one_of_le_param2 hn) (le_shifted_iterate_pow_one_of_le_iterate2 hkReal)))
  have hGAddLeIterTwo : G (s + a) ≤ G^[2] s := growth_le_iterate_succ_of_le_iterate2 hG hsBound2
  have hGEnlargedLeIterTwo : G (s + n * k) ≤ G^[2] s := growth_le_iterate_succ_of_le_iterate2 hG hEnlargedLeG
  have hAddLeIterTwo : s + a ≤ G^[2] s := hsBound2.trans (mono (by norm_num))
  have hkLeIterTwo : k ≤ G^[2] s := hkReal.trans (mono (by norm_num))
  have hTwoLeBaseTwo : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hAddLeIterTwo
  have smallPrimeSum := succ_le_shifted_iterate (a := a) hAddLeIterTwo
  have hPointwise6 := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hGAddLeIterTwo
  have ta := mul_le_pow_add_of_le_pow3 hPointwise6 (pow_le_pow_mul_of_le smallPrimeSum 2)
  have hScaledBound := add_le_pow_max_succ3 hTwoLeBaseTwo (add_le_pow_max_succ3 hTwoLeBaseTwo p1 ta) (mul_le_pow_add_of_le_pow3 pS smallPrimeSum)
  have tensor_map_ringHom := add_le_pow_max_succ3 hTwoLeBaseTwo (mul_le_pow_add_of_le_pow3 smallPrimeSum hScaledBound) ta
  have hq3 : V.Vojta.TransferCertificate.DegreeOneTransferOfAuxiliaryBounds.univariateHeightBound G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseTwo (add_le_pow_max_succ3 hTwoLeBaseTwo tensor_map_ringHom pS)
      (mul_le_pow_add_of_le_pow3 (le_shifted_iterate_pow_one_of_le_param2 hn) (le_shifted_iterate_pow_one_of_le_iterate2 hkLeIterTwo)))
  have hSumLeIterThree : G (s + n * k) + (s + a) ≤ G^[3] s :=
    le_iterate_succ_of_le_pow hG 2 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseTwo (le_shifted_iterate_pow_one_of_le_iterate2 hGEnlargedLeIterTwo) pS)
  have hNFourth : N ≤ G^[4] s := hN.trans (growth_le_iterate_succ_of_le_iterate2 hG hq3)
  have hGSumLeIterFour : G (G (s + n * k) + (s + a)) ≤ G^[4] s := growth_le_iterate_succ_of_le_iterate2 hG hSumLeIterThree
  have hAddLeIterFour : s + a ≤ G^[4] s := hsBound2.trans (mono (by norm_num))
  have hGAddLeIterFour : G (s + n * k) ≤ G^[4] s := hGEnlargedLeIterTwo.trans (mono (by norm_num))
  have hsLeIterFour : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hcFour : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have hTwoLeBaseFour : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have hIterBound4 := succ_le_shifted_iterate (a := a) hAddLeIterFour
  have exponentR := le_shifted_iterate_pow_one_of_le_iterate2 (a := a) hNFourth
  have hTLower2 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour
      (add_le_pow_max_succ3 hTwoLeBaseFour (le_shifted_iterate_pow_one_of_le_iterate2 hGSumLeIterFour) exponentR) (pow_le_pow_mul_of_le hIterBound4 4)) (le_shifted_iterate_pow_one_of_le_iterate2 hGAddLeIterFour))
      (mul_le_pow_add_of_le_pow3 eight_le_shifted_iterate_cube (pow_le_pow_mul_of_le hIterBound4 2)))
  have hSizeLeIterFive : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    le_iterate_succ_of_le_pow hG 4 (by norm_num) (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (add_le_pow_max_succ3 hTwoLeBaseFour (le_shifted_iterate_pow_one_of_le_iterate2 hcFour)
      (four_le_shifted_iterate_sq (by norm_num))) (mul_le_pow_add_of_le_pow3 (add_le_pow_max_succ3 hTwoLeBaseFour
        (mul_le_pow_add_of_le_pow3 (four_le_shifted_iterate_sq (by norm_num)) exponentR) r1) (le_shifted_iterate_pow_one_of_le_iterate2 hsLeIterFour))) r1)
  have hGrowthAux8 := growth_le_iterate_succ_of_le_iterate2 hG hTLower2
  have hSizeLeIterSix : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := hSizeLeIterFive.trans (mono (by norm_num))
  have h7 := le_iterate_succ_of_le_pow hG 6 (by norm_num) (add_le_pow_max_succ3 (by omega) (le_shifted_iterate_pow_one_of_le_iterate2 hGrowthAux8) (le_shifted_iterate_pow_one_of_le_iterate2 hSizeLeIterSix))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end ArithmeticCore.UniformExplicitBoundsForm
