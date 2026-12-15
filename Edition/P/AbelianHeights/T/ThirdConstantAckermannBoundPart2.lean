/- Reading edition
Bounds an auxiliary expression with Gaussian lattice sums by B^(5g+26), compares
polynomial growth with a double exponential, and concludes the third constant is below an
Ackermann function value.
-/

import P.AbelianHeights.A.AckermannBoundStatementsPart2

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

private lemma card_option_symmetricIndex_le (g : ℕ) :
    Fintype.card (Option (SymmetricIndex g)) ≤ g * g + 1 := by
  rw [Fintype.card_option]
  have h : Fintype.card (SymmetricIndex g) ≤ Fintype.card (Fin g × Fin g) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  have h2 : Fintype.card (Fin g × Fin g) = g * g := by simp
  omega

private lemma aux_expression_le_succ (g : ℕ) (c : ℝ) (X : ℕ)
    (h : 4 * g / c ^ 2 + 4 * (Fintype.card (Option (SymmetricIndex g)) + 1) *
      ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
        secondMomentLatticeSum g c) + 1 ≤ X) :
    frameThreshold g c ≤ X + 1 := by
  unfold frameThreshold
  have := Nat.floor_le_of_le h
  omega

private lemma exp_div_sq_le_pow (a B : ℝ) (ha : 0 < a) (hALeHalf : a ≤ 1 / 2) (hOneLeBSqA : 1 ≤ B ^ 2 * a) :
    2 * Real.exp a / a ^ 2 ≤ 6 * B ^ 4 := by
  have hE : Real.exp a ≤ 3 := by
    have h1 : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_one_lt_d9
    linarith
  have hsq : 1 ≤ (B ^ 2 * a) ^ 2 := one_le_pow₀ hOneLeBSqA
  rw [div_le_iff₀ (by positivity)]
  have : 6 * B ^ 4 * a ^ 2 = 6 * (B ^ 2 * a) ^ 2 := by ring
  rw [this]
  linarith

private lemma lattice_sum_le_pow (hS : PolyCountBound) (g : ℕ) (c B : ℝ)
    (hc : 0 < c) (hCLeHalf : c ≤ 1 / 2) (hTwoLeB2 : 2 ≤ B) (hinv : 1 / c ≤ B) (hgB : (g : ℝ) ≤ B) :
    secondMomentLatticeSum g c ≤ 16 * B ^ (5 * g + 7) := by
  have hB0 : 0 ≤ B := by linarith
  have hp : ∀ k : ℕ, 1 / c ^ k ≤ B ^ k := fun k => by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv k
  have hSixteenBound2 : 16 / c ^ 6 ≤ 16 * B ^ 6 := by
    have := hp 6
    calc 16 / c ^ 6 = 16 * (1 / c ^ 6) := by ring
      _ ≤ 16 * B ^ 6 := by linarith
  have hCubeLe : (2 : ℝ) ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by norm_num) hTwoLeB2 3
  have hbase : 1 + 4 / c ^ 2 ≤ B ^ 5 := by
    have h2 := hp 2
    have hOneLeBSq : 1 ≤ B ^ 2 := by nlinarith
    have h5 : B ^ 5 = B ^ 2 * B ^ 3 := by ring
    have : 5 * B ^ 2 ≤ B ^ 2 * B ^ 3 := by nlinarith
    calc 1 + 4 / c ^ 2 = 1 + 4 * (1 / c ^ 2) := by ring
      _ ≤ 5 * B ^ 2 := by linarith
      _ ≤ B ^ 5 := by rw [h5]; exact this
  have hPowLe : (1 + 4 / c ^ 2) ^ g ≤ (B ^ 5) ^ g := pow_le_pow_left₀ (by positivity) hbase g
  calc secondMomentLatticeSum g c ≤ g * (16 / c ^ 6) * (1 + 4 / c ^ 2) ^ g := hS g c hc hCLeHalf
    _ ≤ B * (16 * B ^ 6) * (B ^ 5) ^ g :=
        mul_le_mul (mul_le_mul hgB hSixteenBound2 (by positivity) hB0) hPowLe (by positivity) (by positivity)
    _ = 16 * B ^ (5 * g + 7) := by rw [pow_add, pow_mul]; ring

private lemma aux_expression_le_pow (hS : PolyCountBound) (g : ℕ) (c B : ℝ)
    (hc : 0 < c) (hCLeHalf : c ≤ 1 / 2) (hTwoLeB2 : 2 ≤ B) (hBc : 1 ≤ B * c) (hgB : (g : ℝ) ≤ B) :
    4 * g / c ^ 2 + 4 * (Fintype.card (Option (SymmetricIndex g)) + 1) *
      ((2 * g + 3) * (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
        secondMomentLatticeSum g c) + 1 ≤ B ^ (5 * g + 26) := by
  have hB0 : 0 < B := by linarith
  have hinv : 1 / c ≤ B := by
    rw [div_le_iff₀ hc]
    linarith
  have hInvSqLe : 1 / c ^ 2 ≤ B ^ 2 := by
    rw [← one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have t1 : 4 * (g : ℝ) / c ^ 2 ≤ 4 * B ^ 3 := by
    have h := mul_le_mul hgB hInvSqLe (by positivity) hB0.le
    calc 4 * (g : ℝ) / c ^ 2 = 4 * (g * (1 / c ^ 2)) := by ring
      _ ≤ 4 * (B * B ^ 2) := by linarith
      _ = 4 * B ^ 3 := by ring
  have hN : ((Fintype.card (Option (SymmetricIndex g)) : ℕ) : ℝ) + 1 ≤ 2 * B ^ 2 := by
    have h := card_option_symmetricIndex_le g
    have h' : ((Fintype.card (Option (SymmetricIndex g)) : ℕ) : ℝ) ≤ (g : ℝ) * g + 1 := by
      exact_mod_cast h
    have hgg : (g : ℝ) * g ≤ B * B := mul_le_mul hgB hgB hg0 hB0.le
    nlinarith
  have hg3 : 2 * (g : ℝ) + 3 ≤ 4 * B := by linarith
  have hPiGtThree := Real.pi_gt_three
  have hPiLeFour := Real.pi_le_four
  have hCSqLe : c ^ 2 ≤ 1 / 4 := by nlinarith
  have ha0 : 0 < Real.pi * c ^ 2 / 2 := by positivity
  have hALeHalf : Real.pi * c ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have hac : c ^ 2 ≤ Real.pi * c ^ 2 / 2 := by nlinarith [sq_nonneg c]
  have hOneLeBSqA : 1 ≤ B ^ 2 * (Real.pi * c ^ 2 / 2) := by
    have h1 : 1 ≤ (B * c) ^ 2 := one_le_pow₀ hBc
    have h2 : (B * c) ^ 2 = B ^ 2 * c ^ 2 := by ring
    have h3 : B ^ 2 * c ^ 2 ≤ B ^ 2 * (Real.pi * c ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hac (by positivity)
    linarith
  have hD := exp_div_sq_le_pow _ B ha0 hALeHalf hOneLeBSqA
  have hK := lattice_sum_le_pow hS g c B hc hCLeHalf hTwoLeB2 hinv hgB
  have hFactorNonneg : 0 ≤ (2 * (g : ℝ) + 3) *
      (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) := by positivity
  have hX : (2 * (g : ℝ) + 3) *
      (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) ≤ 4 * B * (6 * B ^ 4) :=
    mul_le_mul hg3 hD (by positivity) (by positivity)
  have hFactorLe : (2 * (g : ℝ) + 3) *
      (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
        secondMomentLatticeSum g c ≤ 4 * B * (6 * B ^ 4) * (16 * B ^ (5 * g + 7)) :=
    (mul_le_mul_of_nonneg_left hK hFactorNonneg).trans
      (mul_le_mul_of_nonneg_right hX (by positivity))
  have hCardNonneg : 0 ≤ 4 * (((Fintype.card (Option (SymmetricIndex g)) : ℕ) : ℝ) + 1) := by positivity
  have hCardLe : 4 * (((Fintype.card (Option (SymmetricIndex g)) : ℕ) : ℝ) + 1) ≤ 4 * (2 * B ^ 2) := by
    linarith
  have t2 : 4 * (((Fintype.card (Option (SymmetricIndex g)) : ℕ) : ℝ) + 1) *
      ((2 * (g : ℝ) + 3) *
        (2 * Real.exp (Real.pi * c ^ 2 / 2) / (Real.pi * c ^ 2 / 2) ^ 2) *
          secondMomentLatticeSum g c) ≤ 3072 * B ^ (5 * g + 14) := by
    have h := (mul_le_mul_of_nonneg_left hFactorLe hCardNonneg).trans
      (mul_le_mul_of_nonneg_right hCardLe (by positivity))
    have he : 4 * (2 * B ^ 2) * (4 * B * (6 * B ^ 4) * (16 * B ^ (5 * g + 7))) =
        3072 * B ^ (5 * g + 14) := by
      rw [show 5 * g + 14 = (5 * g + 7) + 7 by ring, pow_add]
      ring
    linarith
  have hP : B ^ 3 ≤ B ^ (5 * g + 14) := pow_le_pow_right₀ (by linarith) (by omega)
  have hP0 : (1 : ℝ) ≤ B ^ (5 * g + 14) := one_le_pow₀ (by linarith)
  have h12 : (4096 : ℝ) ≤ B ^ 12 := by
    have := pow_le_pow_left₀ (by norm_num) hTwoLeB2 12
    norm_num at this
    linarith
  have hsplit : B ^ (5 * g + 26) = B ^ 12 * B ^ (5 * g + 14) := by
    rw [← pow_add]
    ring_nf
  have hm : 4096 * B ^ (5 * g + 14) ≤ B ^ 12 * B ^ (5 * g + 14) :=
    mul_le_mul_of_nonneg_right h12 (by positivity)
  rw [hsplit]
  linarith

private lemma poly_le_double_exp (g : ℕ) (hg : 1 ≤ g) :
    (2 * g * g + g + 1) * (5 * g + 26) + 2 ≤ 2 ^ 2 ^ (g + 2) := by
  rcases Nat.eq_or_lt_of_le hg with rfl | hg2
  · norm_num
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  have hk := Nat.lt_two_pow_self (n := k)
  have h1 : (2 * (k + 2) * (k + 2) + (k + 2) + 1) * (5 * (k + 2) + 26) + 2 ≤ (k + 6) ^ 4 := by
    ring_nf
    nlinarith [Nat.zero_le (k ^ 4), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2)]
  have hSixteenBound2 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have h2 : k + 6 ≤ 2 ^ (k + 4) := by omega
  have h3 : (k + 6) ^ 4 ≤ 2 ^ (4 * (k + 4)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left h2 4
  have h4 : 4 * (k + 4) ≤ 2 ^ (k + 2 + 2) := by
    rw [show k + 2 + 2 = k + 4 by omega]
    omega
  have h5 : 2 ^ (4 * (k + 4)) ≤ 2 ^ 2 ^ (k + 2 + 2) := Nat.pow_le_pow_right (by norm_num) h4
  omega

theorem third_constant_ack_bound : ThirdConstantAckBound := by
  intro hCInput hCLower hS g
  have hc : 0 < siegelDomainConstant g := lt_of_lt_of_le (by positivity) (hCLower g)
  have hCLeHalf : siegelDomainConstant g ≤ 1 / 2 := min_le_right _ _
  have hA := hCInput g
  unfold frameLevel shiftedAck
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have hK : secondMomentLatticeSum 0 (siegelDomainConstant 0) ≤ 0 := by
      simpa using hS 0 _ hc hCLeHalf
    have hL : frameThreshold 0 (siegelDomainConstant 0) ≤ 1 + 1 := by
      apply aux_expression_le_succ
      have hX : 0 ≤ (2 * ((0 : ℕ) : ℝ) + 3) *
          (2 * Real.exp (Real.pi * siegelDomainConstant 0 ^ 2 / 2) /
            (Real.pi * siegelDomainConstant 0 ^ 2 / 2) ^ 2) := by positivity
      have hN : 0 ≤ 4 * (((Fintype.card (Option (SymmetricIndex 0)) : ℕ) : ℝ) + 1) := by
        positivity
      have hm := mul_nonpos_of_nonneg_of_nonpos hN (mul_nonpos_of_nonneg_of_nonpos hX hK)
      have h0 : 4 * ((0 : ℕ) : ℝ) / siegelDomainConstant 0 ^ 2 = 0 := by simp
      rw [h0]
      push_cast
      linarith
    calc 2 * max (frameThreshold 0 (siegelDomainConstant 0)) 1 ≤ 2 * 2 :=
          Nat.mul_le_mul_left 2 (max_le hL (by norm_num))
      _ ≤ 2 ^ 2 ^ 2 ^ (0 + 2) := by norm_num
      _ ≤ ack 4 (0 + 5) := hA
  · have hTwoLeB2 : (2 : ℝ) ≤ 2 ^ (2 * g * g + g + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * g * g + g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hBc : 1 ≤ (2 : ℝ) ^ (2 * g * g + g + 1) * siegelDomainConstant g := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (2 * g * g + g + 1))).mp (hCLower g)
      linarith
    have hgB : (g : ℝ) ≤ 2 ^ (2 * g * g + g + 1) := by
      have h : g ≤ 2 ^ (2 * g * g + g + 1) :=
        (Nat.lt_two_pow_self (n := g)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast h
    have hR := aux_expression_le_pow hS g _ _ hc hCLeHalf hTwoLeB2 hBc hgB
    have hL : frameThreshold g (siegelDomainConstant g) ≤
        2 ^ ((2 * g * g + g + 1) * (5 * g + 26)) + 1 := by
      apply aux_expression_le_succ
      push_cast
      rw [pow_mul]
      exact hR
    have hQ := poly_le_double_exp g hg
    have h1 : 1 ≤ 2 ^ ((2 * g * g + g + 1) * (5 * g + 26)) := Nat.one_le_two_pow
    have hmax : 2 * max (frameThreshold g (siegelDomainConstant g)) 1 ≤
        2 ^ ((2 * g * g + g + 1) * (5 * g + 26) + 2) := by
      have : max (frameThreshold g (siegelDomainConstant g)) 1 ≤
          2 ^ ((2 * g * g + g + 1) * (5 * g + 26)) + 1 := max_le hL (by omega)
      rw [pow_add]
      omega
    calc 2 * max (frameThreshold g (siegelDomainConstant g)) 1 ≤
          2 ^ ((2 * g * g + g + 1) * (5 * g + 26) + 2) := hmax
      _ ≤ 2 ^ 2 ^ 2 ^ (g + 2) := Nat.pow_le_pow_right (by norm_num) hQ
      _ ≤ ack 4 (g + 5) := hA

end ArithmeticCore.AbelianHeights2
