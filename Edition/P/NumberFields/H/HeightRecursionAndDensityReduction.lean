/- Reading edition
Combines properties of the height allowance with auxiliary estimates and a density
hypothesis to derive a bound with a transformed parameter.
-/

import P.NumberFields.C.CurveHeightAndGoodReductionStatements

namespace ArithmeticCore.NumberFields
open NumberField Polynomial AuxiliaryTheory ArithmeticCore.D HeightElimination

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ StatementData.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem bound_of_height_recursion_and_density : planePointHeightReduction := by
  intro B hT hD hDensity δ K _ _ i G H hdeg hHigh hH P hP j
  obtain ⟨h0, hmono, hControl4, habs, hmul⟩ := hT K
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (δ + 2) ^ 216 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (δ + 2) ^ 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = q * (S + 1) := ⟨_, rfl⟩
  have hSizeBound29 : planeHeightParameter B δ = 4 * C := by
    simp only [planeHeightParameter]
    rw [← hS, ← hq, hC, mul_assoc]
  have hpq : p ≤ q := by rw [hp, hq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hqLower : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (by omega)
  have hOneLe2 : 1 ≤ C := by rw [hC]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpS : p * S ≤ C := by rw [hC]; exact Nat.mul_le_mul hpq (Nat.le_succ S)
  have hx : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have k1_2 : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have k2 : ((δ : ℝ) + 2) ^ 210 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have hLower8 : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 6 := one_le_pow₀ hx
  have hFirstTerm : ((δ : ℝ) + 2) ^ 6 * ((δ : ℝ) + 2) ^ 210 = ((δ : ℝ) + 2) ^ 216 := by rw [← pow_add]
  have hMulLe18 : (q : ℝ) = ((δ : ℝ) + 2) ^ 216 := by rw [hq, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have hLeMulL : (p : ℝ) = ((δ : ℝ) + 2) ^ 6 := by rw [hp, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨N, hN, G', α, β, lam, hData4, hDerivAux, hPeriod⟩ := hD δ K i G H hdeg hHigh hH
  have hPoint4 := hPeriod P hP j
  rw [hSizeBound29]
  generalize ((δ : ℝ) + 2) ^ 6 = a at *
  generalize ((δ : ℝ) + 2) ^ 210 = c at *
  generalize ((δ : ℝ) + 2) ^ 216 = e at *
  clear hp hq
  have hHNonneg : 0 ≤ H := (ht_nonneg _).trans (hH 0)
  have hL : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_natCast_nonneg _
  have hE : 0 ≤ fieldConstant2 K := add_nonneg (by linarith) (by linarith)
  have hCE : (C : ℝ) * fieldConstant2 K ≤ parameterBound4 C K := by simpa [fieldConstant2] using habs C 1 hOneLe2
  have hkSqMul : (C : ℝ) ≤ parameterBound4 C K := hControl4 C
  have h4 : (4 : ℝ) * parameterBound4 C K ≤ parameterBound4 (4 * C) K := by exact_mod_cast hmul C 4
  have hFourMul2 : ((4 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  rw [hFourMul2]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hEval6 : (C : ℝ) = e * (S + 1) := by rw [hC, ← hMulLe18]; push_cast; ring
  have he1 : (1 : ℝ) ≤ e := by rw [← hMulLe18]; exact_mod_cast hqLower
  have heC : e ≤ C := by rw [hEval6]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hCAux4 : (C : ℝ) * H ≤ 4 * C * H := by
    have : 0 ≤ (C : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) hHNonneg
    linarith
  rcases hPoint4 with hUpper | ⟨s, t, hst, hPAux⟩
  · have a1 : c * H ≤ C * H := mul_le_mul_of_nonneg_right (k2.trans heC) hHNonneg
    have a2 : c * fieldConstant2 K ≤ C * fieldConstant2 K := mul_le_mul_of_nonneg_right (k2.trans heC) hE
    have a3 : c * (H + fieldConstant2 K) = c * H + c * fieldConstant2 K := by ring
    linarith
  have hTMul := hDensity (28 * δ ^ 9) N K G' α β lam hData4 s t hst
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B (28 * δ ^ 9) N := ⟨_, rfl⟩
  rw [← hb] at hTMul
  have hUniform : b ≤ S := by
    rw [hb, hS]
    exact Finset.single_le_sum (f := fun N => B (28 * δ ^ 9) N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hBLeS : (b : ℝ) ≤ S := by exact_mod_cast hUniform
  have hNonneg6 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have he0 : (0 : ℝ) ≤ e := by linarith
  have hHLe : (b : ℝ) * inputHeight G' α β lam ≤ b * (c * (H + fieldConstant2 K)) := mul_le_mul_of_nonneg_left hDerivAux hNonneg6
  have hP1 : a * (H + 1 + StatementData.ht t) ≤ a * (H + 1 + (b * (c * (H + fieldConstant2 K)) + parameterBound4 b K)) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have hExp : a * (H + 1 + (b * (c * (H + fieldConstant2 K)) + parameterBound4 b K)) =
      (a + e * b) * H + a + e * b * fieldConstant2 K + a * parameterBound4 b K := by rw [← hFirstTerm]; ring
  have heAux2 : e * b ≤ e * S := mul_le_mul_of_nonneg_left hBLeS he0
  have hEraseSumLe : e * S + e ≤ C := by rw [hEval6]; linarith
  have hTendstoH : (a + e * b) * H ≤ C * H := mul_le_mul_of_nonneg_right (by linarith) hHNonneg
  have t1 : a ≤ parameterBound4 C K := by linarith
  have hEstimate13 : e * b * fieldConstant2 K ≤ parameterBound4 C K :=
    (mul_le_mul_of_nonneg_right (by linarith : e * b ≤ C) hE).trans hCE
  have t2 : a * parameterBound4 b K ≤ parameterBound4 C K := by
    have e1 : a * parameterBound4 b K ≤ a * parameterBound4 S K := mul_le_mul_of_nonneg_left (hmono b S hUniform) ha0
    have e2 : (p : ℝ) * parameterBound4 S K ≤ parameterBound4 (p * S) K := hmul S p
    have e3 := hmono _ _ hpS
    rw [hLeMulL] at e2
    linarith
  linarith

end ArithmeticCore.NumberFields
