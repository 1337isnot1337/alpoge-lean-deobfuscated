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
  intro B hT hD hB δ K _ _ i G H hGSpec hHSpec hH P hP j
  obtain ⟨h0, hmono, hTriangle, habs, hmul⟩ := hT K
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (δ + 2) ^ 216 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (δ + 2) ^ 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = q * (S + 1) := ⟨_, rfl⟩
  have hHeightParamEq : planeHeightParameter B δ = 4 * C := by
    simp only [planeHeightParameter]
    rw [← hS, ← hq, hC, mul_assoc]
  have hpq : p ≤ q := by rw [hp, hq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hOneLeQ : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (by omega)
  have hOneLeC : 1 ≤ C := by rw [hC]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpS : p * S ≤ C := by rw [hC]; exact Nat.mul_le_mul hpq (Nat.le_succ S)
  have hx : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have hPow6LePow216 : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have hPow210LePow216 : ((δ : ℝ) + 2) ^ 210 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have hOneLePow6 : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 6 := one_le_pow₀ hx
  have hPowMulEq : ((δ : ℝ) + 2) ^ 6 * ((δ : ℝ) + 2) ^ 210 = ((δ : ℝ) + 2) ^ 216 := by rw [← pow_add]
  have hQCast : (q : ℝ) = ((δ : ℝ) + 2) ^ 216 := by rw [hq, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have hPCast : (p : ℝ) = ((δ : ℝ) + 2) ^ 6 := by rw [hp, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨N, hN, G', α, β, lam, hData, hDerivBound, hPeriod⟩ := hD δ K i G H hGSpec hHSpec hH
  have hPeriodAt := hPeriod P hP j
  rw [hHeightParamEq]
  generalize ((δ : ℝ) + 2) ^ 6 = a at *
  generalize ((δ : ℝ) + 2) ^ 210 = c at *
  generalize ((δ : ℝ) + 2) ^ 216 = e at *
  clear hp hq
  have hHNonneg : 0 ≤ H := (ht_nonneg _).trans (hH 0)
  have hL : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_natCast_nonneg _
  have hE : 0 ≤ fieldConstant2 K := add_nonneg (by linarith) (by linarith)
  have hCE : (C : ℝ) * fieldConstant2 K ≤ parameterBound4 C K := by simpa [fieldConstant2] using habs C 1 hOneLeC
  have hCLeHeight : (C : ℝ) ≤ parameterBound4 C K := hTriangle C
  have h4 : (4 : ℝ) * parameterBound4 C K ≤ parameterBound4 (4 * C) K := by exact_mod_cast hmul C 4
  have hCastFourC : ((4 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  rw [hCastFourC]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hCEq : (C : ℝ) = e * (S + 1) := by rw [hC, ← hQCast]; push_cast; ring
  have he1 : (1 : ℝ) ≤ e := by rw [← hQCast]; exact_mod_cast hOneLeQ
  have heC : e ≤ C := by rw [hCEq]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hCHLeFourCH : (C : ℝ) * H ≤ 4 * C * H := by
    have : 0 ≤ (C : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) hHNonneg
    linarith
  rcases hPeriodAt with hFirstCase | ⟨s, t, hst, hRelation58⟩
  · have a1 : c * H ≤ C * H := mul_le_mul_of_nonneg_right (hPow210LePow216.trans heC) hHNonneg
    have a2 : c * fieldConstant2 K ≤ C * fieldConstant2 K := mul_le_mul_of_nonneg_right (hPow210LePow216.trans heC) hE
    have a3 : c * (H + fieldConstant2 K) = c * H + c * fieldConstant2 K := by ring
    linarith
  have hStepBound := hB (28 * δ ^ 9) N K G' α β lam hData s t hst
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B (28 * δ ^ 9) N := ⟨_, rfl⟩
  rw [← hb] at hStepBound
  have hBLeS2 : b ≤ S := by
    rw [hb, hS]
    exact Finset.single_le_sum (f := fun N => B (28 * δ ^ 9) N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hBLeS : (b : ℝ) ≤ S := by exact_mod_cast hBLeS2
  have hBNonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have he0 : (0 : ℝ) ≤ e := by linarith
  have hBMulLe : (b : ℝ) * inputHeight G' α β lam ≤ b * (c * (H + fieldConstant2 K)) := mul_le_mul_of_nonneg_left hDerivBound hBNonneg
  have hP1 : a * (H + 1 + StatementData.ht t) ≤ a * (H + 1 + (b * (c * (H + fieldConstant2 K)) + parameterBound4 b K)) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have hExpandEq : a * (H + 1 + (b * (c * (H + fieldConstant2 K)) + parameterBound4 b K)) =
      (a + e * b) * H + a + e * b * fieldConstant2 K + a * parameterBound4 b K := by rw [← hPowMulEq]; ring
  have hEBLeES : e * b ≤ e * S := mul_le_mul_of_nonneg_left hBLeS he0
  have hESLeC : e * S + e ≤ C := by rw [hCEq]; linarith
  have hSumHLeCH : (a + e * b) * H ≤ C * H := mul_le_mul_of_nonneg_right (by linarith) hHNonneg
  have t1 : a ≤ parameterBound4 C K := by linarith
  have hEBFieldLe : e * b * fieldConstant2 K ≤ parameterBound4 C K :=
    (mul_le_mul_of_nonneg_right (by linarith : e * b ≤ C) hE).trans hCE
  have t2 : a * parameterBound4 b K ≤ parameterBound4 C K := by
    have e1 : a * parameterBound4 b K ≤ a * parameterBound4 S K := mul_le_mul_of_nonneg_left (hmono b S hBLeS2) ha0
    have e2 : (p : ℝ) * parameterBound4 S K ≤ parameterBound4 (p * S) K := hmul S p
    have hMonoS := hmono _ _ hpS
    rw [hPCast] at e2
    linarith
  linarith

end ArithmeticCore.NumberFields
