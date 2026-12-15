/- Reading edition
Proves that Frobenius shares lie in the unit interval and establishes an asymptotic
threshold above which a combined square-root logarithmic and power error term is strictly
smaller than X / n.
-/

module

public import P.Zeta.I.IdentityFrobeniusShareDichotomy

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PrimeScaleAux

open ZeroEstimates ZeroEstimates.Field

section Bounds8

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem frobeniusShare_nonneg2 (c : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ frobeniusShare L c p := by
  unfold frobeniusShare
  split_ifs <;> positivity

omit [IsGalois ℚ L] in
theorem frobeniusShare_le_one2 (c : L ≃ₐ[ℚ] L) (p : ℕ) : frobeniusShare L c p ≤ 1 := by
  unfold frobeniusShare
  split_ifs
  · rcases finite_or_infinite
        {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)} with hf | hf
    · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun x : {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
            IsArithFrobAt ℤ c P} => (⟨x.1, x.2.1⟩ : {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)}))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
    · rw [Nat.card_eq_zero_of_infinite (α := {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)})]
      simp
  · norm_num

end Bounds8

theorem exists_sublinear_error_lt_div (n C : ℝ) (hn : 1 ≤ n) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 ≤ X ∧
    (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) +
      C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) < X / n := by
  set M := 400 * n + 2 * |C| with hM
  have hMNonneg : 0 ≤ M := by positivity
  refine ⟨max 1 ((2 * M * n + 1) ^ (10 : ℝ)), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXPos : 0 < X := by linarith
  refine ⟨hX1, ?_⟩
  have hy1 : 1 ≤ 2 * X := by linarith
  have hy0 : 0 < 2 * X := by linarith
  have ha0 : 0 ≤ (2 * X) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hy0.le _
  have hTwiceXHalfPowNonneg : 0 ≤ (2 * X) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have hLogTwiceXBound : Real.log (2 * X) ≤ 10 * (2 * X) ^ (1 / 10 : ℝ) := by
    have := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 10)
    have e : (2 * X) ^ (1 / 10 : ℝ) / (1 / 10) = 10 * (2 * X) ^ (1 / 10 : ℝ) := by ring
    linarith
  have hLogTwiceXNonneg : 0 ≤ Real.log (2 * X) := Real.log_nonneg hy1
  have hHalfLeLogTwo : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLogTwoPos : 0 < Real.log 2 := by linarith
  have hLogRatioBound : Real.log (2 * X) / Real.log 2 ≤ 20 * (2 * X) ^ (1 / 10 : ℝ) := by
    rw [div_le_iff₀ hLogTwoPos]
    nlinarith [mul_nonneg (sub_nonneg.2 hHalfLeLogTwo) ha0]
  have hsq : Real.sqrt (2 * X) + 1 ≤ 2 * (2 * X) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have := Real.one_le_rpow hy1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h1 : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) ≤
      (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) :=
    mul_le_mul hsq hLogRatioBound (div_nonneg hLogTwiceXNonneg hLogTwoPos.le) (by positivity)
  have h2 : Real.log (2 * X) * n ≤ 10 * (2 * X) ^ (1 / 10 : ℝ) * n :=
    mul_le_mul_of_nonneg_right hLogTwiceXBound (by linarith)
  have hR : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) ≤
      (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) *
        (10 * (2 * X) ^ (1 / 10 : ℝ) * n) :=
    mul_le_mul h1 h2 (mul_nonneg hLogTwiceXNonneg (by linarith)) (by positivity)
  have hba : (2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) =
      (2 * X) ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
    norm_num
  have hSevenTenthsLeNineTenths : (2 * X) ^ (7 / 10 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hR' : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) ≤
      400 * n * (2 * X) ^ (9 / 10 : ℝ) := by
    have e : (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) *
        (10 * (2 * X) ^ (1 / 10 : ℝ) * n) =
        400 * n * ((2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) * (2 * X) ^ (1 / 10 : ℝ)) := by ring
    rw [e, hba] at hR
    nlinarith
  have hNineTenthsMono : X ^ (9 / 10 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow hXPos.le (by linarith) (by norm_num)
  have hXNineTenthsPos : 0 < X ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hXPos _
  have hC : C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) ≤ 2 * |C| * (2 * X) ^ (9 / 10 : ℝ) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity : (0 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ))
    nlinarith [abs_nonneg C]
  have hTwiceXNineTenthsBound : (2 * X) ^ (9 / 10 : ℝ) ≤ 2 * X ^ (9 / 10 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hXPos.le]
    have : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (9 / 10 : ℝ) ≤ 1)
      simpa using this
    exact mul_le_mul_of_nonneg_right this hXNineTenthsPos.le
  have hSqrtLogSumBound : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) +
      C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) ≤ 2 * M * X ^ (9 / 10 : ℝ) := by
    have : (400 * n + 2 * |C|) * (2 * X) ^ (9 / 10 : ℝ) ≤ (400 * n + 2 * |C|) * (2 * X ^ (9 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left hTwiceXNineTenthsBound (by positivity)
    rw [hM]
    nlinarith
  have hCoeffLeXTenth : 2 * M * n + 1 ≤ X ^ (1 / 10 : ℝ) := by
    have hle : (2 * M * n + 1) ^ (10 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
    have := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num,
      Real.rpow_rpow_inv (by positivity) (by norm_num)] at this
    rwa [show ((10 : ℝ)⁻¹) = 1 / 10 by norm_num] at this
  have hsplit : X = X ^ (1 / 10 : ℝ) * X ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add hXPos]
    norm_num
  have hScaledNineTenthsLtX : 2 * M * n * X ^ (9 / 10 : ℝ) < X := by
    have := mul_le_mul_of_nonneg_right hCoeffLeXTenth hXNineTenthsPos.le
    nlinarith
  have hnPos : 0 < n := by linarith
  rw [lt_div_iff₀ hnPos]
  nlinarith

end ZetaTheory.PrimeScaleAux
