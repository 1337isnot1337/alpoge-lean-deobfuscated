/- Reading edition
Combines a numeric inequality in auxiliary variables with logarithm estimates to bound the
exceptional relation quantity by (3/2)√x(l + n log x) for all x ≥ 3000.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.E.ExplicitPrimeCountingErrorFunction

namespace Deduction2
namespace ExplicitEstimates

open Complex

private lemma numeric_exceptional_bound_aux (l n s L t u K A B : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hs : 54.7 ≤ s) (hLLower4 : 7.95 ≤ L) (hL2 : L ≤ 0.2 * s) (hTNonneg14 : 0 ≤ t) (ht : t * t = s)
    (hu : u ≤ s) (hK : 2.77 ≤ K) (hLogNonneg57 : 0 ≤ A) (hA : A ≤ L) (hB0 : 0 ≤ B)
    (hB : B ≤ L / K - 1) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * u * L)) / L +
      33 * n + 2 / 25 * n * s +
      (4 / 25 * l + 3 / 10 * n) * (4 * s / L + 2 * t / K) +
      (5 / 2 * l + 8 * n + 6) * (8 * s / L ^ 2 + 2 * t / K ^ 2) +
      11 / 5 * n * u + (l + n + 1) * (A / 50 + 16 / 5 * B + 20 / K) + 3 ≤
    3 / 2 * s * (l + n * L) := by
  have hLPos : 0 < L := by linarith
  have hKPos : 0 < K := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = L⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K⁻¹ := ⟨_, rfl⟩
  have hLMulM : L * m = 1 := by rw [hm]; exact mul_inv_cancel₀ hLPos.ne'
  have hKMulK : K * k = 1 := by rw [hk]; exact mul_inv_cancel₀ hKPos.ne'
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.mpr hLPos.le
  have hkNonneg : 0 ≤ k := by rw [hk]; exact inv_nonneg.mpr hKPos.le
  have hm1 : m * 7.95 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hLLower4 hm0, hLMulM]
  have hkMulBound : k * 2.77 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hK hkNonneg, hKMulK]
  have hmSqBound : m ^ 2 * 63.2025 ≤ 1 := by nlinarith only [hm1, hm0]
  have hkSqBound : k ^ 2 * 7.6729 ≤ 1 := by nlinarith only [hkMulBound, hkNonneg]
  have hB' : B ≤ L * k - 1 := by rw [hk, ← div_eq_mul_inv]; exact hB
  have f1 : s * L * m = s := by rw [mul_assoc, hLMulM, mul_one]
  have f2 : L ^ 2 * m = L := by rw [sq, mul_assoc, hLMulM, mul_one]
  have hsLSqM : s * L ^ 2 * m = s * L := by rw [mul_assoc, f2]
  have huLM : u * L * m = u := by rw [mul_assoc, hLMulM, mul_one]
  have hsMulM := mul_le_mul_of_nonneg_left hm1 hs0
  have hsMulBound := mul_le_mul_of_nonneg_left hmSqBound hs0
  have htMulK := mul_le_mul_of_nonneg_left hkMulBound hTNonneg14
  have htMulBound := mul_le_mul_of_nonneg_left hkSqBound hTNonneg14
  have hLMulK := mul_le_mul_of_nonneg_left hkMulBound hLPos.le
  have hsMulAux := mul_le_mul_of_nonneg_left hLLower4 hs0
  have htScaledLeS : t * 7.39 ≤ s := by nlinarith only [sq_nonneg (t - 7.39), ht, hs]
  have g1 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have g2 : 0 ≤ s * m ^ 2 := mul_nonneg hs0 (sq_nonneg m)
  have htkNonneg : 0 ≤ t * k := mul_nonneg hTNonneg14 hkNonneg
  have htkSqNonneg : 0 ≤ t * k ^ 2 := mul_nonneg hTNonneg14 (sq_nonneg k)
  obtain ⟨cFirst, hcFirstDef⟩ : ∃ c : ℝ, c = s * (4 / 25 * L + 5 / 2) * m + (L ^ 2 / 50 + 16 / 5 * L + 20) * m +
      4 / 25 * (4 * s * m + 2 * t * k) + 5 / 2 * (8 * s * m ^ 2 + 2 * t * k ^ 2) +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨cSecond, hcSecondDef⟩ : ∃ c : ℝ, c = (s * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) +
      (L ^ 2 / 50 + 16 / 5 * L + 20) + (7 / 5 * s + 2 * u * L)) * m + 33 + 2 / 25 * s +
      3 / 10 * (4 * s * m + 2 * t * k) + 8 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + 11 / 5 * u +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨C0, hC0Def⟩ : ∃ c : ℝ, c = (s * 6 + (L ^ 2 / 50 + 16 / 5 * L + 20)) * m +
      6 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + (A / 50 + 16 / 5 * B + 20 * k) + 3 := ⟨_, rfl⟩
  have hcFirstLe : cFirst ≤ 3 / 2 * s := by
    rw [hcFirstDef]; linarith
  have hcSumLe : cSecond + C0 ≤ 3 / 2 * s * L := by
    rw [hcSecondDef, hC0Def]; linarith
  have hC0Nonneg : 0 ≤ C0 := by
    rw [hC0Def]; linarith
  have hnNonneg : 0 ≤ n := by linarith
  have hlMulBound := mul_le_mul_of_nonneg_left hcFirstLe hl
  have hMulBound := mul_le_mul_of_nonneg_left hcSumLe hnNonneg
  have hnMulBound := mul_le_mul_of_nonneg_right hn hC0Nonneg
  calc _ = l * cFirst + n * cSecond + C0 := by rw [hcFirstDef, hcSecondDef, hC0Def, hm, hk]; ring
    _ ≤ 3 / 2 * s * (l + n * L) := by linarith   only [hlMulBound, hMulBound, hnMulBound]

theorem exceptionalRelationBound_le (l n x : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n) (hx : 3000 ≤ x) :
    primeCountingErrorBound l n x ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs : 54.7 ≤ √x := by nlinarith
  have hLogTwoGt := Real.log_two_gt_d9
  have hK : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hLLower4 : 7.95 ≤ Real.log x := by
    have hLogXGe : Real.log 3000 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hp : Real.log ((2 : ℝ) ^ 115) ≤ Real.log ((3000 : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hp
    push_cast at hp
    linarith
  have hTNonneg14 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = √x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have hQuarterRoot : x ^ (1 / 4 : ℝ) * 7.39 ≤ √x := by
    nlinarith only [sq_nonneg (x ^ (1 / 4 : ℝ) - 7.39), ht, hs]
  have hLogXEq : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have hRootPos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hLogRootMulE : Real.log (x ^ (1 / 4 : ℝ)) * Real.exp 1 ≤ x ^ (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)) - 1)
    rw [Real.exp_sub, Real.exp_log hRootPos] at h
    rw [← le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have he := Real.exp_one_gt_d9
  have hLogRootNonneg : 0 ≤ Real.log (x ^ (1 / 4 : ℝ)) := by linarith
  have hL2 : Real.log x ≤ 0.2 * √x := by
    have := mul_le_mul_of_nonneg_left he.le hLogRootNonneg
    linarith
  have hu : x ^ (1 / 3 : ℝ) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hLog16Ge : 2.77 ≤ Real.log 16 := by rw [hK]; linarith
  have hLogNonneg57 : 0 ≤ Real.log (x / 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hA : Real.log (x / 16) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
  have hKL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hB0 : 0 ≤ Real.log (Real.log x / Real.log 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : Real.log (Real.log x / Real.log 16) ≤ Real.log x / Real.log 16 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  unfold primeCountingErrorBound
  exact numeric_exceptional_bound_aux l n (√x) (Real.log x) (x ^ (1 / 4 : ℝ)) (x ^ (1 / 3 : ℝ))
    (Real.log 16) (Real.log (x / 16)) (Real.log (Real.log x / Real.log 16)) hl hn hs hLLower4 hL2
    hTNonneg14 ht hu hLog16Ge hLogNonneg57 hA hB0 hB

end ExplicitEstimates
end Deduction2
