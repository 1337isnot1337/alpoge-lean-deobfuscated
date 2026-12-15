/- Reading edition
Proves the directional derivative limit step using that a cubic polynomial nonnegative on
all naturals has nonnegative leading coefficient, plus explicit lower and upper estimates
for quadratic sums.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

private theorem cubic_leading_coeff_nonneg (f : ℝ → ℝ) (α β γ δ : ℝ) (e : ∀ x, f x = α * x ^ 3 + β * x ^ 2 + γ * x + δ)
    (h : ∀ n : ℕ, 0 ≤ f n) : 0 ≤ α := by
  by_contra hα
  have hα : 0 < -α := by linarith [not_le.1 hα]
  obtain ⟨n, hn⟩ := exists_nat_gt ((|β| + |γ| + |δ|) / -α)
  have h1 := h (n + 1)
  rw [e] at h1
  rw [div_lt_iff₀ hα] at hn
  have x1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by simp
  have hIneq5 : |β| + |γ| + |δ| < ((n + 1 : ℕ) : ℝ) * -α := by push_cast; linarith
  generalize ((n + 1 : ℕ) : ℝ) = x at h1 x1 hIneq5
  have q : x ≤ x ^ 2 := by nlinarith
  have hBetaTerm : β * x ^ 2 ≤ |β| * x ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self β) (by positivity)
  have hGammaTerm : γ * x ≤ |γ| * x ^ 2 := mul_le_mul (le_abs_self γ) q (by linarith) (abs_nonneg γ)
  have hDeltaTerm : δ ≤ |δ| * x ^ 2 := (le_abs_self δ).trans (le_mul_of_one_le_right (abs_nonneg δ) (x1.trans q))
  have hMulLt := mul_lt_mul_of_pos_right hIneq5 (show 0 < x ^ 2 by positivity)
  nlinarith

private theorem low (a N : ℕ) : (N : ℝ) * (N - 1) * (2 * N - 1) / 6 - a * (N * (N - 1) / 2) ≤
    ∑ i ∈ Finset.range N, ((i * (i - a) : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have : (N : ℝ) - a ≤ (N - a : ℕ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast (by omega : N ≤ N - a + a)
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg N)
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    nlinarith

private theorem high (la twelveLambdaSubMeanDelta w : ℝ) (N : ℕ) : ∑ i ∈ Finset.range N, (la + (w + i) * (w + i - 1) / 2 * twelveLambdaSubMeanDelta) =
    N * la + ((w + N) * (w + N - 1) * (w + N - 2) - w * (w - 1) * (w - 2)) / 6 * twelveLambdaSubMeanDelta := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem directional_derivative_limit_step_holds : AsymptoticSumBoundHypothesis := by
  intro P twelveLambdaSubMeanDelta la G j c hk hj h
  rcases le_or_gt P 0 with hP | hP
  · exact hP.trans (by positivity)
  have key : ∀ ε > (0 : ℝ), 0 ≤ ((24 + j) ^ 3 - 24 ^ 3) / 6 * twelveLambdaSubMeanDelta + ε * (3456 * G) - P * (j ^ 3 - 18 * j ^ 2) / 6 := by
    intro ε hε
    obtain ⟨c', hc⟩ := h ε hε
    let f : ℝ → ℝ := fun x => x * j * la + ((24 * x + c + 24 + x * j) * (24 * x + c + 24 + x * j - 1) *
      (24 * x + c + 24 + x * j - 2) - (24 * x + c + 24) * (24 * x + c + 24 - 1) * (24 * x + c + 24 - 2)) / 6 * twelveLambdaSubMeanDelta +
      (ε * (24 * x + c + 24) + c') * (G * (12 * x + c) * (12 * x + 24)) -
      P * ((x * j * (x * j - 1) * (2 * (x * j) - 1) / 6 - (12 * x + c) * (x * j * (x * j - 1) / 2)) / 2)
    refine cubic_leading_coeff_nonneg f _ ((f 1 + f (-1)) / 2 - f 0) ((8 * (f 1 - f (-1)) - (f 2 - f (-2))) / 12) (f 0)
      (fun x => by simp only [f]; ring) fun n => ?_
    have h1 := hc n
    have h2 := mul_le_mul_of_nonneg_left (low (12 * n + c) (n * j)) hP.le
    rw [high, ← Finset.sum_div] at h1
    generalize ∑ i ∈ Finset.range (n * j), ((i * (i - (12 * n + c)) : ℕ) : ℝ) = s at h1 h2
    push_cast at h1 h2
    simp only [f]
    linarith
  have hCubicBound : P * (j ^ 3 - 18 * j ^ 2) / 6 ≤ ((24 + j) ^ 3 - 24 ^ 3) / 6 * twelveLambdaSubMeanDelta := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have p : 0 < |3456 * G| + 1 := by positivity
    have h1 := key (η / (|3456 * G| + 1)) (by positivity)
    have h2 : η / (|3456 * G| + 1) * (3456 * G) ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ p]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (3456 * G)]) hη.le
    linarith
  have x1 : (10 : ℝ) ^ 6 ≤ j := by exact_mod_cast hj
  generalize (j : ℝ) = x at x1 hCubicBound
  have hIneq5 : 10 ^ 6 * x ≤ x ^ 2 := by nlinarith
  have hSqLeCube : 10 ^ 6 * x ^ 2 ≤ x ^ 3 := by nlinarith
  have hCubeDiff : (24 + x) ^ 3 - 24 ^ 3 ≤ (1 + 1 / 1000) * (x ^ 3 - 18 * x ^ 2) := by nlinarith
  refine le_of_mul_le_mul_right ?_ (show 0 < x ^ 3 - 18 * x ^ 2 by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_left hCubeDiff hk]

end ArithmeticCore.ValuedFunctionFields.riemannRoch
