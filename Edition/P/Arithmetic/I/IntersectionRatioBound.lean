/- Reading edition
Uses a binomial inequality and the volume growth rate to produce a uniform constant κ
bounding the scaled pairing difference by the self intersection.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem PowerBounds2.add_one_pow_succ_le {a : ℝ} (ha : 0 ≤ a) (r : ℕ) : (a + 1) ^ (r + 1) ≤ a ^ (r + 1) + (r + 1) * (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_right ih ha
    simp only [pow_succ] at *
    push_cast
    nlinarith [show 0 ≤ ((r : ℝ) + 1) * (a + 1) ^ r by positivity]

theorem ratio_bound_from_volume_growth : RatioBoundStep := by
  intro hInput r
  refine ⟨4 * 2 ^ r + 2, by positivity, fun G _ C hCProp l X w P hP N hN c hc he => ?_⟩
  have co := w.toAdditiveConePair
  obtain ⟨ω, h0, h1, h2⟩ := hInput G C hCProp r l X w P hP N hN c hc he
  obtain ⟨a, ha⟩ := exists_nat_ge (max 1 (r * l P N / ω))
  rw [max_le_iff, div_le_iff₀ h0] at ha
  have ha0 : 0 < a := by exact_mod_cast ha.1
  have haLeft := ha.1
  obtain ⟨A, hA, k, hk, h3, h4⟩ := h1 (ω / (2 * a)) (by positivity)
  refine ⟨A, hA, k, hk, h3, ?_⟩
  have m1 := co.nsmul_mem_of_pos hA ha0
  have hSmulP := co.nsmul_mem_of_pos hP hk
  have hSmulN := co.nsmul_mem_of_pos hN hk
  have h5 := h2 _ (co.add_closed _ m1 _ hSmulP) _ hSmulN ((a + 1) * k) (by positivity)
    (by convert co.nsmul_mem_ordering h3 a using 1; module)
  have hLower := w.lower _ m1 _ hSmulP
  have h7 := w.upper _ m1 _ hSmulP _ hSmulP _ hSmulN a
    (by convert co.nsmul_mem_ordering (co.add_mem5 _ h3 _ (co.sub hSmulN)) a using 1; module) (by simpa using co.zero)
  rw [w.hom A hA A hA a a ha0 ha0, w.hom A hA P hP a k ha0 hk] at hLower
  rw [w.hom A hA N hN a k ha0 hk, w.hom P hP N hN k k hk hk, ← pow_succ] at h7
  push_cast at h5
  rw [mul_pow] at h5
  have hK : (0 : ℝ) < k ^ (r + 1) := by positivity
  generalize (k : ℝ) ^ (r + 1) = K at *
  have hDiffBound : l (a • A + k • P) (k • N) - a ^ r * k * l A N ≤ (a + 1) ^ r * (ω * K) := by
    refine le_of_mul_le_mul_left (h7.trans ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show r * l P N ≤ (a + 1) * ω by linarith)
      (show (0 : ℝ) ≤ (a + 1) ^ r * K by positivity)]
  have hSuccPowLe : ((a : ℝ) + 1) ^ r ≤ 2 ^ r * a ^ r := by rw [← mul_pow]; gcongr; linarith
  have hScaledLe := mul_le_mul_of_nonneg_right (PowerBounds2.add_one_pow_succ_le a.cast_nonneg r) (mul_pos h0 hK).le
  have hLowerAA : a * (ω * K) - ω * K / 2 ≤ a * l A A := by
    convert mul_le_mul_of_nonneg_left h4 a.cast_nonneg using 1
    field_simp
  have hW := mul_pos h0 hK
  rw [mul_left_comm] at h5
  generalize ω * K = W at *
  have h12 : W ≤ 2 * l A A := le_of_mul_le_mul_left (by nlinarith) (show (0 : ℝ) < a by positivity)
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hp : (0 : ℝ) < a ^ r := by positivity
  have h13 : k * (l A P - l A N) ≤ (2 * 2 ^ r + 1) * W := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (r + 1) * a ^ r by positivity)
    have e1 := mul_le_mul_of_nonneg_left hDiffBound (show (0 : ℝ) ≤ r + 1 by positivity)
    have e2 := mul_le_mul_of_nonneg_left hLowerAA hp.le
    have hMulBound := mul_le_mul_of_nonneg_left hSuccPowLe (show (0 : ℝ) ≤ (r + 1) * W by positivity)
    have hNonneg : 0 ≤ r * (a ^ r * W) := by positivity
    have hPosPW := mul_pos hp hW
    rw [pow_succ (a : ℝ)] at hScaledLe
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 2 * 2 ^ r + 1 by positivity)]

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
