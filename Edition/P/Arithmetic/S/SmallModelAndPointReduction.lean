/- Reading edition
Derives the small model and point reduction statement using the positive constant 2(r +
1)κ obtained from the input bound.
-/

import P.Arithmetic.B.BoundedFunctionSpacesAndDimensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal Classical

theorem small_model_and_point_reduction : RestrictedHomCompositionFromPlainLimit := by
  intro hKappa r
  obtain ⟨κ, hκ, h⟩ := hKappa r
  refine ⟨2 * (r + 1) * κ, by positivity, fun G _ C hCProp l X w P hP N hN H hH c hc he hs => ?_⟩
  have co := w.toAdditiveConePair
  obtain ⟨A, hA, k, hk, h1, h2⟩ := h G C hCProp l X w P hP N hN c hc he
  have h3 := w.hom A hA H hH 1 k one_pos hk
  simp only [one_smul, Nat.cast_one, one_pow, one_mul] at h3
  have h4 : 2 * (r + 1) * (k * l A H) ≤ l A A := le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left (hs A hA) k.cast_nonneg]) hκ
  obtain ⟨n, hn, h5, -⟩ := w.determinantNorm A hA _ (co.nsmul_mem_of_pos hH hk) 0 le_rfl (by rw [h3]; linarith [w.pos A hA A hA]) 1
  exact ⟨n * k, by positivity, by convert co.add_mem5 _ (co.nsmul_mem_ordering h1 n) _ h5 using 1; module⟩

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
