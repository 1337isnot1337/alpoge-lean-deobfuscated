/- Reading edition
Proves that each element adjoined from τ satisfies a polynomial relation bounding heights
of its specializations linearly in the degree and parameter heights, together with a
finite place norm inequality.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.A.AdjoinedFractionRepresentation
import P.Varieties.H.HeightBoundsAndRationalSpecialization
import P.AdditionalResults.F.FinitePlaceHeightsAndOrbitZeros
set_option autoImplicit false

namespace ProjectiveVarieties2.B
open MvPolynomial
theorem adjoin_height_control : AdjoinHeightControl := by
  refine ⟨fun K _ _ p τ z h => ?_, fun F _ _ w b h => (mul_le_mul_of_nonneg_right (ArithmeticBackground.le_inv_norm_of_lt_one w h) (Nat.cast_nonneg _)).trans_eq (inv_mul_cancel₀ (zero_lt_one.trans (ArithmeticBackground.one_lt_prime_norm w)).ne')⟩
  obtain ⟨a, b, n, rfl⟩ := Normalization.exists_quotient_repr2 h
  obtain ⟨c, hc⟩ := ProjectiveVarieties2.HeightSpecialization.exists_logHeight_eval_le (map (algebraMap ℤ ℚ) a)
  obtain ⟨c', hc'⟩ := ProjectiveVarieties2.HeightSpecialization.exists_logHeight_eval_le (map (algebraMap ℤ ℚ) b)
  have z : ∀ f : MvPolynomial (Fin p) ℤ, pderiv none (rename some f) = 0 := fun f => pderiv_eq_zero_of_notMem_vars fun m => by simpa using mem_vars_rename _ _ m
  have d : pderiv none (rename some b * X none - rename some a) = rename some b := by simp [z]
  refine ⟨rename some b * X none - rename some a, c + c', ?_, by rwa [d, aeval_rename], fun F _ _ y e m => ?_⟩
  · rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
    exact sub_eq_zero.2 (mul_div_cancel₀ _ n)
  · rw [d, aeval_rename] at m
    rw [map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm, ← eq_div_iff m] at e
    have h1 := hc F (y ∘ some)
    have h2 := hc' F (y ∘ some)
    rw [aeval_map_algebraMap] at h1 h2
    rw [e, Nat.cast_add, add_mul]
    exact (ProjectiveVarieties2.HeightSpecialization.hDivEq2 _ _).trans (add_le_add h1 h2)
theorem adjoin_height_control_of_imports : ImportedFoundations → AdjoinHeightControl := fun _ => adjoin_height_control

end ProjectiveVarieties2.B
