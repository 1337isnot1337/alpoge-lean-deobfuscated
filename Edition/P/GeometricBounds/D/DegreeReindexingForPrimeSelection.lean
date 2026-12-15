/- Reading edition
Transfers the assumed bounds to the requested degree formulation by unpacking the degree
parameterization and reusing the resulting positive bound.
-/

import P.GeometricBounds.S.SharpnessExamplesAssembly

noncomputable section

open NumberField Module Polynomial

namespace ArithmeticCore.MilnorWood2.AbcCriteria
open ArithmeticModel

theorem prime_selection_of_parametric_bounds : SeparationStep := by
  rintro hExistsBound d hd ⟨e, rfl⟩
  obtain ⟨B, hB, h⟩ := hExistsBound e (by omega)
  have hB0 : 0 < B := by linarith
  refine ⟨B * (B * 2), fun M => ?_⟩
  obtain ⟨t, f, ht, hm, hFProperty, -, -, hLow, hInd, α, hα, β, hβ, hAlphaAux, hβα⟩ := h (B * M)
  refine ⟨f, hm, hFProperty, le_of_mul_le_mul_left (ht.trans hLow) hB0, α, hα, β, hβ, hInd.trans ?_⟩
  have h1 : ‖α‖ ≤ 2 * ‖α - β‖ := by linarith [norm_sub_norm_le α β]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hAlphaAux.trans (mul_le_mul_of_nonneg_left h1 hB0.le)) hB0.le

end ArithmeticCore.MilnorWood2.AbcCriteria
