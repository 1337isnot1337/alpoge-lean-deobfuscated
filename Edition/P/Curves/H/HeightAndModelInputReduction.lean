/- Reading edition
Reduces the height and model requirements using the supplied hypotheses and a nonzero
transcendental element of the function field.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem reduce_height_and_model_inputs : ReductionOfHeightAndModelInputs := by
  intro hBase34 hDensity F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := hBase34 F K t hTNeZero
  obtain ⟨C, -, -, hC, -⟩ := hDensity F K t G hK ht
  exact ⟨C, hC⟩

end ArithmeticCore.SmoothCurveData
