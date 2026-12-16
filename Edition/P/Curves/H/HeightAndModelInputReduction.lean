/- Reading edition
Chooses a nonzero transcendental element of a function field, obtains a presentation and uses the
construction of a curve from its integral closure model to realize the field as a curve function field.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem curve_from_function_field_of_presentation : CurveFromFunctionFieldStep := by
  intro hPrior hSecondInput F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := hPrior F K t hTNeZero
  obtain ⟨C, -, -, hC, -⟩ := hSecondInput F K t G hK ht
  exact ⟨C, hC⟩

end ArithmeticCore.SmoothCurveData
