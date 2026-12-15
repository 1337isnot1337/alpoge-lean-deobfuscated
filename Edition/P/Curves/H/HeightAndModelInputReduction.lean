/- Reading edition
Reduces the height and model requirements using the supplied hypotheses and a nonzero
transcendental element of the function field.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

theorem reduce_height_and_model_inputs : ReductionOfHeightAndModelInputs := by
  intro hPrior hSecondInput F K _ _ _ _ hK
  obtain ⟨t, ht, -⟩ := hK.1
  have hTNeZero : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  obtain ⟨G⟩ := hPrior F K t hTNeZero
  obtain ⟨C, -, -, hC, -⟩ := hSecondInput F K t G hK ht
  exact ⟨C, hC⟩

end ArithmeticCore.SmoothCurveData
