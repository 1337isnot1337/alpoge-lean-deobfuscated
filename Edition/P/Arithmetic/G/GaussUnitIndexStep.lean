/- Reading edition
Applies a Gauss hypothesis to a single indexed element of a family lying in the relevant
range, then feeds the result into an extension hypothesis to conclude the indexed
statement.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem gauss_unit_index_step : GaussFamilyOrthonormalStep := by
  intro hG hE L Ω F _ _ _ _ _ b hb z ι _ v i _ hl
  have g := hG L Ω F b hb (v i) z ((hl _).2 ⟨i, rfl⟩)
  exact hE L Ω F b hb Ω⟮z⟯ ι v _ g.1 fun w => (g.2.1 w).symm.trans (hl w)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
