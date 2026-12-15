/- Reading edition
Uses that the constant field is infinite to pick a constant outside a finite exceptional
set, producing a generic choice for the coordinate function.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem exists_generic_constant : NodalShiftInverseStep := by
  intro hM L Ω F _ _ _ _ _ _ b S V hb hV f hn
  have := hb.infinite_base
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (S.nodeSupport2.image fun β => V.ev β f)
  have m := hM L Ω F b S V hb hV f l hn.full
  exact ⟨l, m.1, fun β hβ => m.2.2 _ _ (hn.glue β hβ) fun h => hl (Finset.mem_image.2 ⟨β, hβ, h⟩), hn.count⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
