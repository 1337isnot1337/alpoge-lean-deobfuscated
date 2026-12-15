/- Reading edition
Builds the residue setting package, namely characteristic zero, algebraic closure of both
fields, constant valuations, residue lifting and a small element, from mean data and an
existing prime of small weight.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem residue_setting_of_mean_data : ScaledPointsResidueStep := fun hA L Ω _ _ _ t ht b =>
  ⟨ht.char, ht.baseClosed, ht.closed, b.2.1, (hA.mean L Ω t ht).residue b, b.exists_ne_zero_valuation_lt_one⟩

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
