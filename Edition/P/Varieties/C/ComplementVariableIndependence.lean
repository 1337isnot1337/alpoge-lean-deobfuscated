/- Reading edition
Shows that polynomials in the variables outside a chosen minor's columns lying in a
suitable prime containing a complete intersection must vanish, by the main reduction
lemma.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.A.AdjointTraceIndependenceBound
set_option autoImplicit false

namespace ProjectiveVarieties2.F
theorem complement_variables_independent : GoodReductionInputs → ComplementVariablesIndependent := fun _ _ _ _ _ _ _ _ => MainReduction8.eq_zero_of_rename_mem_prime
end ProjectiveVarieties2.F
