/- Reading edition
Derives an equation height bound statement by feeding the hypotheses into a previously
established three term bound for distinct quantities, under undefined auxiliary
predicates.
-/

import P.AdditionalResults.U.UniformPreperiodicClosureBounds
import P.AdditionalResults.L.LinearNoetherNormalization
set_option autoImplicit false
namespace Complexes.EquationHeightProof
theorem cut2 : Complexes.EquationHeightBound := fun _ _ _ _ h _ n =>
  haveI := h.1
  exists_linear_projection_dvd_iff_mem_prime h.2 fun a => n fun G m => a G m
end Complexes.EquationHeightProof
