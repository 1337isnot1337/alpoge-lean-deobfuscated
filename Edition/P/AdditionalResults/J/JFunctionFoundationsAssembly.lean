/- Reading edition
Combines the analytic, surjectivity, lattice uniformization, modular polynomial and
isogeny arithmetic results to prove the full bundle of foundational facts about the
j-function.
-/

import Mathlib
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.M.ModularPolynomialFromNorms
import P.AdditionalResults.L.LatticeJInvariantProperties
import P.AdditionalResults.J.JInvariantAnalyticProperties

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.J

theorem jFunctionFoundations_holds : ModularUnlikelyIntersections.J.JFunctionFoundations :=
  ⟨ModularUnlikelyIntersections.J.complex_structure_of_siegel_point, ModularUnlikelyIntersections.J.siegel_action_properties, ModularUnlikelyIntersections.J.lattice_uniformization_holds, ModularUnlikelyIntersections.J.form_and_modular_poly_spec, ModularUnlikelyIntersections.J.isogeny_arithmetic_facts_spec⟩

end ModularUnlikelyIntersections.J
