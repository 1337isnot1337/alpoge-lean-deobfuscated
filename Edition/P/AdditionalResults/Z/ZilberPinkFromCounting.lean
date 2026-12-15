/- Reading edition
Assuming a counting result yielding analytic arcs and a degree level bound, proves
finiteness on curves and then the full modular Zilber–Pink statement.
-/

import Mathlib
import P.AdditionalResults.C.CurveFinitenessFromLevelBounds
import P.AdditionalResults.Z.ZilberPinkFromCurveFiniteness
import P.AdditionalResults.C.ComplexFieldAutomorphisms
import P.AdditionalResults.F.FinitelyGeneratedDefinitionFields
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

theorem curve_finiteness_of_counting (hBase11 : CountingImpliesAnalyticArc) (hL : DegreePolynomialLevelBound) : uniformLevelBound :=
  curve_finiteness_of_inputs exists_galois_enclosure_with_lifts galois_inputs_hold ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec hBase11 hL finitely_generated_definition_field

theorem zilber_pink_of_counting (hBase11 : CountingImpliesAnalyticArc) (hL : DegreePolynomialLevelBound) : ZilberPinkStatement :=
  zilber_pink_of_curve_finiteness_uncond (curve_finiteness_of_counting hBase11 hL)

theorem zilber_pink_holds_of_counting (hBase11 : CountingImpliesAnalyticArc) (hL : DegreePolynomialLevelBound) : ModularUnlikelyIntersections.ZilberPinkHolds2 :=
  zilber_pink_of_counting hBase11 hL

end ModularUnlikelyIntersections.C
