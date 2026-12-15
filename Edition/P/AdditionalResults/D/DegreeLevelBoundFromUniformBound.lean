/- Reading edition
Combines a uniform level bound over number fields with specialization, finiteness of fixed
points and field inputs to bound levels over finitely generated fields polynomially in
degree.
-/

import Mathlib
import P.AdditionalResults.D.DegreeLevelBoundAssembly
import P.AdditionalResults.H.HeckeFixedPointFiniteness
import P.AdditionalResults.M.ModularRelationOverAlgebraicNumbers
import P.AdditionalResults.R.RationalSpecializationOfPoints
import P.AdditionalResults.C.ComplexFieldAutomorphisms
import P.AdditionalResults.H.HeckeRelationGaloisEquivariance
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.H.HeckeFixedPointsAlgebraicInstance

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.C

theorem degree_level_bound_of_uniform (hCoreInput6 : ModularUnlikelyIntersections.unitCombination) : DegreePolynomialLevelBound :=
  level_bound_step_holds (cm_degree_finite_of_level_bound hCoreInput6) field_embedding_transfer4 diagonal_absolute_value_estimates2 galois_inputs_hold ModularUnlikelyIntersections.G.hecke_relation_galois_equivariant ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec hCoreInput6
    modular_result

end ModularUnlikelyIntersections.C
