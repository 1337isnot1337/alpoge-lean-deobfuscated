/- Reading edition
Assembles compactness, evaluation, pointwise estimates, terminal conditions, and extension
results from the logarithmic and height arguments into the explicit bounds structure.
-/

import P.Hypersurfaces.H.HypersurfaceReductionAssembly
import P.Hyperbolicity.H.HyperbolicProofInputAssembly
import P.Arithmetic.H.HeightAndFinitenessConclusions

namespace SmoothHypersurfaces2

open ArithmeticCore ArithmeticCore.Hyperbolic2

theorem explicit_bounds_of_ingredients : ArithBounds :=
  have i := Log2.inputs
  have s := Log2.log_proof_steps
  have t := ImportedLogarithmicSpecialAck.log_descent_height_steps
  ⟨t.compactness, t.uniformizer_step t.initialData2 t.auxiliaryData, t.evaluation, ImportedLogarithmicSpecialAck.projective_height_bound,
    s.smoothModelMonomial i.resolution i.principal i.extensionCompanion (s.monomialInput i.pointwiseCompanion), i.exists_local_sheets_of_covering,
    i.pointwiseInput, i.periodRepresentationWithDenominator, i.right_terminal_condition, i.base20, i.penultimate_consequence, i.common_pointwise_consequence,
    i.pointwise_conclusion, i.terminal_consequence, i.noetherNormalization, ImportedLogarithmicSpecialAck.finite_integral_ratio_image⟩

end SmoothHypersurfaces2
