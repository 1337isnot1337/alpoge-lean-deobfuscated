/- Reading edition
Derives a supplementary implication from four hypotheses by applying a power result to the
inverse condition supplied by the input data.
-/

import P.AdditionalResults.L.LiftingGenericPointsThroughIterates
import P.AdditionalResults.R.RationalCurveParametrization
set_option autoImplicit false

theorem SupplementaryConditions.TraceForms.inverse_power_cube_input_size : SupplementaryConditions.TraceForms.ApproximationFromEmbeddings := SupplementaryConditions.TailControl.pow fun _ _ _ _ _ _ h => h.exists_ratio_forms
