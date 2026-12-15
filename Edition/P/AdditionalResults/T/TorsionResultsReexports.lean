/- Reading edition
Re-exports a traced-height matrix result at specific parameters and an operator model
segment-output statement under a torsion-results namespace.
-/

import P.Varieties.O.OperatorModelLawsInstance

namespace TorsionResults
theorem matrix_traced_height_one_zero : ProjectiveVarieties2.ExistsInvariantFormMetric 1 0 := ProjectiveVarieties2.form_metric_exists_base
theorem outputMatrix : ProjectiveVarieties2.OperatorModel.CurvatureLaws := ProjectiveVarieties2.OperatorModel.outputMatrix
end TorsionResults
