/- Reading edition
Derives invariance of parameter counts under base change by dropping the extra component
from a weighted maximum specification.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.S.SpecializationDropAndLift

namespace ProjectiveVarieties2.B

theorem param_invariance_of_spec : ImportedFoundations → Spec → ParamCountBaseChangeInvariance := fun _ s => WeightedMaximum.drop s

end ProjectiveVarieties2.B
