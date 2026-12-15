/- Reading edition
Derives a stated property directly from the transfer lemma that moves integral logarithmic
tensor expansions from a field extension down to the base field.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.L.LogTensorExpansionTransfer

namespace ProjectiveVarieties2.D

theorem log_tensor_descent_of_inputs : GeometricHypotheses → B.LogTensorInversionBound → LogExpansionDescends := fun o f => seriesInput.logTensorExpansion_descends o.latticeInput f

end ProjectiveVarieties2.D
