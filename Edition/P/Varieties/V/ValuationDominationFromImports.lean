/- Reading edition
Obtains the statement that minimal parameter models descend from algebraically closed base
changes, by applying an imported descent lemma.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.S.SpecializationDropAndLift

namespace ProjectiveVarieties2.B

theorem transcendence_descent_of_foundations : ImportedFoundations → TranscendenceDescent := fun o => WeightedMaximum.valuationDomination_of_descentVanishing o.down

end ProjectiveVarieties2.B
