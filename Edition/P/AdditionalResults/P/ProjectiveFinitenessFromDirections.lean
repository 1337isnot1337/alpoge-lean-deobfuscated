/- Reading edition
Derives the stated projective finiteness conclusion from direction inclusion and an
auxiliary hypothesis by applying a finiteness result to finitely generated data.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.D.DerivationsPreserveIntegrality

set_option autoImplicit false

theorem ProjectiveVarieties2.finiteness_of_directions_included : ProjectiveVarieties2.DirectionsIncluded → ProjectiveVarieties2.UniformBoundInputs → ProjectiveVarieties2.IntegralClosureFinite := fun _ _ _ _ _ _ _ _ B _ fg => ProjectiveVarieties2.DerivationIntegrality3.fin B fg
