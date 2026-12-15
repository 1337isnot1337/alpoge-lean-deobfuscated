/- Reading edition
Shows that the base-change laws for polynomial ideals under field extensions imply that
ideals over valuation subrings commute with extension and contraction along compatible
ring maps between valuation subrings.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.V.ValuationNormalizedIdealGenerators

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem ideal_base_change_of_field_extension_laws : FieldExtensionLaws → IdealBaseChangeCompat := fun _ _ K L _ _ _ O O' f I h => ValuationExtension6.comap_map_valuationSubring_ideal (algebraMap K L) O O' f I h

end ProjectiveVarieties2
