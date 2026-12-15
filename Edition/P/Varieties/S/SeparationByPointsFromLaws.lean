/- Reading edition
Shows that the separation by points property follows from the equation laws, valuation
laws, flat reduction and ratio results, via a Galois trace descent argument fed with
substitution, saturation, move and transfer data.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.S.ScaledMoveInvariance

set_option autoImplicit false
namespace ProjectiveVarieties2

theorem separated_by_points : EquationLaws → ValLaws → FlatImpliesReduction → CanonicalRatioExists → RatioValuationBound2 → ScaledIntegralTransformExists := fun k => Reduction23.holds_of_laws k.subst k.sat k.move k.hEquationTransfer

end ProjectiveVarieties2
