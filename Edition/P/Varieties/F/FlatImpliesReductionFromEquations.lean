/- Reading edition
Shows that the equation laws imply that a flat ideal over a local domain satisfying the
degree conditions has the reduction property, by applying a size and height comparison
result.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.F.FlatReductionMainAssembly

namespace ProjectiveVarieties2
theorem flat_implies_reduction : EquationLaws → FlatImpliesReduction := fun k => LocalPart.flat_implies_reduction2 k.sat
end ProjectiveVarieties2
