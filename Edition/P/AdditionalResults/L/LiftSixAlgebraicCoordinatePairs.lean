/- Reading edition
Defines the coordinatewise inclusion of six pairs of elements of an intermediate field
into six pairs of algebraic numbers.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic

open Height

def up {M : ComplexSubfield} (p : Fin 6 → M × M) : Fin 6 → AlgNumbers × AlgNumbers := fun i => ((p i).1, (p i).2)

end AbelianVarietyArithmetic
