/- Reading edition
States that the p-adic norm of an algebraic number fixed by inertia over a number field is
attained by an element of that field.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace AbelianVarietyArithmetic

def InertiaFixedNormDescent : Prop :=
  ∀ (k : ComplexSubfield) [NumberField k] (p : ℕ) [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) (z : AlgNumbers),
    (∀ g : absoluteGaloisGroup k, ActsByResiduePower e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end AbelianVarietyArithmetic
