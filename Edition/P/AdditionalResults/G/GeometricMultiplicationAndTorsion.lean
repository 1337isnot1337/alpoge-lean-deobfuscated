/- Reading edition
Defines the assertion that multiplication by every positive integer n is surjective on
geometric points and has kernel of cardinality n raised to twice the dimension.
-/

import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Hypotheses

open NumberField IsDedekindDomain AbelianVarietyArithmetic Height

def GeometricDivisibilityAndTorsion : Prop :=
  ∀ (K : ComplexSubfield) (A : AbelianVariety3 K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := GeometricPoint2 A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := GeometricPoint2 A) n).ker = n ^ (2 * dim A)

end Hypotheses
