/- Reading edition
Defines the bounds 1 + 2j for total degree and (100(j + 1))ʲ for coefficient norm after
applying the derivation j times to a variable.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupDifferentialSystem
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.G

open MvPolynomial

def IteratedDerivationBounds : Prop :=
  ∀ (j : ℕ) (i : Fin 5),
    ((⇑(CyclicIsogenyBounds.D ℤ))^[j] (X i)).totalDegree ≤ 1 + 2 * j ∧
      mvPolynomialCoeffNorm ((⇑(CyclicIsogenyBounds.D ℤ))^[j] (X i)) ≤ (100 * (j + 1)) ^ j

end CyclicIsogenyBounds.G
