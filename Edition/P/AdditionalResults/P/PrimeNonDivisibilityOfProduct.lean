/- Reading edition
Shows that if a natural number does not divide a product a·b then it divides neither
factor, by contraposition through divisibility of multiples.
-/

import Mathlib
import P.AdditionalResults.O.OrbitDerivationFieldData
import P.AdditionalResults.G.GoodReductionResidueOrbits

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial ArithmeticBackground
noncomputable section

theorem not_dvd_of_not_dvd_mul {a b p : ℕ} (h : ¬ p ∣ a * b) : ¬ p ∣ a ∧ ¬ p ∣ b :=
  ⟨fun hd => h (dvd_mul_of_dvd_left hd b), fun hd => h (dvd_mul_of_dvd_right hd a)⟩

end
end BoundContext
