/- Reading edition
Excludes polynomial bijections from ℚ² to ℚ. For odd n strictly greater than 24 + 2A, with
A fixed by the specified formula, it obtains injectivity of xⁿ + 3yⁿ.
-/

import P.Arithmetic.R.RationalPairingExclusionReduction
import P.Arithmetic.R.RationalPairingRadicalInputs
import P.Arithmetic.I.InjectivityFromRadicalBounds

namespace ArithmeticCore.Deduction2.RationalValues2

theorem importedNoRatPairingProof : NoPolynomialRationalPairing := no_rat_pairing_of_inputs pairing_arithmetic_input pairing_extension_input pairing_curve_input

theorem importedRatInjectiveBoundProof : ∀ A : ℕ, A = importedTermsConstant → OddPowerInjectionAbove (24 + 2 * A) :=
  fun A h => rat_injective_of_radical_bound A (h ▸ pairing_radical_bound)

end ArithmeticCore.Deduction2.RationalValues2
