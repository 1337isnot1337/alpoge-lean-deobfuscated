import RationalAbc.Weights
import RationalAbc.Auxiliary.Derivative
import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Auxiliary.Vanishing

/-!
# The auxiliary polynomial for rational abc

Under the harmonic balance inequality for three frames, there is a
single nonzero polynomial of weight N with both slot bounds. For every
positive exponent e prime to p it satisfies all three vanishing tests,
including the bounds on every coefficient derivative.

This is the polynomial used in the subsequent elimination argument.
-/

namespace RationalAbcReading.Auxiliary

-- Project 11 · P.M29792 · lines 16–22 · adapted
-- Expand the first projection of the pair in P.M53904, lines 65–70.
-- Only its second component uses the passage from elimination to certificates.
theorem auxiliary_polynomial : AuxiliaryPolynomialExists :=
  support_to_vanishing WeightedCount.polynomial_with_support
    support_to_divisibility derivative_divisibility

end RationalAbcReading.Auxiliary
