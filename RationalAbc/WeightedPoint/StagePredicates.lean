import RationalAbc.WeightedPoint.Vanishing

/-!
# The two stages in the radical estimate

Project 11, `P.M41697`. The generic large-case reduction takes a certificate
predicate and a finite prime-selection bound. Here we fix both inputs.

At stage zero the active factors are the bases in the three factorizations.
At the next stage they are the two linear forms Y and X + Y. Membership in
the resulting space at index 2 puts the lift of (Y(X + Y))^(2κ + 1) among the
polynomials that vanish at the selected prime. The contradiction proof is
`radical_bound_of_membership` in `RationalAbc.WeightedPoint`.
-/

namespace RationalAbcReading.WeightedPoint

open RationalAbcReading.Certificates

-- Project 11 · P.M41697 · lines 107–108
/-- Use the same threshold B for height and coefficients, with two stages. -/
def SelectedLogBound : Prop :=
  LogBoundFromCertificate homogeneousCertificate (PrimeSelection terminalVanishing)

-- Project 11 · P.M41697 · line 115
/-- The three inputs to the contradiction argument, in their original order. -/
def ContradictionReduction : Prop :=
  PolynomialBounds → PointAndWeights → SecondStageMembership → SelectedLogBound

end RationalAbcReading.WeightedPoint
