import RationalAbc.Certificates
import P.M53904

/-!
# Constructing the auxiliary polynomial

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M29792.

P.M53904, lines 65–70, combines twelve arguments into a pair of
conclusions. We supply all twelve arguments from the standalone proof
and apply the assembly theorem at its original type.

The harmonic inequality makes the weighted count of constraints smaller
than the weighted count of available monomials. After the frame change
and power substitution this gives a nonzero polynomial with gaps in its
support. Each gap gives divisibility by a power of the head variable.
The derivative estimate bounds how much of this power can be lost.

For the first conclusion, use the identity, the swap and the shear.
This choice gives one polynomial with all three vanishing properties.
The standalone theorem RationalAbcReading.Auxiliary.auxiliary_polynomial
proves this conclusion without importing any upstream modules.

For the second conclusion, P.M55483 applies the elimination hypothesis
to obtain a family of homogeneous certificates. Its dyadic parameters
differ from the ones used for the rational abc cutoff.
-/

namespace RationalAbcReading.Original.Auxiliary

-- P.M18430, line 39, and P.M98778, line 14.
open w439130.w846084 renaming w711835 → Elimination
open w439130 renaming w616844 → CertificateFamily

-- P.M53904, lines 9–11 and 56–70.
open w439130.w286904 renaming
  w506519 → AuxiliaryPolynomialExists,
  w671148 → certificateDepth,
  w995894 → familyDegreeBound,
  w278427 → assemblePolynomialAndCertificates

-- Keep P.M29792's argument order and names at this boundary.
open RationalAbcReading.WeightedCount renaming
  mean_lower_bound → weightedMeanLowerBound,          -- P.M96790, line 145, w887614
  tail_bound → tailEstimate,                          -- P.M70114, line 115, w356209
  excess_of_tail → tailToExcessBound,                  -- P.M76242, line 112, w170845
  dimension_of_mean_and_excess → weightedDimensionCount, -- P.M74503, line 162, w307041
  certificate_scale_balance → explicitHarmonicInequality -- P.M35664, line 50, w574448
open RationalAbcReading.WeightedCount.Support renaming
  frame_weights → linearChangeWeights,                -- P.M48633, line 39, w776384
  substitution_support → substitutionSupport,         -- P.M03202, line 122, w285464
  polynomial_of_dimension → existsPolynomialWithSupport -- P.M66244, line 282, w154520
open RationalAbcReading.Auxiliary renaming
  support_to_divisibility → supportToDivisibility,      -- P.M84377, line 289, w361381
  derivative_divisibility → derivativeDivisibilityLoss, -- P.M68349, line 137, w312812
  support_to_vanishing → supportToVanishing             -- P.M42692, line 76, w250288
open RationalAbcReading.Certificates renaming family_from_elimination → eliminationToCertificates -- P.M55483, w701910

-- Project 11 · P.M29792 · lines 16–19 · adapted
-- Supply the twelve translated lemmas through the local aliases above.
private theorem polynomial_and_certificates :
    AuxiliaryPolynomialExists ∧ (Elimination → CertificateFamily 4 certificateDepth familyDegreeBound) :=
  assemblePolynomialAndCertificates
    weightedMeanLowerBound tailEstimate tailToExcessBound weightedDimensionCount
    explicitHarmonicInequality linearChangeWeights substitutionSupport
    existsPolynomialWithSupport supportToDivisibility derivativeDivisibilityLoss
    supportToVanishing eliminationToCertificates

-- Project 11 · P.M29792 · lines 21–22
-- The polynomial has exact weight N, a bound for each coordinate and
-- vanishing estimates for the three substitutions indexed by Fin 3.
theorem auxiliary_polynomial : AuxiliaryPolynomialExists :=
  polynomial_and_certificates.1

-- Project 11 · P.M29792 · lines 24–25
theorem certificates_of_elimination : Elimination → CertificateFamily 4 certificateDepth familyDegreeBound :=
  polynomial_and_certificates.2

end RationalAbcReading.Original.Auxiliary
