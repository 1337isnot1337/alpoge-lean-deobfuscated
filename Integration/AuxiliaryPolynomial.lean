import P.M96790
import P.M70114
import P.M76242
import P.M74503
import P.M35664
import P.M48633
import P.M03202
import P.M66244
import P.M84377
import P.M68349
import P.M42692
import P.M55483

/-!
# Constructing the auxiliary polynomial

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M29792.

The harmonic inequality makes the weighted count of the constraints smaller
than the weighted count of available monomials. The linear change of variables
and the substitution preserve the bounds needed to find a nonzero polynomial.
A divisibility estimate then controls how much vanishing can be lost under
differentiation.

P.M53904, lines 65–70, assembles these steps and returns two conclusions.
The rational abc argument uses the first. The second additionally assumes
elimination to obtain a family of homogeneous certificates.
-/

namespace RationalAbcReading.Original.Auxiliary

-- P.M18430, line 39, and P.M98778, line 14.
open w439130.w846084 renaming w711835 → Elimination
open w439130 renaming w616844 → CertificateFamily

-- P.M53904, lines 9–11 and 56–70.
open w439130.w286904 renaming
  w506519 → AuxiliaryPolynomialExists,
  w671148 → certificateDepth,
  w995894 → certificateDegreeBound,
  w278427 → assemblePolynomialAndCertificates

-- The twelve inputs in the order used by the assembly theorem.
open w439130.w286904 renaming
  w887614 → weightedMeanLowerBound,          -- P.M96790, line 145
  w356209 → tailEstimate,                    -- P.M70114, line 115
  w170845 → tailToExcessBound,               -- P.M76242, line 112
  w307041 → weightedDimensionCount,          -- P.M74503, line 162
  w574448 → explicitHarmonicInequality,      -- P.M35664, line 50
  w776384 → linearChangeWeights,             -- P.M48633, line 39
  w285464 → substitutionSupport,             -- P.M03202, line 122
  w154520 → existsPolynomialWithSupport,     -- P.M66244, line 282
  w361381 → supportToDivisibility,           -- P.M84377, line 289
  w312812 → derivativeDivisibilityLoss,      -- P.M68349, line 137
  w250288 → supportToVanishing,              -- P.M42692, line 76
  w701910 → eliminationToCertificates        -- P.M55483, line 40

-- Project 11 · P.M29792 · lines 16–19
private theorem polynomial_and_certificates :
    AuxiliaryPolynomialExists ∧ (Elimination → CertificateFamily 4 certificateDepth certificateDegreeBound) :=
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
theorem certificates_of_elimination : Elimination → CertificateFamily 4 certificateDepth certificateDegreeBound :=
  polynomial_and_certificates.2

end RationalAbcReading.Original.Auxiliary
