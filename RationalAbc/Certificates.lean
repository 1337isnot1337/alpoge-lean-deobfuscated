import RationalAbc.Auxiliary
import RationalAbc.Certificates.Family

/-!
# Two uses of the same auxiliary polynomial

The first theorem supplies the concrete certificate construction
used in the rational abc argument, conditional only on elimination.

The second result reproduces the pair assembled in P.M53904 and
P.M29792. Its first projection is the auxiliary polynomial theorem
already proved independently. Its other projection gives a family
of certificates with the separate dyadic parameters of P.M55483.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Certificates

-- Project 11 · P.M58921 · lines 41–50 · adapted
-- Supply the auxiliary polynomial proof, leaving the elimination input explicit.
theorem certificate_from_balance (eliminate : Elimination) :
    CertificateFromBalance homogeneousCertificate :=
  certificate_of_elimination auxiliary_polynomial eliminate

-- Project 11 · P.M53904 · lines 65–70
theorem assemble (mean : MeanLowerBound) (tail : TailBound) (pole : ExcessFromTail)
    (count : DimensionFromMeanAndExcess)
    (hScale : CertificateScaleBalance) (frame : FrameWeights)
    (subst : SubstitutionSupport) (ex : SupportFromDimension) (divisibility : SupportDivisibility)
    (deriv : DerivativeDivisibility) (aux : VanishingFromSupport) (cert : FamilyFromElimination) :
    AuxiliaryPolynomialExists ∧ (Elimination → CertificateFamily 4 familyDepth familyDegreeBound) :=
  -- Only the second component needs the certificate scale and elimination.
  have h := aux (ex (count mean (pole tail)) frame subst) divisibility deriv
  ⟨h, cert hScale h⟩

-- Project 11 · P.M29792 · lines 16–19
private theorem polynomial_and_certificates :
    AuxiliaryPolynomialExists ∧ (Elimination → CertificateFamily 4 familyDepth familyDegreeBound) :=
  assemble mean_lower_bound tail_bound excess_of_tail dimension_of_mean_and_excess
    certificate_scale_balance frame_weights substitution_support
    polynomial_of_dimension support_to_divisibility derivative_divisibility
    support_to_vanishing family_from_elimination

-- Project 11 · P.M29792 · lines 24–25
theorem certificates_of_elimination : Elimination → CertificateFamily 4 familyDepth familyDegreeBound :=
  polynomial_and_certificates.2

end RationalAbcReading.Certificates
