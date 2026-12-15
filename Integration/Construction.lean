import RationalAbc.Certificates.Construction
import P.M46214

/-!
# Checking the homogeneous certificate against project 11

P.M46214 exports the original implication defined in P.M41697, line 110.
The standalone proof in RationalAbc.Certificates.Construction supplies
that implication directly. Its two inputs are the auxiliary polynomial
statement in P.M53904 and the elimination statement in P.M18430.
-/

namespace RationalAbcReading.Original

-- Project 11 · P.M58921 · lines 41–50 · adapted
-- Apply the translated proof at the original type. This checks the certificate
-- space, the lift of the homogeneous form and the degree bound together.
theorem certificate_of_elimination : w403962.w233010.w854193.w265599 :=
  Certificates.certificate_of_elimination

end RationalAbcReading.Original
