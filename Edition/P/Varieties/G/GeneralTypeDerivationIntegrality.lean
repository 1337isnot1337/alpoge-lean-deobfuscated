/- Reading edition
Combines integrality certificates, derivative matrix integrality, and minimal
transcendence models with imported lattice and patch data to prove integrality of
derivative products for general-type families.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.D.DerivationDescentAndModelReduction
import P.Varieties.D.DerivationScalarExtensionOverAlgebraics
set_option autoImplicit false

namespace ProjectiveVarieties2.B

theorem general_type_derivation_integrality_of_inputs : ImportedFoundations → IntegralityCertificatesExist → DerivativeMatrixIntegrality → MinimalTranscendenceModel → GeneralTypeDerivationIntegrality := fun o =>
  growthStatement.reduction_main o.latticeInput o.patchData o.hLocalModel o.down fun _ _ _ _ _ h => AlgebraicClosureFrames.over_of_over_rat AlgNumbers h

end ProjectiveVarieties2.B
