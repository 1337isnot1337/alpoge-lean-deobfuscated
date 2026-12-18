/- Reading edition
Applies exists_gaussianFiltrationModel to the minimal flat Liouville data
obtained from hardness of fine approximation.
-/

import P.Arithmetic.S.SignedDigitScaleLatticeEncoding
import P.Auxiliary.F.FineApproximationHardness
import P.AdditionalResults.F.FourModuleCombinedImport

namespace ArithmeticCore.G
open AuxiliaryTheory

theorem has_gaussian_filtration_model : HasGaussianFiltrationModel :=
  let ⟨c⟩ := SignedSumProduct.hard_fine_approx.minimalFlatData_nonempty
  PlanarValuation.exists_gaussianFiltrationModel c

end ArithmeticCore.G
