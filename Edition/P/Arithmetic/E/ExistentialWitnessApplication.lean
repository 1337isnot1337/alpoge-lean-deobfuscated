/- Reading edition
Extracts a witness from an auxiliary existence result and applies a second result to that
witness to establish the target proposition.
-/

import P.Arithmetic.S.SignedDigitScaleLatticeEncoding
import P.Auxiliary.F.FineApproximationHardness
import P.AdditionalResults.F.FourModuleCombinedImport

namespace ArithmeticCore.G
open AuxiliaryTheory

theorem conclusion_of_existence_witness : HasGaussianFiltrationModel :=
  let ⟨c⟩ := SignedSumProduct.hard_fine_approx.minimalFlatData_nonempty
  PlanarValuation.transportModel c

end ArithmeticCore.G
