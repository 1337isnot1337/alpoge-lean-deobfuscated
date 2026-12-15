/- Reading edition
Exports the local horizontal row lift reduction by directly invoking the main reduction
lemma from the local row lift sub-namespace.
-/

import P.Arithmetic.S.SimultaneousRationalPlaceApproximation

namespace ArithmeticCore.TangentBounds

theorem local_row_lift_reduction : LocalRowLiftReduction := fun hS hP _ _ hL hSizeAux5 hV hC X A Φ g J hR hΦ k =>
  LocalRowLiftBound.exists_rational_scale_and_local_corrections hS hP hL hSizeAux5 hV hC X A Φ g J hR hΦ k

end ArithmeticCore.TangentBounds
