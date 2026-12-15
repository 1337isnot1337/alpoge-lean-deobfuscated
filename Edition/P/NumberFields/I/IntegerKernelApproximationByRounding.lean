/- Reading edition
Combines integral kernel bases, pairing extension and row span duality to approximate real
kernel vectors coordinatewise within N²/ε under an annihilation hypothesis.
-/

import P.NumberFields.T.TraceDualApproximationAndTaylorLifting
import P.NumberFields.I.IntegerKernelApproximationByDuality
import P.NumberFields.I.IntegralBasisForMatrixKernels
import P.NumberFields.I.IntegralPairingExtensionOnKernel
import P.NumberFields.R.RealRowSpanOfKernelAnnihilator

namespace ArithmeticCore.NumberFields

theorem integer_kernel_approximation : integerKernelApproximationStatement :=
  kernel_bound_of_basis_duality_rounding exists_integral_kernel_basis extend_integral_pairing_on_kernel
    mem_row_span_of_annihilates_kernel

end ArithmeticCore.NumberFields
