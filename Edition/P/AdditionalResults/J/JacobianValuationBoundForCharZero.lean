/- Reading edition
Proves that over any characteristic-zero field the Jacobian-type determinant, multiplied
by a uniformizing coordinate, has valuation bounded by the product of coordinate
valuations and is below one on integral inputs.
-/

import P.AdditionalResults.M.ModPReductionHypothesisStatements
import P.AdditionalResults.J.JacobianValuationsAndUniformDenominators
set_option autoImplicit false

namespace DerivationHeights.ModPReduction
theorem logDerivativeBound_holds (k : Type) [Field k] [CharZero k] : LogDerivativeBound2 k := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (Frame2.J.jacobian_val_bound_of_transcendence (Frame2.teichScale k) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
end DerivationHeights.ModPReduction
