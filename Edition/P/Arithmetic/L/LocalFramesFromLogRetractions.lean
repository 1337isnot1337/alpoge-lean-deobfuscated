/- Reading edition
Derives the local normal crossing frame statement by applying the logarithmic lattice
retraction hypothesis over an algebraic closure of the ambient field.
-/

import P.Arithmetic.M.MaximalJacobianDerivation

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

theorem local_frame_of_log_retraction : MaximalLogJacobianOfRetraction := by
  intro hR k K _ _ _ _ O E p τ T hk hτ
  exact MaximalJacobianDerivation.exists_maximal_jacobian_derivation (L := AlgebraicClosure K) hR O E τ T hk hτ

end ArithmeticCore.ImportedLogarithmicSpecialAck
