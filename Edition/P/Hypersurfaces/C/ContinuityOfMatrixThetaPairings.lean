/- Reading edition
Combines matrix coordinate bounds with coefficient estimates and multilinear analytic
control to prove convergence of theta inner products under coefficientwise convergence.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework
import P.Hypersurfaces.M.MatrixOperatorPairingContinuity

namespace SmoothHypersurfaces2.OperatorModel
theorem theta_pairing_continuity : FrobeniusMatrixProperties → FoundationalBounds → MultilinearFormRegularity → ThetaPairingContinuity := fun hFrobenius sl hAux _ _ r _ h _ _ _ _ _ _ _ _ =>
  codeBound.tendsto_theta_inner sl hAux (fun Y i j => PiLp.norm_apply_le (exists_bounded_bezout_coefficients Y) (i, j)) (fun Y Z => let ⟨a, b, c, d, _⟩ := (hFrobenius r).2 Y Z; ⟨a, b, c, d⟩) h
end SmoothHypersurfaces2.OperatorModel
