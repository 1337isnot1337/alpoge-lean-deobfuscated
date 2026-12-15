/- Reading edition
Combines an abc-type hypothesis, the measure-zero Jacobian identity and subharmonic
Hessian bounds to prove a mean value bound away from a hypersurface, via a three-term
inequality for distinct terms.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.S.SubmeanValueVolumeLowerBound
set_option autoImplicit false

open Metric Filter Topology ArithmeticCore.Hyperbolic2

namespace ProjectiveVarieties2

theorem mean_value_bound_off_hypersurface : ExplicitEstimateStatements → IsNegligible → ExpSubharmonicHessianBound → meanValueBoundOffHypersurface := fun z _ T p => by
  refine ⟨_, fun v w₀ r K B Δ hRelZero hK hDeltaNeZero hv => SubmeanVolumeBound.volume_lower_bound_of_logSupport hRelZero hK hDeltaNeZero hv fun G hPlaceSpace hG u hu => ?_⟩
  have c : ∀ y ∈ ball w₀ r, ContinuousAt (fun y => Real.log (G y)) y := fun y hy => (hG y hy).1.log (hPlaceSpace y).ne'
  have wt : IsExpBounded2 (ball w₀ r) fun y => Real.log (G y) :=
    ⟨ContinuousOn.upperSemicontinuousOn fun y hy => (c y hy).continuousWithinAt, fun y hy =>
      ⟨Real.log (G y) - 1, (c y hy).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  refine ((z.baseConsequence p _ _ isOpen_ball wt).1 fun y hy ψ hψ hPsiProp v => ?_).2 w₀ u
    fun ζ hζ => SubmeanVolumeBound.add_smul_mem_ball2 w₀ (mem_closedBall_zero_iff.1 hζ) hu
  refine T p _ ψ y v 0 (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) hPsiProp ?_
  simp only [Real.exp_log (hPlaceSpace _)]
  exact (hG y hy).2 v

end ProjectiveVarieties2
