/- Reading edition
Proves the Cauchy estimate that the k-th derivative at zero of a function holomorphic on a
closed disc of radius R and bounded by B is at most k!·B/Rᵏ.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

theorem cauchy_derivative_estimate : CauchyDerivativeEstimate := by
  intro f R B k hR hf hB
  have hDiffCont : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hDiffCont
    fun z hz => hB z (Metric.sphere_subset_closedBall hz)

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
