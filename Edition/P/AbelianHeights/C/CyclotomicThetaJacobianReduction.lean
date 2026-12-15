/- Reading edition
Reduces the cyclotomic theta Jacobian statement to per-level descent hypotheses, choosing
a uniform threshold level for each genus.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

theorem cyclotomic_theta_jacobian_reduction : cyclotomicThetaJacobianReduction := by
  intro hExistsM0 hdesc g
  obtain ⟨M₀, hM0Prop, h⟩ := hExistsM0 g
  refine ⟨M₀, hM0Prop, fun M hM hdvd τ hτ I b hb hW => ?_⟩
  obtain ⟨A, B, d, e, hA, hB, hABSpec, z, hzSpec, hzBound⟩ := h M hM hdvd τ hτ I b hb hW
  obtain ⟨A', B', hMapData, hInjective, hA', hB', hProdAux, hBPrimeSpec⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB hABSpec z hzSpec hzBound
  exact ⟨A', B', d, e, hMapData, hInjective, hA', hB', hProdAux, z, hBPrimeSpec, hzBound⟩

end ArithmeticCore.AbelianHeights2
