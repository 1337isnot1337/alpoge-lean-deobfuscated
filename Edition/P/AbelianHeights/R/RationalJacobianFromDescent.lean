/- Reading edition
Derives rationality of Jacobian data from a descent hypothesis by extracting compatible
auxiliary blocks and a norm bound for a chosen point.
-/

module
public import P.AbelianHeights.T.ThetaChartAndLiftingInterfaces

@[expose] public section

namespace ArithmeticCore.AbelianHeights2

open FaltingsHeightBounds

theorem rational_jacobian_from_descent : RationalJacobianFromDescent := by
  intro hdesc g M hM h τ hτ I b hb hW
  obtain ⟨A, B, d, e, hA, hB, hD, z, hZ, hEq⟩ := h τ hτ I b hb hW
  obtain ⟨A', B', hMapData, hInjective, hA', hB', hProdAux, hBPrimeSpec⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB hD z hZ hEq
  exact ⟨A', B', d, e, hMapData, hInjective, hA', hB', hProdAux, z, hBPrimeSpec, hEq⟩

end ArithmeticCore.AbelianHeights2
