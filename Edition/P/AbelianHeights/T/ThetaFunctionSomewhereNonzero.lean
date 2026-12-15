/- Reading edition
Deduces from nonvanishing of theta as a function that each theta function with
characteristic is nonzero at some point of ℂ^g for Siegel matrices.
-/

module
public import P.AbelianHeights.T.ThetaJacobianIdentityReductions
public import P.AbelianHeights.T.ThetaFunctionNonvanishing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

theorem theta_nonvanishing_somewhere : positiveLevelThetaNonvanishing :=
  fun g M τ _ hτ c => theta_not_identically_zero g M τ hτ c

end ArithmeticCore.AbelianHeights2
