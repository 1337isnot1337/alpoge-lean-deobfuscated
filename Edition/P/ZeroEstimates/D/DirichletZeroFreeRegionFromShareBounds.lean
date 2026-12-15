/- Reading edition
Combines the principal and nonprincipal character cases to derive the Dirichlet zero-free
region right of the critical line from the share kernel hypothesis and RH.
-/

module

public import P.ZeroEstimates.D.DirichletZeroFreeRegionAndGRH
public import P.ZeroEstimates.N.NonprincipalLFunctionNonvanishing
public import P.ZeroEstimates.P.PrincipalCharacterZerosFromRH

@[expose] public section

namespace ZeroEstimates.FieldBounds

theorem dirichlet_zero_free_of_kernel_and_rh (hB : galoisShareKernelHypothesis) (hRH : RiemannHypothesis) :
    dirichletZeroFreeRightHalfPlane := by
  intro N _ χ s hs h
  by_cases hχ : χ = 1
  · subst hχ
    exact principal_lfunction_ne_zero_of_rh hRH N hs (h.resolve_left fun h' => h' rfl)
  · exact nonprincipal_lfunction_ne_zero_of_kernel hB hχ hs

end ZeroEstimates.FieldBounds
