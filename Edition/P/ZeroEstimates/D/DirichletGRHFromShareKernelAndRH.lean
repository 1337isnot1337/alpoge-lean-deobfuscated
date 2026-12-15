/- Reading edition
This implication assumes both the Galois share kernel hypothesis and RH.
The kernel controls nonprincipal characters to the right of the critical
line. RH handles principal characters there and the conductor-one case
after passage to the primitive character.
-/

module

public import P.ZeroEstimates.D.DirichletZeroFreeRegionFromShareBounds
public import P.ZeroEstimates.D.DirichletGRHByPrimitiveReduction

@[expose] public section

namespace ZeroEstimates.FieldBounds

theorem dirichlet_grh_of_kernel_and_rh (hB : galoisShareKernelHypothesis) (hRH : RiemannHypothesis) :
    GeneralizedRiemannHypothesis :=
  dirichlet_grh_of_zero_free_and_rh (dirichlet_zero_free_of_kernel_and_rh hB hRH) hRH

end ZeroEstimates.FieldBounds
