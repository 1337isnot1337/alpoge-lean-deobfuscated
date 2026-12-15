/- Reading edition
Combines the zero-free region obtained from the Galois share kernel hypothesis and RH with
the reduction to critical-line zeros to establish Dirichlet GRH.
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
