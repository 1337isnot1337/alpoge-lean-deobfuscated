/- Reading edition
Assembles four component results to prove the polynomial sieve statement, which replaces
one frame coordinate by an element far from p-th powers while keeping a valid frame.
-/

module
public import P.AbelianHeights.F.FrameExchangeByUnitCoefficient
public import P.AbelianHeights.R.ResidueDerivationDescent
public import P.AbelianHeights.R.ResidueFrameGeneratesResidueField
public import P.AbelianHeights.D.DerivationKernelIsPthPowers

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual

public theorem polynomial_sieve_bounds_holds : polynomialSieveStep :=
  DifferentialFrameExchange.differential_frame_exchange_criterion DifferentialFrameExchange.derivation_kernel_eq_pth_powers DifferentialFrameExchange.residue_frame_generates DifferentialFrameExchange.residue_derivations_exist

end ArithmeticCore.AbelianHeights2.Dual
