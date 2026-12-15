/- Reading edition
Combines scheme inputs, Cramer-type quotient bounds and the dualising smoothness criterion
with the chain lemma to establish the valuation core statement.
-/

import P.SurfaceInequalities.L.LocalHomAndPrimeIdealChains
import P.SurfaceInequalities.A.AffineOpenMembershipByValuations
import P.SurfaceInequalities.D.DerivationFlatSubringSaturation

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice

theorem done (k : Scheme.SchemeInputs) (c : ValuedFunctionFields.FunctionFieldInputs) (s : EquivariantFiltrationPair.DualisingSmoothnessCriterion) : AmpleMassImpliesIndependentMass :=
  toImportedCharts k c s (core_of_lifting_and_scaling k c (place_lift_step_of_prime_chain (fun _ => chain_of_normal) k c) (scaling_reduction_of_prime_criterion (fun _ => chain_of_normal) k c))

end ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice
