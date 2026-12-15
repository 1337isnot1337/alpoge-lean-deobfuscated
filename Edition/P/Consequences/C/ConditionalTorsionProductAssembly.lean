/- Reading edition
Combines four established auxiliary results to derive a conditional implication whose
remaining hypotheses include the geometric torsion product identity.
-/

module
public import P.Consequences.M.ModularDataForThetaTorsion
public import P.Consequences.T.ThetaTorsionProductAssembly
public import P.Consequences.T.TorsionProductsAndLatticeDiscriminants
public import P.Consequences.S.ScaledPeriodEisensteinInvariants

@[expose] public section

namespace ArithmeticResults

theorem combine_torsion_product_inputs : ThetaTorsionCompatibilityOfModularData :=
  theta_product_of_combined_inputs theta_torsion_data_of_modular_inputs torsion_product
    scaled_period_eisenstein_invariants theta_product_of_realization_and_cubic

end ArithmeticResults
