/- Reading edition
Assembles the iterated-derivative polynomial result with another analytic ingredient by
applying a combining lemma to a list of previously proved components.
-/

module
public import P.Consequences.S.ShiftedTorsionOffLattice
public import P.Consequences.D.DirectionalDerivativeLeibniz
public import P.Consequences.D.DerivativeAsPolynomialEvaluation
public import P.Consequences.C.CoefficientLengthProperties
public import P.Consequences.D.DerivativePolynomialSizeBound
public import P.Consequences.D.DerivativePolynomialMatrixInvariance
public import P.Consequences.A.AlgebraicClosureFixedField
public import P.Consequences.D.DerivativeValueGaloisRationality
public import P.Consequences.L.LogHeightBudgetBound
public import P.Consequences.A.AuxiliaryLowerBoundAssembly
public import P.Consequences.D.DerivativeBoundFromStepLemmas

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory

open AuxiliaryLowerBoundProof in
theorem derivative_polynomial_assembly : DerivativeBoundFromPolynomialValues :=
  derivative_bound_from_steps shifted_torsion_not_mem_lattice directional_deriv_formula_holds polynomial_value_step_holds
    admissible_length_holds deriv_polynomial_bound_holds deriv_polynomial_matrix_invariant_holds galois_fixed_implies_mem
    deriv_value_in_field_holds log_height_budget_holds lower_bound_assembly_holds

end ArithmeticResults.EllipticTorsionTheory
