/- Reading edition
Restates imported results that invariant modular functions with ideal-valued coefficients
are polynomials in j, including symmetric functions of permuted families and two-variable
invariant functions.
-/

module
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart2
public import P.AdditionalResults.I.InvariantPolynomialsInJ
public import P.AdditionalResults.B.BivariateSymmetricPolynomialsInJ

@[expose] public section

namespace ArithmeticResults

theorem exists_polynomial_in_j : QExpansionPolynomialInJ := by
  intro A _ _ I N a c f hN hf hc he
  exact ModularForm.exists_polynomial_in_j_of_invariant I hN hf hc he

theorem exists_esymm_polynomial_in_j2 : SymmetricFunctionsPolynomialInJ := by
  intro A _ _ I ι _ F N b c hN hF hc he k
  exact ModularForm.exists_esymm_polynomial_in_j I hN hF hc he k

theorem exists_bivariate_polynomial_in_j : TwoVariableQExpansionPolynomialInJ := by
  intro A _ _ I N a b c f hN hτ hσ hc he
  exact ModularForm.exists_bivariate_j_polynomial I hN hτ hσ hc he

end ArithmeticResults
