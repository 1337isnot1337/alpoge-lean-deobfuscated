/- Reading edition
Packages graph, equality and inequality lemmas for definable functions into the definable
functions statement using the boundedness of the input data.
-/

import P.Vojta.D.DefinableFiniteSumsAndDeterminants
noncomputable section
namespace ArithmeticCore.Vojta
open MvPolynomial DefinableAlgebraOps

theorem definable_functions_statement_holds : DefinableFunctionsStatement := by
  intro T D
  have hTBounded := T.bounded
  exact {
    graph := definableValue_of_graph D
    eq := definable_eq_values D
    ne := fun h h' => D.not (definable_eq_values D h h')
    zero := definableValue_zero hTBounded D
    one := definableValue_one hTBounded D
    nat := definableValue_natCast hTBounded D
    int := definableValue_intCast hTBounded D
    add := definableValue_add hTBounded D
    sub := definableValue_sub hTBounded D
    neg := definableValue_neg hTBounded D
    mul := definableValue_mul hTBounded D
    inv := definableValue_inv hTBounded D
    div := definableValue_div hTBounded D
    pow := definableValue_pow hTBounded D
    ite := definableValue_ite D
    sum := definable_sum_of_pullback hTBounded D
    prod := definable_prod_of_pullback hTBounded D
    det := definable_det hTBounded D
    aeval := definableValue_aeval hTBounded D
    elim := definableFamily_sum_elim
    indep := definable_linearIndependent hTBounded D }

end ArithmeticCore.Vojta
