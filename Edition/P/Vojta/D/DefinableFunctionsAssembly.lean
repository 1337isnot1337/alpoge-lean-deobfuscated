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
  have holdsAtLocal := T.bounded
  exact {
    graph := definableValue_of_graph D
    eq := definable_eq_values D
    ne := fun h h' => D.not (definable_eq_values D h h')
    zero := definableValue_zero holdsAtLocal D
    one := definableValue_one holdsAtLocal D
    nat := definableValue_natCast holdsAtLocal D
    int := definableValue_intCast holdsAtLocal D
    add := definableValue_add holdsAtLocal D
    sub := definableValue_sub holdsAtLocal D
    neg := definableValue_neg holdsAtLocal D
    mul := definableValue_mul holdsAtLocal D
    inv := definableValue_inv holdsAtLocal D
    div := definableValue_div holdsAtLocal D
    pow := definableValue_pow holdsAtLocal D
    ite := definableValue_ite D
    sum := definable_sum_of_pullback holdsAtLocal D
    prod := definable_prod_of_pullback holdsAtLocal D
    det := definable_det holdsAtLocal D
    aeval := definableValue_aeval holdsAtLocal D
    elim := definableFamily_sum_elim
    indep := definable_linearIndependent holdsAtLocal D }

end ArithmeticCore.Vojta
