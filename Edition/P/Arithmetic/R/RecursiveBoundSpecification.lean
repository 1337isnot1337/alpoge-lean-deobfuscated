/- Reading edition
Defines the proposition that the recursive numeric bound is monotone in both arguments and
is bounded above by (8M+8)^(3^l).
-/

import P.Arithmetic.R.RecursiveBoundsAndConstraintSpaces

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

def recursive_bound_spec : Prop := (∀ l l' M M', l ≤ l' → M ≤ M' → recursiveBound l M ≤ recursiveBound l' M') ∧
  ∀ l M, recursiveBound l M ≤ (8 * M + 8) ^ (3 ^ l)

end ArithmeticCore.ConstantTuple2
