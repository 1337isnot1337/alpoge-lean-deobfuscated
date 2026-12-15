# Effective Mordell for plane curves · conditional proof

For an irreducible plane curve of genus at least two, how large can the coordinates of a point over a number field be? The [published statement](../Edition/Statements/MordellPlaneCurves.lean) gives an explicit upper bound for the maximum of their logarithmic heights. This teaching draft follows the argument of Alpöge, Anonymous and Claude in project 11.

## Follow one coordinate

1. Start with the [last step](../MordellPlaneCurves.lean#L36-L42). It applies the same coordinate estimate at indices 0 and 1, then takes the maximum.
2. In the [coordinate estimate](Reduction.lean#L21), the change of model supplies a weighted equation. The arithmetic estimate bounds the height of the parameter `t` in a solution `(s, t)`. The [height inequalities](Transfer.lean#L39-L78) carry the bound back to the chosen coordinate.
3. [Construct the change of model](BranchLocus.lean#L166) from geometric inputs. A bound on the degrees of norm denominators is what lets the [resultant argument](ModelAssembly.lean#L362) produce the required weighted equation.

The [second reduction](../MordellPlaneCurves.lean#L49-L59) puts these steps together. Its six remaining assumptions are predicates in [Basic](Basic.lean).

| Input | What it supplies |
| --- | --- |
| `IntegralModelExistenceProp` | A bounded integral model with a function-field realization |
| `ModelRamificationProp` | Control at ramified places |
| `GoodElementExistenceProp` | A generating element with the required derivative valuations |
| `AlgebraicRelationProp` | A polynomial relation of bounded weight for the new element |
| `GenusDerivativeProp` | A choice of shift that forces large denominator degree |
| `ArithmeticHeightProp` | A height bound for the parameter of a solution of the weighted equation |

[Clearing poles](PoleClearing.lean#L208) is a separate implication from the local derivative expansion. The arithmetic files give [house and determinant estimates](Arith/NumberFieldHeights.lean), [differentiation and Sylvester matrix bounds](Arith/PolynomialHeights.lean), and [weighted homogeneous identities](Arith/WeightedHomogeneous.lean). Further work is needed to deduce the six assumptions. The [full source draft](../Edition/Statements/MordellPlaneCurvesProved.lean) includes the upstream dependencies.

## What the comparison checks

[Run the checker](../CONTRIBUTING.md#report-what-you-checked) on archive parts 10 and 11. The [table](../data/mordell-arithmetic.tsv) pairs all 159 named declarations of eight arithmetic modules, including private helpers. The replay compares their types and 13 definition or abbreviation values. A separate group compares 50 types and 46 values. Four source records are elaborated independently and compared through maps in both directions. Downstream comparisons use shared record types. The checker also audits 22 declarations for unexpected axioms.

These comparisons cover selected source statements and the conditional reductions. A passing check leaves the six hypotheses above open.
