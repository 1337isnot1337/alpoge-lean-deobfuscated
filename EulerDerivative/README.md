# Three terms in the Euler product derivative

Original mathematics by Alpöge, Anonymous and Claude, project-zeros,
P.M78042 lines 143–166 (`w689819`).

The [Frobenius decomposition](../Edition/P/Zeta/L/LogDerivDecompositionConstruction.lean#L255)
takes the logarithmic derivative of F times a correction E. Near s,
F(z) = (z − 1)^t exp(L(z)). The hypotheses `HasDerivAt L L' s` and
`DifferentiableAt ℂ E s` justify differentiating the two factors involving
L and E at s. The logarithmic derivative is the quotient
of a derivative by its function value. It needs no choice of complex logarithm.

| Factor | Contribution at s | Why division is valid |
| --- | --- | --- |
| (z − 1)^t | t/(s − 1) | s ≠ 1 |
| exp(L(z)) | L′(s) | The exponential never vanishes |
| E(z) | E′(s)/E(s) | E(s) ≠ 0 by hypothesis |

The product rule adds these entries. The [local lemma](Product.lean) uses
the power rule for any natural t. In the application t is the indicator of
a trivial character, so the first entry is either zero or 1/(s − 1).

The archived theorem assumes the formula for F throughout Re z > 1.
Since that half-plane is open and contains s, the formula holds in a
neighborhood of s. This is precisely what permits replacing F inside a
derivative. Equality only at s would leave F′(s) undetermined.

## Replay from the repository root

```sh
lake build +P.Zeta.L.LogDerivDecompositionConstruction
mkdir -p .lake/build/lib/lean/EulerDerivative
lake env lean -o .lake/build/lib/lean/EulerDerivative/Product.olean EulerDerivative/Product.lean
lake env lean EulerDerivative/Check.lean
```

The proof imports only Mathlib. The checker compares the specialized type
with the reading edition by definitional equality. It checks the axioms of
`split`, `eulerProduct`, and the archived theorem under its reading name
`log_deriv_euler_product` against `propext`, `Classical.choice`, and `Quot.sound`.
