# How can one coefficient test whether all labels agree?

Give each site in a finite nonempty set $S$ a label $j(s)$ from
$0,\ldots,M-1$. Each site contributes one polynomial depending only on
its own label. The coefficient at $D=(|S|-1)M$ in their product is one
if all labels agree, and zero otherwise.

Take two sites with $M=2$, so $D=2$. Choose the first site as the reference
and give it label $1$. It contributes $X^2+X+1$. The second site contributes
one of the two [Lagrange polynomials](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L21-L27).

| Second label | Product | Coefficient at 2 |
| --- | --- | --- |
| 0 | $(1-X)(X^2+X+1)=1-X^3$ | 0 |
| 1 | $X(X^2+X+1)=X^3+X^2+X$ | 1 |

## Turning evaluation into multiplication

The reference site $s_0$ with label $a=j(s_0)$ contributes the kernel

$$
K_{D,a}(X)=\sum_{i=0}^D a^i X^{D-i}.
$$

For a polynomial $R$ of degree at most $D$, the term $[X^i]R$ pairs with
$a^i$ in the coefficient at $D$. Thus $[X^D] (RK_{D,a})=R(a)$.

Take $R$ to be the product of the Lagrange polynomials $L_{j(s)}$ over
the other sites. Each has degree at most $M$, so $R$ meets the degree
bound and the complete product has degree at most $2D$.
Each $L_{j(s)}(a)$ is one when $j(s)=a$ and zero otherwise. A single
mismatch kills the product. For a singleton $S$, the empty product is
one and $D=0$.

## Source and comparison

[Proof.lean](Proof.lean) follows Alpöge, Anonymous and Claude,
[MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 11, `P.M36926`, namespace `w357961.w266676`. The inventory records
identical copies in projects 01 through 13. The line numbers are original
and link to the corresponding reading edition.

| Lines | Original | Teaching name |
| --- | --- | --- |
| [11](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L16) | `v757872` | `evalKernel` |
| [13–14](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L18-L19) | `w821412` | `natDegree_evalKernel_le` |
| [16–20](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L21-L25) | `w260815` | `coeff_mul_evalKernel` |
| [24](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L29-L30) | `v467792` | `selector` |
| [26–30](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L32-L36) | `w407377` | `prod_selector` |
| [32–34](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L38-L40) | `w385137` | `natDegree_prod_basis_le` |
| [36–39](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L42-L45) | `w633808` | `natDegree_prod_selector_le` |
| [41–51](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L47-L57) | `w762471` | `coeff_prod_selector` |

The adapted proof displays the coefficient sum, separates the reference
site and adds the degree bounds explicitly. Its final step handles
agreement and a mismatching factor separately. The archive simplifies
the product to an indicator first. [Check.lean](Check.lean) compares
both definitions and all six theorem types by definitional equality,
then audits the axioms of all sixteen declarations.

[The quadratic filter](QuadraticFilter.md) uses the degree bound to
isolate a coefficient after substitution. The [tensor application](../../Edition/P/Auxiliary/P/PolynomialDiagonalCoefficientExtraction.lean#L78-L97)
combines both tests.

After [setting up Lean](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/EqualitySelector
```
