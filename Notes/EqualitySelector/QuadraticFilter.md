# Why does a wrong color move the term up by a square?

The [first test](README.md) puts agreement of the auxiliary labels in
one coefficient $[Y^D]Q$. The next test compares a common color $τ$ on
the original sites with the proposed color $h$ at an extra site. The
colors and the auxiliary labels are independent.

## A mismatch leaves a term

Use the two sites from the first test, both with auxiliary label one.
Then $M=D=2$ and $Q(Y)=Y+Y^2+Y^3$. Take common color $τ=0$.
The [two examples in Lean](CheckFilter.lean) compute the entire output.

| Proposed color $h$ | Power of the node selected | Output |
| --- | --- | --- |
| 0 | 2 | $X^4 X^8=X^{12}$ |
| 1 | 3 | $X X^{12}=X^{13}$ |

The cutoff is 12. The second output is nonzero, but every coefficient
through degree 12 vanishes. This is why the bound on the coefficient index
in `quadratic_filter` matters.

## First select the index

Let $L_j$ be the Lagrange basis polynomial at node $j$ among
$0,\ldots,N-1$. Assume $τ+\deg Q<N$ and write $Q(Y)=\sum_w q_w Y^w$.
For fixed $w$, the expression

$$
X^a j^τ X^b Q(jX^m)
$$

contributes $q_w X^{a+b+mw}j^{τ+w}$. Multiply by $[Y^k]L_j(Y)$
and sum over $j$. By [interpolation](../../Edition/P/Auxiliary/L/LagrangeCoefficientExtraction.lean#L42-L45),
the sum of the scalar weights times $j^{τ+w}$ is one when $k=τ+w$
and zero otherwise.

Now take $k=h+D$. If $h+D<τ$ there is no such index. Otherwise the
whole polynomial equals $q_w X^{a+b+mw}$ for $w=h+D-τ$, including
when $w$ exceeds the degree of $Q$ and $q_w=0$.

## Then read the degree

For $0\le h,τ\le M$, set

$$
a=(M-h)^2,\qquad b=τ(2M+2D-τ),\qquad m=2(M-τ).
$$

Substituting the surviving index gives

$$
a+b+mw = M^2+2MD+(h-τ)^2.
$$

Only $h=τ$ can contribute at or below $E=M^2+2MD$. In that case
$w=D$ and the coefficient at $E$ is exactly $q_D$. The
[application to local weights](../../Edition/P/Auxiliary/P/PolynomialDiagonalCoefficientExtraction.lean#L78-L97)
uses $D=(|S|-1)M$ and $N=2|S|M+1$. Since $τ<M$ and the product in
the first test has degree at most $2D$, these nodes suffice.

## Source and comparison

[QuadraticFilter.lean](QuadraticFilter.lean) follows Alpöge, Anonymous
and Claude, project 11, `P.M36926`, namespace `w357961.w266676`.

| Original lines | Original | Teaching name |
| --- | --- | --- |
| [53–59](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L59-L65) | `w268921` | `degree_gap` |
| [61–73](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L67-L79) | `w572821` | `filter_powers` |
| [75–97](../../Edition/P/Auxiliary/P/PolynomialEqualityAndDegreeFilters.lean#L81-L103) | `w963588` | `quadratic_filter` |

The teaching proof isolates the full polynomial as `selected_monomial`
before reading its coefficient. The original takes coefficients inside
the sum. [CheckFilter.lean](CheckFilter.lean) compares all three theorem
types and audits both sets of proofs and the extra lemma. The later tensor
application is outside the comparison.
