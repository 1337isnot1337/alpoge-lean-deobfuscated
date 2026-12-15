# Why is the logarithmic derivative bounded by one?

Let $d$ be a derivation over $\mathbb Q$ on a field $K$ of characteristic
zero. The valuation $v$ takes values in `WithZero (Multiplicative ℤ)`.
Write the nonzero elements of this ordered group with zero as $t^j$,
where $j$ is an integer and $t>1$. For example, suppose $t^7$ bounds
the values $v(du)$ for $u$ in a subalgebra $B$ of $K$. A value above one then
has exponent in the short list $1,2,\ldots,7$.

The key step in the source says that if $u$ in $B$ satisfies $v(u)=1$
and $v(du)>1$, another such unit has **strictly larger** derivative
value. If any of the seven exponents occurs on units, apply this step
to a unit realizing the largest one. That is a contradiction.

## From units to arbitrary elements

Here a unit means an element of valuation one. Its inverse need not
belong to $B$. The [source statement](../../Edition/P/Vojta/L/LogJacobianSpecializationFramework.lean#L35-L38)
assumes $R\subseteq B$ are rational subalgebras, $B$ is integral over
$R$, $v(B)\le 1$ and $v(dR)\le 1$. It also assumes a uniform bound on
$v(dB)$, a representation of every valuation unit of $K$ as a quotient
of two such units in $B$, and a nonzero $q$ with $v(q)<1$ and $dq=0$.

For $x\ne 0$, write $v(x)=t^a$ and $v(q)=t^{-b}$ with $b>0$.
Then $x^b q^a$ has value one. Its logarithmic derivative is $b\,dx/x$.
Writing this unit as $u/w$ gives

$$
b\,dx/x = du/u-dw/w.
$$

In characteristic zero $b$ stays nonzero in $K$. Both $b$ and $b^{-1}$
belong to $\mathbb Q\subseteq B$, so their valuations are at most one.
Since the two valuations multiply to one, $v(b)=1$. The ultrametric inequality bounds $v(dx/x)$ by
$\max(v(du),v(dw))$. The [maximum argument](Proof.lean#L11) bounds
both values by one. At $x=0$ Lean's division convention gives zero.

Discreteness matters for this argument. Among rational exponents in
$(0,2)$, every $r$ can increase to $(r+2)/2$ without reaching 2.
[Lean checks this example](Check.lean#L17-L23).

## Where can the initial bound come from?

If $B=\mathbb Q[a,b]$ and $v(B)\le 1$, the [generator bound](Proof.lean#L54) gives
$v(dx)\le\max(v(da),v(db))$ for every $x$ in $B$. Constants have
zero derivative, sums preserve the bound, and the product rule only
multiplies derivatives by elements of valuation at most one.
The same proof works with any finite set of generators, with bound
zero for the empty set. [Combining this with the maximum argument](Proof.lean#L73)
replaces the uniform bound on $v(dB)$ by finite generation over $\mathbb Q$.

## Source and replay

Adapted from project 01 of Alpöge, Anonymous and Claude. Original
line numbers link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| [P.M77983 29–32](../../Edition/P/Vojta/L/LogJacobianSpecializationFramework.lean#L35-L38) | `w761527` | Local logarithmic derivative bound. |
| [P.M36050 54–92](../../Edition/P/Vojta/L/LocalLogarithmicDerivativeBounds.lean#L59-L97) | `w390351` | Imported reduction to two units. |
| [P.M36050 122–184](../../Edition/P/Vojta/L/LocalLogarithmicDerivativeBounds.lean#L127-L189) | `w804499` | Imported strict increase on units. |
| [P.M36050 186–237](../../Edition/P/Vojta/L/LocalLogarithmicDerivativeBounds.lean#L191-L242) | `w041947`, `w550607` | [The new proof](Proof.lean#L32) takes a maximum in place of the iteration. |

[Check.lean](Check.lean) compares the final theorem type by definitional
equality, checks the two examples, and audits axioms and direct dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/UnitDerivatives
```
