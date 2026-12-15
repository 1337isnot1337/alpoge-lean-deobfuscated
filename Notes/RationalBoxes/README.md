# How can one polynomial encode a tuple of rationals?

Let $T$ be the result of starting at 421 and applying $x\mapsto 2^x$ six
times. Take $n=2T+1$. The [explicit Fueter–Pólya result](../../Edition/Statements/FueterPolyaExplicit.lean)
makes $F(x,y)=x^n+3y^n$ injective on pairs of rationals because $n$ is odd
and at least $T$. Lean can prove both properties without evaluating $T$.

Start with $C_0=0$ on the empty tuple. Encode a nonempty tuple by

$$
C_{k+1}(x_0,\ldots,x_k)=F(x_0,C_k(x_1,\ldots,x_k)).
$$

For a pair of coordinates this gives $x_0^n+3(x_1^n)^n$.
If two codes agree, injectivity of $F$ gives equality of the first
coordinates and equality of the two tail codes. Induction recovers the
whole tuple.

Why is this a **polynomial** injection? [The Lean construction](Proof.lean)
works over a semiring. Apply it first to the formal variables, then use
`map_code` to commute the recursion with evaluation in $\mathbb Q$.
The resulting polynomial works in every fixed finite dimension, including
dimension zero. Its degree is far too large for practical encoding.

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/FueterPolyaExplicitProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/RationalBoxes
```

See the [proof guide](../../Guides/FueterPolyaExplicit.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
