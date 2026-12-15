# How does taking no finite places recover the real approximation bound?

Fix $d\ge 2$ and $\varepsilon>0$. The [effective Ridout statement](../../Edition/Statements/EffectiveRidout.lean)
uses discrete losses $1/(t+1)$. Pick $t$ with $1/(t+1)<\varepsilon$.
Since the positive integral denominator $y$ is at least one, raising
the loss makes $y^{-2-\varepsilon}$ smaller. The strict lower bound
therefore survives the change of exponent.

Now take the set of finite primes to be empty. The sum of their
logarithms vanishes, and the product of local factors is one.
[The proof](Proof.lean) obtains a lower bound for $|\alpha-x/y|$ alone
when $\log y$ exceeds the stated threshold or equals it.

Here $\alpha$ is a real root of an integral polynomial of degree $d$
irreducible over the rationals. This specialization retains the hypotheses
that $x$ is nonzero, $y$ positive and the pair coprime.

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/EffectiveRidoutProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/RidoutExamples
```

See the [proof guide](../../Guides/EffectiveRidout.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
