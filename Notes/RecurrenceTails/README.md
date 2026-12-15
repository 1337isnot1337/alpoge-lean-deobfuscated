# How far must we search for the first negative term?

Fix an integer recurrence of order $k$. Its characteristic polynomial
must be separable with nonzero constant term. The absolute values of the
coefficients and the first $k$ terms must be bounded by $H$.

Let $B$ be `signsExplicit k H` from the [Skolem statement](../../Edition/Statements/SkolemProblem.lean).
It applies $x\mapsto 2^x$ seven times, starting at $k!+H+490$.
If all terms from index 0 **through index $B$** are nonnegative, every
term is nonnegative.

The [proof](Proof.lean) turns that implication into a statement about
the first failure. If some term is negative, the finite test has a
negative witness at or before $B$. Take the least index with a negative
term. It cannot exceed the witness, and every earlier term is nonnegative.

The size of the bound makes this a logical search guarantee. For a
different question about negative terms of order at most five, see
[the three sign classes](../SkolemSigns/README.md).

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/SkolemProblemProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/RecurrenceTails
```

See the [proof guide](../../Guides/SkolemProblem.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
