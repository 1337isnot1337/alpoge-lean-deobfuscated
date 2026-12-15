# How does restricting permutation indices improve the field count?

Fix $d$ and $\varepsilon>0$. Count the degree-$d$ subfields of a fixed
algebraic closure of $\mathbb Q$ with absolute discriminant at most $X$.
We use the [statement’s](../../Edition/Statements/ClassGroupsAndFields.lean)
type `Subfields`, so the elements being counted are actual intermediate fields.

For $X\ge 1$, the [proof](Proof.lean) obtains both estimates with a single
nonnegative constant $C$.

| Family | Upper bound |
| --- | --- |
| All such fields | $C X^{1+\varepsilon}$ |
| All nonzero permutation indices at least $a$, for $a\ge 1$ | $C X^{1/a+\varepsilon}$ |

For example, excluding index one permits $a=2$. The second estimate then
has exponent $1/2+\varepsilon$. The parameter controlling the loss can
be fixed before $a$ or $X$ is known. Both estimates come from the
five-exponential part of the result.

Lean records finiteness alongside each numerical bound. That extra
conclusion matters because `Set.ncard` takes the value zero on infinite sets.

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/ClassGroupsAndFieldsProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/CountingFields
```

See the [proof guide](../../Guides/ClassGroupsAndFields.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
