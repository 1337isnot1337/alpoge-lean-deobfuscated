# How does a list of progressions give a periodic zero set?

The [Skolem statement](../../Edition/Statements/SkolemProblem.lean) includes
a description of the zero indices of a recurrence by isolated points and a
finite list of pairs $(a,q)$. A pair contributes the indices $k\ge a$
with $k\bmod q=a\bmod q$.

Take $B$ at least as large as every isolated point and every starting
index. Take $L$ to be the product of $\max(q,1)$ over the list, with empty
product one. Then $L>0$. For any two indices **strictly beyond** $B$,
congruence modulo $L$ preserves membership in the zero set.

* No isolated point can contribute. For a positive modulus $q$, the
  starting condition is automatic and $q$ divides $L$.
* In Lean, $k\bmod 0=k$. A zero modulus therefore gives just the starting
  point, which is already behind us.

For instance, the pairs $(1,4)$ and $(3,6)$ give the valid period 24.
A smaller period may work too. [The proof](Proof.lean) deliberately uses
a product because it only needs divisibility, and makes no minimality claim.

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/SkolemProblemProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/SkolemPeriod
```

See the [proof guide](../../Guides/SkolemProblem.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
