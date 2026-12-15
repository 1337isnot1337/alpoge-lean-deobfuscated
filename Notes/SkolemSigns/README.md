# Can a recurrence have only finitely many negative terms?

For a valid pair of integer lists encoding a recurrence of order at most
five, the [published result](../../Edition/Statements/SkolemPositivity.lean)
supplies two computable tests. Call the test for nonnegativity everywhere
$f$ and the one for eventual nonnegativity $g$.

| $f$ | $g$ | Indices at which the sequence is negative |
| --- | --- | --- |
| true | true | None |
| false | true | Finitely many, at least one |
| false | false | Infinitely many |

A sequence nonnegative everywhere is eventually nonnegative, which rules
out the fourth Boolean pair. Zeros are allowed in all three rows.

The [key lemma](Proof.lean) works for any integer sequence. After an
eventual threshold $N$, no negative term can occur, so all negative indices
belong to the finite interval $[0,N)$. Conversely a finite set of negative
indices has an upper bound. One step beyond the bound suffices.

The conclusion proves the existence and correctness of the tests. It
does not extract an executable decision procedure.

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/SkolemPositivityProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/SkolemSigns
```

See the [proof guide](../../Guides/SkolemPositivity.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
