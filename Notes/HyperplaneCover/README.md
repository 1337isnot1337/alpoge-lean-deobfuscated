# Why can a finite set of hyperplanes work for every exponent loss?

Fix a number field $K$ and the forms, places and frames in the
[effective subspace theorem](../../Edition/Statements/EffectiveSubspace.lean).
Its conclusion supplies a nonzero normal $y$ annihilating each qualifying
vector $x$. The height bound on $y$ depends on the forms and the dimension.
It is independent of $x$ and of the exponent parameter.

A projective height bound alone still allows infinitely many rescalings of
$y$. The [proof](Proof.lean) chooses a coordinate $y_j\ne 0$ and replaces
$y$ by $z=y/y_j$. Then $z_j=1$ and $z\cdot x=0$. Each coordinate is a
ratio $y_i/y_j$, whose logarithmic height is bounded by the vector height
after the factor $[K:\mathbb Q]$ is restored. Northcott gives a finite set
of choices for each coordinate, hence finitely many possible normals.

The order of the quantifiers is the point. First choose the finite set
of normals, then for any $\varepsilon>0$ choose a threshold index $n$
with $1/(n+1)\le\varepsilon$. The threshold can change with $\varepsilon$.
The finite family of hyperplanes stays fixed.

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/EffectiveSubspaceProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/HyperplaneCover
```

See the [proof guide](../../Guides/EffectiveSubspace.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
