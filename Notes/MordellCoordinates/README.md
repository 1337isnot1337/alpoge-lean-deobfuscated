# How does a height bound give finitely many points?

Fix a number field $K$. The [special case of effective Mordell](../../Edition/Statements/EffectiveMordellSharp.lean)
bounds two kinds of coordinates. Northcott's theorem turns each bound
into a finite set inside $K$. [Proof.lean](Proof.lean) first aligns the two
height conventions by multiplying the absolute logarithmic height bound
by the degree of $K$ over the rationals.

* For a smooth plane curve of degree at least four, choose a coordinate
  $P_i$ that is nonzero. The height estimate leaves only finitely many
  possible values of $P_j/P_i$ for each $j$. Scaling all coordinates by
  the same nonzero constant leaves this ratio unchanged.
* For $y^2=f(x)$ with $f$ squarefree of degree at least five, round the
  degree up to the next even number if necessary. Its half is at least
  three, so the superelliptic bound applies. This gives finitely many
  possible $x$. Above each one, choose a solution $y$ if there is one.
  Every other solution $v$ satisfies $(v-y)(v+y)=0$, leaving at most
  two points in the fibre. A finite union of those fibres is finite.

[Check.lean](Check.lean) supplies [part A](../../Edition/Statements/EffectiveMordellSharpProvedA.lean)
to both arguments and checks the axioms of all seven theorems.
After [setting up Lean](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/MordellCoordinates
```

The [proof guide](../../Guides/EffectiveMordellSharp.md) explains the bounds
by Alpöge, Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
