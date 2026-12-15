# Why does copying one bit give submodularity?

Fix points $y_v$ indexed by a finite set of vertices. Write $g(A)$ for the
tensor valuation's group height on the points indexed by $A$. For sets
$S,T$ with a common vertex, [the proof](Proof.lean) gives

$$
g(S\cup T)+g(S\cap T)\le g(S)+g(T).
$$

For example, take $S=\{a,b\}$ and $T=\{b,c\}$. The inequality says
that adding $c$ to $\{a,b\}$ costs at most as much as adding it to
$\{b\}$. The shared vertex $b$ explains why.

## From one bit to one increment

Let $U\subseteq A$ be nonempty. The Boolean diagonal on $A$ is one
when all bits on $A$ agree and zero otherwise. Its valuation is
$g(A)\log 2$ by [the diagonal formula](../../Edition/P/Auxiliary/L/LogComplexityFunctionals.lean#L193).

On its support, the bits on $U$ agree. The [color constraint bound](../../Edition/P/Auxiliary/T/TensorDegenerationAndColorConstraints.lean#L132)
lets a second bit at $q$ record their common value at an additional cost
of at most $(g(U\cup\{q\})-g(U))\log 2$.

Now feed the same bit into both slots at each vertex. The resulting
tensor is exactly the diagonal on $A\cup\{q\}$. Indeed, any vertex
of $U$ links the bit at $q$ to every bit on $A$. This restriction cannot
increase the valuation. Canceling the positive factor $\log 2$ gives

$$
g(A\cup\{q\})-g(A)\le g(U\cup\{q\})-g(U).
$$

## From one increment to two intersecting sets

Start with $U=S\cap T$ and $A=S$. Add the vertices of $T$ to both
sets in the same order. The smaller set stays nonempty and nested in
the larger one. The increments telescope to
$g(S\cup T)-g(S)\le g(T)-g(S\cap T)$.
This step works for any real-valued function on finite sets satisfying
the increment inequality.

## Source and replay

Adapted from Alpöge, Anonymous and Claude, [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
project 11, `P.M00624`. The original lines link to the reading edition.

| Lines | Original | Teaching proof |
| --- | --- | --- |
| [32–50](../../Edition/P/Auxiliary/S/SubmodularityOfGroupHeights.lean#L37-L57) | private `w661806` | `agreeAfterInsert` and `diminishing` |
| [52–67](../../Edition/P/Auxiliary/S/SubmodularityOfGroupHeights.lean#L59-L74) | `w084597` | `submodularOfDiminishing` and `submodular` |

[Check.lean](Check.lean) compares the types of both tensor results with
their originals by definitional equality and audits all six proofs for
unexpected axioms.

```sh
lake env python3 scripts/check_examples.py Notes/BooleanDiagonals
```
