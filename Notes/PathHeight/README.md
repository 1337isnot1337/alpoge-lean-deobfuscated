# How much height can a detour add?

Take two points $a,b$ at distance 6. Insert a point $p$ at distance 5
from both. The route through $p$ is four units longer than the direct
edge. The group height of the three points is at most 8, up from 6.
If $p$ lies on a shortest path from $a$ to $b$, the height stays at 6.
[Lean checks both cases](Check.lean#L21-L34).

## One insertion

Let $F$ be a tensor valuation. Write $g(S)$ for the group height of a
finite family of labels, and $d(a,b)=g(\{a,b\})$ for its distance.
The height depends only on which labels occur, so we can ignore
repetitions and use set notation.

Suppose $S$ contains $a$ and $b$. We can bound the cost of adding $p$
even when many other points are present. Apply
[submodularity](../BooleanDiagonals/README.md) to $S$ and the triple
$\{a,p,b\}$. Their intersection contains both endpoints. Monotonicity
therefore gives

$$
g(S\cup\{p\}) + d(a,b) \le g(S) + g(\{a,p,b\}).
$$

The [triangle bound](../../Edition/P/Auxiliary/S/SubmodularityOfGroupHeights.lean#L76-L90)
controls twice the last term by the perimeter. Subtract the old edge to
obtain the [insertion estimate](Proof.lean#L49)

$$
2\bigl(g(S\cup\{p\})-g(S)\bigr)
\le d(a,p)+d(p,b)-d(a,b).
$$

When the right side is zero, monotonicity gives the
[reverse inequality](Proof.lean#L65). The endpoints can coincide,
and the argument still works if $p$ is already present.

## Closing a walk

Start with one point and a loop of length zero. At each step replace
the edge from the current last point back to the first by two edges
through the next point. The insertion estimate says that the length
minus twice the height cannot decrease. This proves the
[closed-walk bound](Proof.lean#L74) for any tensor valuation, with no
assumption that the walk is simple or the labels lie in a plane.

## Source and replay

Adapted from Alpöge, Anonymous and Claude, project 11, P.M03577.
The original line numbers below link to the reading edition.

| Passage | Original | Teaching proof |
| --- | --- | --- |
| [22–44](../../Edition/P/Auxiliary/F/FlatValuationHalfSupportFormula.lean#L27-L50) | private `w129048` | [`overlap`](Proof.lean#L12) indexes both families by the finite union of their ranges. |
| [53–75](../../Edition/P/Auxiliary/F/FlatValuationHalfSupportFormula.lean#L60-L82) | `w469744` | [`closedWalk`](Proof.lean#L74) separates the insertion inequality from the induction. |

[Check.lean](Check.lean) specializes both results to the planar
valuation in the source, compares the two theorem types and checks
axioms and direct dependencies. The proof uses the source's
submodularity and triangle estimates. The detour and shortest-path
statements are consequences extracted here.

```sh
lake env python3 scripts/check_examples.py Notes/PathHeight
```
