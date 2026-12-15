# When can a lift forget the second draw?

Suppose a formula uses two observations but the lift has to be a function of the
first one. Changing coordinates should also change the answer by the same symmetry.
These requirements can conflict. Let the permutations of {1, 2, 3} act on ordered
pairs of distinct numbers. Start at (1, 2) and try to return the second number
using only the first. The transposition (2 3) fixes 1 and changes the answer.
No function of 1 can give both answers.

## What removes the ambiguity

In [orbit_value_unique](EquivariantChoice.lean#L59-L75) the first observation is
$a_0$ and the answer is $x_0$. Assume every symmetry fixing $a_0$ fixes $x_0$.
If $g a_0 = k a_0$, then $k^{-1}g$ fixes $a_0$, so it fixes $x_0$ as well.
This gives $g x_0 = k x_0$. We can now define $f(g a_0) = g x_0$ without
remembering which symmetry we used.

[The extension](EquivariantChoice.lean#L112-L134) uses a globally fixed default
on the other orbits. This is sufficient for the extension. More generally,
each new orbit needs a value fixed by the stabilizer of its representative.
Such a value need not be fixed by the whole group.

[Equivariant choice](EquivariantChoice.lean#L199-L221) applies this construction
to the visible part `index b` of a state `b`. The assumption `conj'` takes the base
state to each admissible state. The hypothesis `hF` then identifies the transported
answer with the formula at that state. This last equality is only promised on
the admissible set.

## Three uses in Arithmetic project 11

- [choose_model](EquivariantChoice.lean#L228-L245) follows P.M42538, lines 12–37.
  The formula is known to commute with symmetries that preserve the background
  $Z$. For each admissible draw $E$, the proof uses a symmetry that sends the
  base draw to $E$ and fixes $Z$ at the same time. Separately, `hfix` says that
  every symmetry fixing the base draw fixes the base answer, even if it moves $Z$.
- [choose_fourth_term](EquivariantChoice.lean#L252-L272) follows P.M43316, lines
  13–28 and 33–46. The formula uses two draws. Its value at the base pair must be
  fixed by **every** symmetry preserving the first draw alone. This is exactly
  where the example above would fail.
- [extend_independence](EquivariantChoice.lean#L302-L332) follows P.M27786, lines
  7–26. First move $Z$ to coordinates disjoint from those of $(E,T)$. Use
  independence on disjoint supports. Then choose a symmetry taking the moved
  $Z$ back to $Z$ while fixing $T$. In the source, equality in law of $(T,σ Z)$
  and $(T,Z)$ gives this symmetry by conjugacy. Here its existence is the
  hypothesis `conj'`. It can change $E$, which is why the conclusion
  asserts independence of $(g E,T)$ and $Z$ for **some** $g$.

The Lean file proves these implications for abstract group actions. The original
probability model still has to supply the generic draws, stabilizer identities,
joint symmetries and independence laws. These three arguments cover parts of
the source modules and do not count as whole-file drafts.
