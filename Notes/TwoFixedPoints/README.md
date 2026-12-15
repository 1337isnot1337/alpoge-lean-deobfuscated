# Why can these group actions have only 12, 24 or 60 elements?

A regular tetrahedron has 12 rotations. Let them act on its 4 vertices,
4 faces and 6 edges. A rotation by $120^\circ$ has an axis through one vertex
and the opposite face, so it fixes those two and nothing else. A half
turn has an axis through the midpoints of two opposite edges. It fixes those
two edges. Every rotation except the identity fixes exactly two of the
$4+4+6=14$ objects.

Now forget the solid. Let $H$ be a finite group with $n>1$ elements
acting on a finite set $X$, and suppose that every $h\ne1$ fixes exactly two
points. The source shows that there are only two possibilities:

- some pair of points is preserved by the whole group;
- $n$ is 12, 24 or 60.

## Count the orbits that are too short

Count pairs $(h,x)$ with $h\ne1$ and $hx=x$. Each $h$ contributes two, so
there are $2(n-1)$ pairs. An orbit with $d$ points has stabilizers of
order $n/d$, so it contributes $d(n/d-1)=n-d$. Hence

$$
\sum_{\text{orbits}}(n-d)=2(n-1).
$$

This is [the counting lemma](../../Edition/P/Consequences/O/OrbitDefectCounting.lean#L14-L47)
of the source, which the note imports. Orbits with $d=n$ contribute
nothing. Call the others short. For the tetrahedron the short orbits are
the vertices, the faces and the edges, and
$(12-4)+(12-4)+(12-6)=22=2\cdot11$.

Every short orbit has $d\mid n$ and $d<n$, so $d\le n/2$. Its
contribution lies between $n/2$ and $n-1$. The total is $2n-2$. One orbit
gives too little and four give at least $2n$. So there are two or three
short orbits. If there are two, both have to contribute $n-1$ and both
have size 1.

## Three short orbits

Let $a\ge b\ge c$ be the sizes. The equation becomes $a+b+c=n+2$.

1. The largest has $a=n/2$. Otherwise all three are at most $n/3$, and the
   sum is at most $n$.
2. Now $b+c=n/2+2$. If $b\le n/4$, then $c\le n/4$ as well and the sum is
   too small. So $b$ is $n/2$ or $n/3$.
3. If $b=n/2$, then $c=2$.
4. If $b=n/3$, then $c=n/6+2$. This is more than $n/6$, so $c$ is $n/3$,
   $n/4$ or $n/5$. The three equations give $n=12$, $n=24$ and $n=60$.

The case $c=n/2$ in the last step is excluded by $c\le b$. The complete
list, proved [in Lean](Proof.lean#L44), is:

| $n$ | Short orbit sizes | Stabilizer orders |
| --- | --- | --- |
| any $n>1$ | 1, 1 | $n,n$ |
| $2k$ with $k\ge2$ | $k,k,2$ | $2,2,k$ |
| 12 | 6, 4, 4 | 2, 3, 3 |
| 24 | 12, 8, 6 | 2, 3, 4 |
| 60 | 30, 20, 12 | 2, 3, 5 |

The last three rows are the numbers of edges, vertices and faces of the
tetrahedron, of the cube and of the dodecahedron. The rotation groups of
these solids are the classical examples.

## Back to the group

In the first row, [take any $h\ne1$](Proof.lean#L161). Each of its two fixed
points has a nontrivial stabilizer, so its orbit is short and has size 1.
Both points are fixed by the whole group. In the second row the orbit of size
2 is a pair whose points every element [fixes or exchanges](Proof.lean#L177). Its
stabilizers have $k\ge2$ elements, so some $h\ne1$ fixes both points.

In the last three rows an element $h\ne1$ lies in the stabilizer of a point
in a short orbit. Its order [divides the stabilizer order](Proof.lean#L140),
which is at most 5. The source records this as $h^e=1$ for some $e$
between 1 and 5. The table says more. For $n=60$ one of
[$h^2,h^3,h^5$ is the identity](Proof.lean#L147), so there is no element
of order 4.

## Where this is used

[Project 04](../../Edition/P/Consequences/C/CoprimeGL2SubgroupDichotomy.lean#L20-L25)
takes a group of invertible $2\times2$ matrices over $\mathbb F_p$ whose
order is prime to $p$. Modulo scalars it acts on the projective line over
$\mathbb F_{p^2}$. There each nonscalar element fixes exactly two points,
its two eigenlines. The result is that the group preserves a pair of lines
or has order 12, 24 or 60 modulo scalars.

The theorem says which $n$ and orbit sizes are possible. It does not
identify the group, and this note does not prove that the rows with 24 and 60
occur. [Lean checks the tetrahedron](Check.lean#L40-L48) as the 12 even
permutations of four vertices.

## Source and replay

Adapted from project 04 of Alpöge, Anonymous and Claude. Original line
numbers link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| [P.M25166 9–42](../../Edition/P/Consequences/O/OrbitDefectCounting.lean#L14-L47) | `w875552` | Imported orbit count. |
| [P.M24624 20–39](../../Edition/P/Consequences/B/BranchDivisorClassification.lean#L25-L44) | `w890390`, `w055336` | [Three orbits](Proof.lean#L15), here with their sizes. |
| [P.M24624 41–87](../../Edition/P/Consequences/B/BranchDivisorClassification.lean#L46-L92) | `w204604` | [The table](Proof.lean#L44). Sorting the sizes replaces the symmetric cases. |
| [P.M98092 50–129](../../Edition/P/Consequences/F/FiniteActionsWithTwoFixedPoints.lean#L56-L135) | `w146015` | The statement for actions, split into [the table](Proof.lean#L111), the two pairs and the exponents. |

The source theorems keep only the order $n$ and the bound $n\le5d$ in the
last three rows. [Check.lean](Check.lean) derives both of them, at their exact
types, from the table. It also audits axioms and confirms that no proof uses the
original classification.

```sh
lake env python3 scripts/check_examples.py Notes/TwoFixedPoints
```
