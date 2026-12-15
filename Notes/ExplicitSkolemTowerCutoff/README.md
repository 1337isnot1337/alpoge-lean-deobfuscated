# Why does the public Skolem formula bound both cutoffs?

**Original mathematics:** Alpöge, Anonymous and Claude, project 03.

The internal zero analysis attaches a level cutoff to every smaller order.
The published formula replaces that list of cutoffs by one cap computed
at the full order $N$. This passage proves that the replacement is large
enough, without redoing the number-field estimates that make the cutoffs
valid.

Fix the order $N$ and height parameter $M$, both natural numbers.
For $0\le j\le N$ the coefficient sums run over $0\le n\le j$ and
$0\le d\le j!$. In this rectangle the entries satisfy

$$
A(n,j,d)\le A(N,N,N!), \qquad 2d^3\le 2(N!)^3,
$$

where $A(n,e,d)=2^{2^{\operatorname{tower}(4,n+e+d+440)}}$.
Multiplying each upper bound by $(N+1)(N!+1)$ covers the full
rectangle. Together with monotonicity of the period and the
coefficient bound at fixed $M$, this gives a common upper bound
$T=T(N,M)$ for every internal level cutoff $L(j,M)$.

Write $P(j)$ for the period at order $j$. The periodicity cutoff is
the left side of the inequality

$$
\sum_{j=0}^N P(j)\bigl(L(j,M)+1\bigr)+N
\ \le\ (N+1)P(N)(T+1)+N.
$$

The $+1$ inside the sum contributes an extra period at **each**
order. The first-zero search adds **one more** $P(N)$ to the whole
sum. Adding it to the right side gives the published `skolemExplicit`
formula exactly. The argument includes $N=0$ and $M=0$. It compares
cutoffs without assuming a zero exists or proving the arithmetic
estimates behind the two coefficients.

## Source and replay

- [P.M40951:26–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M40951.lean#L26-L49):
  the existing period, coefficient budgets and the two internal cutoffs.
- [P.M74068:8–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M74068.lean#L8-L14) (`w490258`) and
  [18–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M74068.lean#L18-L63): the published formula and its
  elementary monotonicity inputs.
- [P.M74068:65–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M74068.lean#L65-L111) (`w867032`, `w023039`,
  `w954646`, `w425465`): the two budgets, the level cap and the padded
  search cutoff. [P.M44661:8–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M44661.lean#L8-L11) takes the
  weak inequality for the periodicity cutoff. Line 12 combines it with
  the strict threshold hypotheses.
- [P.M15024:36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M15024.lean#L36) and
  [P.M83133:9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M83133.lean#L9): only the values of the tower and
  cubic coefficients. Their validity theorems are not called here.

```sh
python3 scripts/check_examples.py Notes/ExplicitSkolemTowerCutoff --plan
lake env python3 scripts/check_examples.py Notes/ExplicitSkolemTowerCutoff
```

[Check.lean](Check.lean) checks both output types, axioms, and actual dependence
on the new rectangle and level arguments. Its import set does not include
the original explicit theorem or the large subspace proof. The original
numeric declarations can be compared separately by replaying the
authenticated reversible Edition passages over the same shared constants.
