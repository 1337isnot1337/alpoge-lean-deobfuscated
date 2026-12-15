# Coordinate Extension, Constant-Term Extraction, and Box-Average Stability

The box-average stability bound combines three ingredients: extending and
shifting uniform modular vectors while preserving independence from a finite
observation set, extracting constant terms over $\overline{\mathbb{F}_p}$ via
degree bounds, and comparing shifted centers in a metric cone by a three-step
triangle inequality.

## 1. Conditional Uniformity, Coordinate Extension, and Observable Shifts

A finite random variable $E$ is uniform over an observation $Z$ when
conditioning on $Z$ averages test functions uniformly over its codomain and
every value is realized on every $Z$-fiber (`P.M10175`, lines 10–25, 45–51).
- **Bijective transport:** Composing $E$ with $e : A \simeq C$ reindexes the
  finite sum without changing cardinality or fiber surjectivity (`P.M10175`,
  lines 18–25).
- **Coordinate extension:** Adjoining a fresh uniform coordinate $F$ over
  $(E, Z)$ makes $(E, F)$ uniform over $Z$; appending $F$ as the final entry
  yields $E' : \Omega \to (\mathbb{Z}/N\mathbb{Z})^{n+1}$ extending $E$ on the
  first $n$ entries (`P.M10175`, lines 10–25).
- **Observable translation:** Any $Z$-observable shift $d$ is constant on each
  $Z$-fiber, so adding $d(\omega)$ permutes the finite additive group on each
  fiber and preserves conditional uniformity (`P.M10175`, lines 46–51).

## 2. Constant-Term Extraction over $\overline{\mathbb{F}_p}$

Because $\mathbb{F}_p \hookrightarrow \overline{\mathbb{F}_p}$ is injective,
integers $c_0, \dots, c_{k-1}$ distinct modulo $p$ stay distinct in
$\overline{\mathbb{F}_p}$ (`P.M71466`, lines 10–11; `P.M10175`, lines 41–43).
Any polynomial $f \in \overline{\mathbb{F}_p}[T]$ with $\deg f < k$ vanishing
at all $k$ points $c_a$ must be zero—otherwise it would have at least
$k > \deg f$ roots—so its constant term $f(0)$ vanishes (`P.M71466`,
lines 19–22). Fiberwise realization and $Z$-observability of the labels $y_b$
place every residue $a \in \mathbb{Z}/p^n\mathbb{Z}$ on each $Z$-fiber at fixed
label values (`P.M71466`, lines 12–14), forcing the extracted filtration at
scaled parameter $k\alpha$ to contain the source level at scale $\alpha$
(`P.M71466`, lines 8–22).

## 3. Box-Chain Observability and the Stability Bound

When every endpoint name of a box chain belongs to $I$, each box depends only on
its two endpoints in $I$ (`P.M10175`, lines 31–38), so the weighted labels
$y_a = g_i(d_a) \cdot u$, their normalized local average, and the modular shift
$\omega \mapsto (X_a(\omega) \bmod p^n)_{a \le n}$ are all $I$-observable
(`P.M10175`, lines 39–44, 46–49). Extending a uniform $I$-independent vector $E$
to $E'$ and setting $F = E' + (X \bmod p^n)$ yields two uniform $I$-independent
$(n+1)$-vectors whose zero-slices recover $E$ and the shifted $n$-vector
(`P.M10175`, lines 45–58). Each center lies within $2/t$ of its normalized
$k$-sample average (`P.M10175`, lines 59–65), while sum subadditivity, the
per-sample bound $\delta + \tfrac{1}{2}$, and $k^{-1}$-homogeneity bound the
distance between the two averages by $\delta + \tfrac{1}{2}$ (`P.M10175`,
lines 66–78). Since $t \ge 4$ gives $2/t \le \tfrac{1}{2}$, the four-point
triangle inequality gives distance at most $2/t + (\delta + \tfrac{1}{2}) +
2/t \le \delta + 2$ (`P.M10175`, lines 79–84).
