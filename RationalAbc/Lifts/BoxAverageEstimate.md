# Uniform coordinates, constant terms and box averages

Why can we shift a modular sample by an observed quantity without
changing the distance estimate? Conditional on the observation, that
shift is a permutation. The first section proves this and the third uses
it to compare the two centers.

The second section proves a separate polynomial lemma. The box-average
estimate takes the center approximation and the sample bound as
hypotheses. It does not invoke the polynomial lemma.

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

Fix an observation and a desired residue $a\in\mathbb Z/p^n\mathbb Z$.
The realization clause of `UniformOver` supplies a point in the same
fiber with the chosen coordinate equal to $a$. The labels $y_b$ stay
fixed because they are observable. This step uses only `hE.realize`.

Now fix a vector from the source level and a filtration test.
`ConstantTermData` supplies a polynomial of degree less than $k$ whose
constant coefficient is that test at the scaled parameter $k\alpha$.
The hypothesis `hon` gives vanishing at the $k$ sample points. Their
distinct residues modulo $p$ remain distinct over
$\overline{\mathbb F_p}$. A nonzero polynomial of degree less than
$k$ cannot have that many roots. Its constant coefficient therefore
vanishes, as required for the level inclusion (`P.M71466`, lines 8–22).

## 3. Box-Chain Observability and the Stability Bound

Assume $k>0$, the residues $d_a$ are distinct modulo $p$, and $u$ is
observable on $I$. The fresh-coordinate hypothesis supplies a new
uniform coordinate over the old sample and the observation.

When every endpoint name of a box chain belongs to $I$, each box depends only on
its two endpoints in $I$ (`P.M10175`, lines 31–38), so the weighted labels
$y_a = g_i(d_a) \cdot u$, their normalized local average, and the modular shift
$\omega \mapsto (X_a(\omega) \bmod p^n)_{a \le n}$ are all $I$-observable
(`P.M10175`, lines 39–44, 46–49). Extending a uniform $I$-independent vector $E$
to $E'$ and setting $F = E' + (X \bmod p^n)$ yields two uniform $I$-independent
$(n+1)$-vectors whose zero-slices recover $E$ and the shifted $n$-vector
(`P.M10175`, lines 45–58). The approximation hypothesis puts each center within $2/t$ of its normalized
$k$-sample average (`P.M10175`, lines 59–65), while sum subadditivity, the
per-sample bound $\delta + \tfrac{1}{2}$, and $k^{-1}$-homogeneity bound the
distance between the two averages by $\delta + \tfrac{1}{2}$ (`P.M10175`,
lines 66–78). Since $t \ge 4$ gives $2/t \le \tfrac{1}{2}$, the four-point
triangle inequality gives distance at most $2/t + (\delta + \tfrac{1}{2}) +
2/t \le \delta + 2$ (`P.M10175`, lines 79–84).
