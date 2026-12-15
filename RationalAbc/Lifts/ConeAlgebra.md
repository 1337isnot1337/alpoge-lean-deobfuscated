# Geodesic and Box Algebra in a Hadamard Metric Cone

**Companion to** `RationalAbc/Lifts/ConeAlgebra.lean`
**Alpöge–Anonymous–Claude, project 11** · `P.M50574` (L105–132), `P.M10674` (L47–77), `P.M70436` (L25–29), `P.M07101` (L27–33)

## Why This Construction Exists

A Hadamard metric cone $(X,d,0,\cdot)$ has scaling by nonnegative
numbers and unique geodesics. We want to combine two points without
assuming an ambient vector space. Define the **box sum** by doubling
the geodesic midpoint.

$$x \boxplus_2 y := 2 \cdot \operatorname{mid}(x, y) = 2 \cdot \gamma_{x,y}\!\left(\tfrac{1}{2}\right).$$
Under the cone axioms alone, $x \boxplus_2 y$ retains an exact squared-norm
formula and a one-sided inner-product inequality strong enough to pin down identities.

## 1. Scaling Away Curvature: Concavity of the Polar Pairing

In any metric cone, the polar pairing $\langle x, y \rangle := \tfrac{1}{2}(\|x\|^2 + \|y\|^2 - d(x,y)^2)$
encodes the law of cosines. To control $\langle z, \gamma(t) \rangle$ along a geodesic
$\gamma(t) = \operatorname{geodesic}(x,y,t)$, apply the CAT(0) (CN) inequality with the
rescaled test point $T \cdot z$ ($T \ge 0$):
- The quadratic $\|T \cdot z\|^2$ terms cancel identically because $(1-t) + t = 1$.
- Radial homogeneity $\langle T \cdot z, w \rangle = T \langle z, w \rangle$ makes the
  concavity defect linear in $T$, bounded above by a constant $C$ independent of $T$.
- By `nonpos_of_forall_nnreal_mul_le` (`P.M50574` L105–111), $T \cdot d \le C$ for all
  $T \ge 0$ forces $d \le 0$ without taking a limit (just test $T = (C+1)/d$).

Hence `coneInner_concave` (`P.M50574` L113–118): $\langle z, \cdot \rangle$ is concave along geodesics.

## 2. Why the Geodesic Norm Law Is Exact

Nonpositive curvature normally gives only inequalities, yet `coneNorm_geodesic_sq`
(`P.M50574` L120–132) achieves an exact identity:
$$\|\gamma(t)\|^2 = (1-t)^2 \|x\|^2 + t^2 \|y\|^2 + 2t(1-t)\langle x, y \rangle.$$
The upper bound is the CAT(0) inequality evaluated at the vertex $0$. The matching
lower bound comes from pairing $\gamma(t)$ with its own endpoint $x$: concavity of
$\langle x, \cdot \rangle$ bounds $\langle x, \gamma(t) \rangle$ from below, while
constant-speed parameterization fixes $d(x, \gamma(t)) = t\, d(x,y)$. Substituting
both into the law of cosines reverses the inequality and pinches $\|\gamma(t)\|^2$.

## 3. Box Algebra and the Rigidity Criterion

Evaluating the geodesic laws at $t = \tfrac{1}{2}$ and scaling by $2$ cancels the $1/4$
denominators (`P.M10674` L47–50):
- **Exact norm:** $\|x \boxplus_2 y\|^2 = \|x\|^2 + \|y\|^2 + 2\langle x, y \rangle$ (`coneNorm_box_sq`).
- **Superadditivity:** $\langle z, x \rangle + \langle z, y \rangle \le \langle z, x \boxplus_2 y \rangle$ (`coneInner_add_le_box`).
- **Exact displacement:** $d(x, x \boxplus_2 y) = \|y\|$ (`dist_self_box`), giving $x \boxplus_2 0 = x$.

Because the pairing inequality points *upward*, it always bounds squared distances
*downward*. This yields two workhorse principles:
1. **Rigidity (`eq_box_of_coneNorm_le_of_coneInner`, `P.M10674` L76–77):** Any point $w$
   with $\|w\| \le \|x \boxplus_2 y\|$ and $\|x \boxplus_2 y\|^2 \le \langle w, x \rangle + \langle w, y \rangle$
   satisfies $d(w, x \boxplus_2 y)^2 \le 0$, so $w = x \boxplus_2 y$. Scalar distributivity
   (`smul_box`, L57), ray addition (`box_smul_add`, L58), and $\gamma(t) = (1-t)x \boxplus_2 ty$
   (`geodesic_eq_box`, L61–62) all reduce to pure polynomial checks via this one lemma.
2. **Nonexpansivity (`dist_box_le`, `P.M10674` L47–49):** The box sum is 1-Lipschitz
   for the sum of the two input distances. In symbols, $d(x \boxplus_2 y, x' \boxplus_2 y') \le d(x, x') + d(y, y')$.

## 4. Flat Cones and Associativity

The preceding arguments prove commutativity and compatibility with
scaling. Associativity needs an additional hypothesis in this proof.
For a subset $K$, `FlatCone K` (`P.M70436` L25–29, `P.M10674` L52–53)
requires that $K$ contains zero, is closed under scaling and box sums,
and satisfies
$$\langle u,x\boxplus_2 y\rangle = \langle u,x\rangle + \langle u,y\rangle
\qquad(u,x,y\in K).$$

For $x,y,z\in K$, both bracketings belong to $K$. Pair either one with any
$u\in K$ and expand twice. Both give the same sum of three pairings.
Taking each bracketing in turn as $u$ forces their squared distance to
vanish. This proves `FlatCone.box_assoc`.

The weighted squared-distance expansion `sum_weighted_dist_sq`
(`P.M07101` L27–33) appears before this section and does not require
the flatness hypothesis.
