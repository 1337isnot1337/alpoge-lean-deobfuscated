# Geodesic and Box Algebra in a Hadamard Metric Cone

**Companion to** `RationalAbc/Lifts/ConeAlgebra.lean`
**MIT Project 11 sources:** `P.M50574` (L105–132), `P.M10674` (L47–77), `P.M70436` (L25–29), `P.M07101` (L27–33)

## Why This Construction Exists

A Hadamard metric cone $(X, d, 0, \cdot)$ has nonnegative scaling and unique geodesics,
but no ambient vector-space addition. All 59 `Integration/Lifts.lean` modules need an
addition-like operation that obeys Euclidean norm identities, commutes with scaling,
and contracts distances. The key idea is to define the **box sum** by doubling the
geodesic midpoint:
$$x \boxplus_2 y := 2 \cdot \operatorname{mid}(x, y) = 2 \cdot \gamma_{x,y}\!\left(\tfrac{1}{2}\right).$$
Even in strictly negatively curved cones, $x \boxplus_2 y$ retains an exact squared-norm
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
2. **Nonexpansivity (`dist_box_le`, `P.M10674` L47–49):** Curvature makes $\boxplus_2$
   contractive: $d(x \boxplus_2 y, x' \boxplus_2 y') \le d(x, x') + d(y, y')$.

## 4. Flat Cones and Associativity

In general Hadamard cones, $\boxplus_2$ is commutative and radially homogeneous but not
associative. On a `FlatCone` (`P.M70436` L25–29, `P.M10674` L52–53), superadditivity sharpens to
equality; both bracketings of three terms then share identical norms and pairings with
every point in the cone, forcing `FlatCone.box_assoc` by the distance identity. Also included is
the weighted squared-distance expansion `sum_weighted_dist_sq` (`P.M07101` L27–33).
