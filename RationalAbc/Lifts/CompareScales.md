# Two-Scale Distance Comparison in a Metric Cone

## Geometric Setting and Goal

In a metric cone $(X, \operatorname{dist})$ with radial norm $\|u\| := \operatorname{dist}(u, 0)$,
suppose we wish to bound the squared distance $\operatorname{dist}(y, x)^2$ between a point $y$
and a scaled reference point $x$. The central difficulty is asymmetric control across two scales:
an *upper* bound on the radius $\|y\|$ is known relative to a first scale $a$, whereas directional
alignment with $x$ is controlled at a second scale $b$ via the cone's polar pairing. In
MIT Project 11 (`P.M50245.lean:18-45`), $y = y(E)$ is evaluated along a level-$j$ object while
$x = \ell \cdot L'.G(j, E)$ sits on a second lift $L'$ of radial norm $\ell b$, compared against a
first lift $L$ of radial norm $\ell a$.

## Step 1: Polarization Converts Pairing Control into Distance Control

The cone inner product is defined by polarization:
$$\langle v, u \rangle := \frac{\|v\|^2 + \|u\|^2 - \operatorname{dist}(v, u)^2}{2}.$$
Geometrically, the hypothesis $\langle v, u \rangle \ge \|v\|^2 - d\|v\|$ says that the radial
projection of $u$ onto the ray through $v$ reaches at least $\|v\| - d$. Clearing the denominator
and invoking symmetry $\operatorname{dist}(v, u) = \operatorname{dist}(u, v)$ immediately yields the
cosine-law inequality (`P.M50245.lean:10-13`, `w999721`):
$$\operatorname{dist}(u, v)^2 \le \|u\|^2 - \|v\|^2 + 2d\|v\|.$$
This identity isolates the purely radial difference $\|u\|^2 - \|v\|^2$ from a single linear
angular-defect term $2d\|v\|$, requiring nothing beyond the metric-cone structure.

## Step 2. Coupling the two scales

The translated lemma `compare_scales` takes the radius identities,
the sign and size conditions, and the pairing inequality as hypotheses.
The original lift construction below explains where they come from.

In the lift comparison (`P.M50245.lean:20-40`, `w599500`), the two scales satisfy $a^2 = jw$ and
$b^2 = jw'$ with sub-unit radii $a, b \le 1$ (`P.M50245.lean:22-27`), while the lift estimates
provide $\|x\| = \ell b$, the radial upper bound $\|y\| \le \ell a + \nu + d$ incorporating an
auxiliary defect $\nu \ge 0$ (`P.M50245.lean:29-33`), the polar pairing bound
$\langle x, y \rangle \ge \|x\|^2 - d\|x\|$ (`P.M50245.lean:34-37`), and $d \ge 0$ via an
independent companion extension (`P.M50245.lean:38-39`). Since $\|y\| \ge 0$, squaring the radial
bound gives $\|y\|^2 \le (\ell a + \nu + d)^2$ (`P.M50245.lean:40`). Substituting this and
$\|x\| = \ell b$ into `w999721` produces
$$\operatorname{dist}(y, x)^2 \le \ell^2(a^2 - b^2) + 2\ell a(d + \nu) + 2\ell b d + (d + \nu)^2.$$

## Step 3: Eliminating the Local Radii via Nonnegative Slack

Substituting $a^2 - b^2 = j(w - w')$ expresses the quadratic leading term purely in terms of the
weight difference $w - w'$, leaving local dependence on $a$ and $b$ only in the linear cross terms.
Because $\ell, d, \nu \ge 0$ and $a, b \le 1$, three nonnegative slack terms (`P.M50245.lean:41-43`),
$$\ell(d + \nu)(1 - a) \ge 0, \qquad \ell d(1 - b) \ge 0, \qquad \ell \nu \ge 0,$$
witness the exact algebraic identity
$$4\ell(d + \nu) - \bigl(2\ell a(d + \nu) + 2\ell b d\bigr) = 2\ell(d + \nu)(1 - a) + 2\ell d(1 - b) + 2\ell \nu \ge 0.$$
Bounding $a, b \le 1$ alone replaces the cross terms by $2\ell(d + \nu) + 2\ell d = 4\ell d + 2\ell\nu$;
the third slack term $2\ell\nu \ge 0$ symmetrizes the coefficient of $\nu$ to yield the uniform bound
(`P.M50245.lean:44-45`):
$$\operatorname{dist}(y, x)^2 \le \ell^2 j(w - w') + 4\ell(d + \nu) + (d + \nu)^2.$$
Thus, once the lift construction supplies the pointwise radial and pairing bounds, the entire
two-scale comparison holds in any metric cone with no curvature hypotheses required.
