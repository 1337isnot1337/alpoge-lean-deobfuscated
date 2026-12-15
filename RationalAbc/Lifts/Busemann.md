# Geodesic Rays, Busemann Functions, and Orthogonal Polarity in Metric Cones

## 1. Why Busemann Functions Linearize Curved Distance

In a Euclidean space, projecting onto a unit direction $u$ is recovered from
distance at infinity: $\lim_{t\to\infty}(d(tu, n) - t) = -\langle u, n\rangle$.
Geodesic rays $\gamma : \mathbb{R}_{\ge 0} \to X$ with constant speed $c$
(`P.M08252` L35, `w375085`) generalize straight rays to any metric space.
Two applications of the triangle inequality force the excess function
$\delta_t(n) := d(\gamma(t), n) - ct$ to be both antitone (`antitone`) and
uniformly bounded below by $-d(\gamma(0), n)$ (`lower_bound`). Because a
bounded-below antitone net converges to its infimum (`tendsto_busemann`), the
distance-normalized Busemann function $b_\gamma(n) := \inf_t \delta_t(n)$
always exists, vanishes at $\gamma(0)$, and is 1-Lipschitz (`lipschitzWith_busemann`).

## 2. Equivalence with MIT's Squared-Distance Functional (`P.M08252` L36–37)

The MIT source defines the ray functional `w427330` (`P.M08252` L36–37) as the
limit of $(d(\gamma(0), \gamma(t))^2 - d(n, \gamma(t))^2)/(2t)$. Substituting
$d(\gamma(0), \gamma(t)) = ct$ and $d(n, \gamma(t)) = ct + \delta_t(n)$ gives
the exact algebraic identity
$$\frac{(ct)^2 - (ct + \delta_t(n))^2}{2t} = -c\,\delta_t(n) - \frac{\delta_t(n)^2}{2t}.$$
Since $\delta_t(n) \to b_\gamma(n)$ is finite, the quadratic remainder
$\delta_t(n)^2/(2t)$ vanishes as $t \to \infty$ (`tendsto_sq_dist_quotient`).
Thus MIT's squared-distance functional equals $-c\,b_\gamma(n)$ identically—
capturing the exact same geometry while letting the reading edition work with
the standard 1-Lipschitz horofunction normalization.

## 3. Radial Rays in Hadamard Cones Recover the Polar Pairing

In a `MetricCone` (`P.M70436` L13–16), radial scaling $t \mapsto t\cdot x$
traces a geodesic ray of speed $\|x\|$ (`isGeodesicRay_smul`). Expanding the
squared distance via the cone law of cosines (`P.M10674` L23–32) and invoking
radial homogeneity of the Hadamard cone pairing $\langle n, t\cdot x\rangle =
t\langle n, x\rangle$ (`P.M10674` L70–73) cancels the leading $t^2\|x\|^2$ term:
$$\frac{d(0, t\cdot x)^2 - d(n, t\cdot x)^2}{2t} = \langle n, x\rangle - \frac{\|n\|^2}{2t} \xrightarrow{t\to\infty} \langle n, x\rangle.$$
By uniqueness of limits (`tendsto_radial_sq_dist_quotient`), the two evaluations
of the squared-distance quotient agree: $\|x\|\,b_{t\mapsto t\cdot x}(n) =
-\langle n, x\rangle$ (`coneNorm_mul_busemann_smul`), even at the vertex $x = 0$.
For $x \neq 0$, dividing by $\|x\| > 0$ yields $b_{t\mapsto t\cdot x}(n) =
-\langle n, x\rangle / \|x\|$ (`busemann_smul`).

## 4. From Orthogonal Polarity to Box-Sum Lower Bounds

General Hadamard cones lack additive inverses, so opposing directions must be
paired through the polar form rather than negation. `IsConeOrthogonal n n' z`
(`P.M70436` L30–31) encodes $\langle z, n\rangle + \langle z, n'\rangle = 0$
and is invariant under positive rescaling (`P.M10674` L46, L70–73). Feeding
this condition into `busemann_smul` converts algebraic polarity cancellation
into exact Busemann cancellation along any nonzero radial ray $t \mapsto t\cdot z$:
$b_{t\mapsto t\cdot z}(n) + b_{t\mapsto t\cdot z}(n') = 0$ (`busemann_add_eq_zero`).
Together, the ray functional (`P.M08252` L35–40) and orthogonal polarity
(`P.M70436` L30–31) supply additive $1$-Lipschitz lower bounds on metric displacements
while aligning opposite cone directions so those bounds telescope across box sums
without requiring an ambient linear structure.
