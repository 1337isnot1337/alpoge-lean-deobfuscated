# Width Shifts and the Preliminary Lift Estimate

The argument in `P.M29131` (lines 13–140) converts a single lift step on a narrow scale
interval into a projected lift `q` on a widened tent profile that simultaneously dominates
the rescaled step after dilation and satisfies the preliminary $9lt$ perturbation estimate.

## 1. Width-Shift Geometry and Pointwise Domination

Fix a scale $l \ge 0$, a dilation factor $\rho \ge 1$, and widths linked by $\eta = \eta' + 2/\rho$
(`P.M29131`, lines 13–26). Each width defines $I(\eta, l) = \bigl(l(1 - \eta/4),\, l(1 + \eta/2)\bigr)$
and an asymmetric tent profile
$$w_{\eta,l}(\mu) = \max\Bigl(0,\, \min\bigl(l(1 + \eta/2) - \mu,\; 2\mu - 2l(1 - \eta/4)\bigr)\Bigr),$$
with left slope $2$ and right slope $-1$. Shifting $\eta'$ to $\eta$ moves the upper endpoint
right by $l/\rho$ and the lower endpoint left by $l/(2\rho)$ (`P.M29131`, lines 20–21). The
left slope of $2$ exactly offsets the half-step $1/2$, so every $\mu \in I(\eta', l)$ stays at
height at least $l/\rho$ beneath both affine faces, giving $l \le \rho\, w_{\eta,l}(\mu)$
(`P.M29131`, lines 13–26).

Dilating the unit step on $I(\eta', l)$ by $l$ yields an $l$-lift with profile $l \cdot \mathbf{1}_{I(\eta',l)}$
(`P.M29131`, lines 47–56), where the assumed `Laws.project_lift` gives a lift $q$ at upper scale
$u(\eta, l) = \max(0, l(1+\eta/2))$ and profile $w_{\eta,l}$ (`P.M29131`, line 54). Since
$\eta \ge 0$ and $\rho \ge 1$ ensure $l \le u(\eta, l) \le \rho\, u(\eta, l)$ (`P.M29131`,
lines 62–66) and $l \cdot \mathbf{1}_{I(\eta',l)} \le \rho\, w_{\eta,l}$ pointwise everywhere
(`P.M29131`, lines 67–71), monotonicity and radial scaling of lifts establish domination of the
$l$-dilated step by $\rho \cdot q$ (`P.M29131`, lines 60–71).

The projection rule itself is an input for any open set supporting the
indicator lift. This argument uses it only for the shifted interval.

## 2. Shift Equivariance, Projective Extension, and Additive Splitting

The teaching file separates two arguments that use the same three samples.
First, the elementary move rule gives shift invariance along normalization
paths (`P.M29131`, lines 78–84). Second, extending three samples by
zero and restricting them back to their nodes preserves the samples
under the prime admissibility assumption.

For the additive splitting, take an admissible frame $(a,b)$ and
perturbations supported on a set $Z$ disjoint from
$\mathrm{span}(a)\cup\mathrm{span}(b)$. The box samples are supported
on this union (`P.M29131`, lines 111–114). In this abstraction,
`Laws.interpolate_box` **assumes** additivity for disjointly supported
triples. Since evaluation uses only three samples, that law applies
directly. The extension argument explains how the archive passes
between triples and projective labels.

Shift equivariance for both lifts simultaneously rewrites the projection identity at the finite
point $6$ as $\Pi_{\theta(\eta,l)}(U) = q(\mathrm{arg}(a,b,6)) \boxplus_2 u(\eta,l) \cdot B(b)$,
linking the profile's specific threshold $\theta(\eta,l)$ to $q$ (`P.M29131`, lines 98–103).

## 3. Regularity, Support, and the $9lt$ Budget

Frame independence and interpolation preserve regularity and support, supplying every hypothesis
of the projection loss inequality (`P.M29131`, lines 104–118):
$$\mathrm{loss}\bigl(U \boxplus_2 C,\, \Pi_{\theta(\eta,l)}(U),\, C\bigr) \le \bigl(\|U\| + \theta(\eta,l)\sqrt{H(\mathrm{span}(a,b))}\bigr)\|C\|.$$
From $m \le n$, $t \ge 0$, and $n \log p \le t^2$, every unit-bounded term has norm at most
$\sqrt{m \log p} \le t$ (`P.M29131`, lines 30–37), so each $l$-scaled box sample has norm at
most $2lt$ and three-point interpolation yields $\|U\| \le 6lt$ (`P.M29131`, lines 119–130).
Finally, $H(\mathrm{span}(a,b)) = 2m \log p \le 2t^2 \le (\tfrac{3}{2}t)^2$ paired with
$\theta(\eta,l) \le 2l$ contributes at most $3lt$ (`P.M29131`, lines 131–140), totaling $9lt\|C\|$.
