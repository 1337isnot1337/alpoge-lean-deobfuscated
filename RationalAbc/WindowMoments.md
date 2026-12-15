# Why the segment error is a difference of squares

The [single exchange](ProjectiveExchange.md) uses two equalities for
the interpolation of a pair of consecutive levels. Here we trace them
back to a geometric decomposition and prove the underlying integrals.
We also prove how a common base cancels when interpolation is
transported to an auxiliary cone. The transport and the description of the
residual interpolant by a finite family of profiles remain inputs.

## The scalar computation

Write $a=l(1-\eta/4)$, $b=l(1+\eta/2)$, $L=\log(b/a)$, $W=(a,b)$
and $\chi=1_W$. Assume $l>0$, $0<\eta<1/4$ and $W\subseteq[1,p)$.
The [inclusion](WindowMoments.lean#L37-L43) follows in particular
from the archived bounds $l\ge2$ and $2l\le p$. On $[1,p)$ use
[the measure](WindowMoments.lean#L24-L32) $d\nu=d\mu/\mu$ from
P.M13756 lines 21–22. Integration over the window gives

$$
\int\chi\,d\nu=L,\qquad
\int\mu\chi\,d\nu=b-a,\qquad
\int\mu^2\chi\,d\nu=(b^2-a^2)/2.
$$

[The proof](WindowMoments.lean#L45-L88) changes the density and
integrates the reciprocal, the constant function and the identity.
This follows P.M68397 lines 44–72. Hence the [energy of an affine
profile](WindowMoments.lean#L114-L139) is

$$
\int ((A+B\mu)\chi)^2\,d\nu
  = A^2L+2AB(b-a)+B^2(b^2-a^2)/2.
$$

This proves the scalar calculation inside P.M83176 lines 36–52. Using it for a distance also requires the profile isometry along a nonzero direction, validity of both profiles and identification of the measure with $\nu$.
For integrability it suffices that the window is bounded and that
$1/\mu\le1$ on the support of the measure.

## What the geometric input says

Let $k$ be the number of nodes and $0\le\alpha\le1$. The incoming
profile is $\gamma=a\alpha\chi$. The [two-coordinate
model](ProfilePlane.lean#L25-L43) has a point $F(u,v)$ for each pair
of profiles, with $F(0,0)=0$. For measurable profiles bounded on
$[1,p)$ it assumes that squared distances equal the sum of the two
squared $L^2(\nu)$ distances. This combines the two distance laws in
P.M08575 lines 106–112 and 117–122. We can derive this metric law
from the two pairing identities below.

For the input $x$ and interpolated value $h$ at a fixed point,
[HasProfileSplit](ProfilePlane.lean#L45-L58) assumes a common base
contribution $D_0$ and an auxiliary point $z$ satisfying

$$
\|x\|^2=D_0+\|F(\gamma,0)\|^2,\quad
\|h\|^2=k^2D_0+\|z\|^2,\quad
d(h,kx)=d(z,F(k\gamma,0)).
$$

These are the roles of P.M52519 lines 121–141. The archive gives
$D_0=2a^2jL$, but its value cancels. At each active frequency suppose
$2\mu\le k\gamma(\mu)$ and $\gamma(\mu)\le\mu$. Under those conditions
we also assume that $z$ has the [two outgoing profiles](ProfileSplit.lean#L54-L73)
of P.M68397 lines 159–175 and P.M47456 lines 87–91. They equal
$k\gamma(\mu)-\mu$ and $\mu$ on the active set and vanish off it.

## Why the calculation works

The [threshold](ProfileSplit.lean#L75-L102) $2e^L\le k\alpha$
ensures $2\mu\le 2b=2ae^L\le ka\alpha$ on $W$, while
$a\alpha\le a<\mu$. Thus $z=F((ka\alpha-\mu)\chi,\mu\chi)$.
Subtracting the scaled input in the two scalar coordinates gives
$(-\mu\chi,\mu\chi)$. The two equal energies each contribute
$(b^2-a^2)/2$. For the norm calculation, the first coordinate also
contributes the cross term $-2ka\alpha(b-a)$. Together these give
[the two equalities](ProfilePlane.lean#L60-L91)

$$
d(h,kx)^2=b^2-a^2,\qquad
\|h\|^2=k^2\|x\|^2-2ka\alpha(b-a)+(b^2-a^2).
$$

This is the calculation of P.M47456 lines 93–126. Its third conclusion,
a separate inequality for nearby segment parameters, is unused.
[SegmentGeometry](ProfilePlane.lean#L100-L117) asks for this split on
the actual data at each point. The archive moves to those data by
equivariance and reduction of the modulus in P.M69044 lines 52–74
and P.M26719 lines 139–149. That transport remains part of the input.

## Bringing back the supplied operators

The archive's [two requirements](ExternalLevels.lean#L43-L49)
couple the supplied family to our operators. They are $G_0=0$ and agreement of $G_{j+1}$ with single-row unit spikes on
uniform inputs. See P.M26719 line 23 and P.M99009 lines 104–106.
[Homogeneity at zero](ExternalLevels.lean#L51-L83) proves agreement at
index zero too. The two transformed rows are uniform separately, so
[the external pair identity](ExternalLevels.lean#L85-L94) and
[transfer of the segment laws](ExternalLevels.lean#L103-L115) use
agreement only where it is available.

The [resulting single exchange](ExternalLevels.lean#L117-L129) is
conditional on the supplied family and its geometric split, the
projective and level-system laws, the coordinate experiment and the
agreement of the fibre operations. Constructing those inputs remains
open in this reading.

## Why the energies add

For a fixed nonzero direction, let $D(u)$ denote its point at profile
$u$. [The pairing law](ProfileDirections.lean#L49-L55) is
$\langle D(u),D(v)\rangle=\int uv\,d\nu$ for measurable profiles bounded on
$[1,p)$. For two independent directions the second input is
$\langle D(u),E(v)\rangle=0$ for every such pair. These correspond to
P.M13756 lines 156–161, with the measure fixed as above.

* [Polarization](ProfileDirections.lean#L61-L75) gives the squared
  distance integral within a direction. Linearity of the integral then
  [identifies scaling and addition](ProfileDirections.lean#L79-L113).
  The archive has these operations separately in P.M13756 lines
  137–139 and 150–152.
* Adding a fixed point to both endpoints can shrink a distance in a
  metric cone. [Equality](Lifts/BoxTranslation.lean#L39-L51) holds
  if pairing with this point is additive on the endpoints. This makes
  the CAT(0) midpoint inequality sharp. The [flat triangle
  argument](Lifts/FlatTriangle.lean#L78-L129) then computes the distance
  between the midpoints on the two other sides. See P.M67763 lines
  22–30 and P.M16536 lines 39–83.
* The two directions are closed under box sums and have zero cross
  pairings. For the four points obtained from $u,u'$ and $v,v'$, both
  diagonals have squared length at most the sum of the two squared
  side lengths. Because translations along an orthogonal direction
  preserve distances, the sides and the line joining their midpoints
  satisfy [the reverse bound on the sum of both diagonals](Lifts/OrthogonalCones.lean#L62-L85).
  Thus [each diagonal attains the bound](Lifts/OrthogonalCones.lean#L123-L136).
  This is P.M39748 lines 39–53 and 82–93.

Consequently $F(u,v)=D(u)\boxplus E(v)$ [supplies the required
plane](ProfileDirections.lean#L115-L127). The existence of directions
with these pairing laws remains a geometric input.

## Moving a common base out of interpolation

Write $I(z)$ for interpolation at a fixed point, with labels $z_i$ at
a finite set of nodes. Write $\boxplus$ for the doubled midpoint.
A pair $n,n'$ is opposite if $n\boxplus n'=0$. Suppose that each
label satisfies
$\langle z_i,n\rangle+\langle z_i,n'\rangle=0$.
The archived filtration condition has exactly this meaning for
opposite pairs by P.M44585 lines 38–40 and P.M17602 lines 45–47.

Testing $I(z)$ against the two signs gives lower bounds by the sums
of the corresponding input pairings. Those sums add to zero, and the
two output pairings add to at most zero. Both [lower bounds are
equalities](InterpolationShift.lean#L31-L49). This also proves
the cancellation condition at the output.

Now let $w_i=z_i\boxplus a_i n$ with $a_i\ge0$, $A=\sum_i a_i$,
$x=I(z)$ and $y=I(w)$. Then

$$
\langle y,n\rangle=\langle x,n\rangle+A\|n\|^2.
$$

[Testing the shifted section](InterpolationShift.lean#L51-L71) at
the original optimizer gives the first inequality below. Translation
by $a_i n'$ [undoes](Lifts/OppositePoints.lean#L85-L96) each input
shift, so we can reverse the test to obtain the second.

$$
\langle x,y\rangle\ge\|x\|^2+A\langle x,n\rangle,\qquad
\langle x,y\rangle\ge\|y\|^2-A\langle y,n\rangle.
$$

Adding gives $d(x,y)^2\le A^2\|n\|^2$. Superadditivity gives
$\langle y,x\boxplus A n\rangle\ge\langle y,x\rangle+A\langle y,n\rangle$.
Expanding the square, we obtain
$d(y,x\boxplus A n)^2\le d(x,y)^2-A^2\|n\|^2\le0$.
Thus [the shift passes through interpolation](InterpolationShift.lean#L73-L109)
with the sum of its coefficients. This argument uses only the stated
interpolation laws. P.M23016 lines 35–63 proves the shift by integral
approximation and passage to a limit.

For the [two base directions](ProfileBase.lean#L28-L36), apply the
shift by $v$ first. The condition on $v$ preserves cancellation for
the pair $u,u'$, so the shift by $u$ is valid next. Both shifts
[preserve distance](ProfileBase.lean#L49-L70), and [interpolation
multiplies a common shift by the number of nodes](ProfileBase.lean#L98-L112).
These are P.M08575 lines 43–82.

[Removing the base](ProfileBase.lean#L119-L158) still needs the local
map $\varphi$ of P.M52519 lines 71–86, 112–141. It must preserve
the two relevant norms, scaling and the distance in question, and
carry the input and interpolation to the indicated auxiliary data.
The labels must pair to zero individually with $u$ and $v$, in
addition to cancellation for both opposite pairs. These facts give
the two squared-norm formulas with
$D_0=\|\theta(u\boxplus v)\|^2$ and the distance formula above.
No explicit value of $D_0$ is required. The residual interpolant
still has to equal the two outgoing profiles under the stated
threshold, as in P.M68397 lines 159–175.

## Reading the residual response one frequency at a time

Fix $k$ nodes, an evaluation direction $s$, and a second independent
direction $t$. For a frequency $\mu\in[1,p)$, normalize the input to
$\omega=\gamma(\mu)/\mu$. The polynomial extremal problem assigns a
nonnegative gain $\delta(\omega)$ and a map $\varphi_\omega$ of
directions. [ScalarResponse](ProfileResponse.lean#L77-L90) records
four laws from P.M34018 lines 58–87 and P.M06269 lines 20–27.
The final section derives them from the polynomial problem.
The first three control the gain, its variation, and what happens when
the selected direction changes. The fourth evaluates the extremal
problem when $2\le k\omega$ and $\omega\le1$.

The common part and the extra part in direction $u$ are respectively

$$
a(\mu)=\mu\,\frac{k\omega-\delta(\omega)}2,\qquad
b_u(\mu)=\mu\,\delta(\omega)\,1_{\varphi_\omega(s)=u}.
$$

The [Lipschitz estimates](ProfileResponse.lean#L104-L136) control
these profiles even where the selected direction changes. In that
case either one gain is zero or the sum of the gains is at most
$k|\omega-\omega'|$. This controls the jump in any one coordinate.
[Rescaling](ProfileResponse.lean#L48-L73) preserves measurability
and boundedness on the support. See P.M82173 lines 13–52 and 61–96.

At an active frequency the fourth law gives
$\delta(\omega)=k\omega-2$. If this number is positive then
$\varphi_\omega$ is the identity. If it is zero every extra term
vanishes, irrespective of the map. Thus
[the scalar calculation](ProfileResponse.lean#L137-L168) gives
$a(\mu)=\mu$, $a(\mu)+b_s(\mu)=k\gamma(\mu)-\mu$ and $b_u(\mu)=0$
for $u\ne s$. All components vanish when $\gamma(\mu)=0$.

The remaining geometric input is the [response field
representation](ProfileField.lean#L71-L79) from P.M98009 lines
143–145, with the common term written in the chosen directions
as in P.M47207 lines 93–100. Write $D_u$ for the point map in
direction $u$. The representation gives the residual interpolant as

$$
(D_s(a)\boxplus D_t(a))\boxplus
\mathop{\boxplus}_u D_u(b_u).
$$

Here the last sum is the ordered fold of P.M28661 line 28.
Profiles [agreeing on the support](ProfileField.lean#L27-L42)
give the same point. Only one extra term can survive, so [the
fold reduces to it](ProfileField.lean#L46-L65) without any global
associativity assumption. The orthogonal product law then
[combines the two contributions](ProfileField.lean#L81-L112) on
the $s$ axis. This proves the required residual formula of P.M68397
lines 159–175 under the stated representation and scalar laws.

## The polynomial calculation behind the active range

On the projective line over $\mathbf F_p$, write a quotient as $g/f$
using a coprime pair of polynomials. Its degree $D$ is the larger of
their degrees. At a finite node $v$, take the order $r$ of $g-vf$ at
$v$. At infinity, take $D-\deg f$. The [local score](ProjectiveScore.lean#L27-L49)
at integer weight $a$ is $\min(a,2r-a)$, with full score $a$ for an
identically zero equation. Sum the local scores over the $k$ nodes
and subtract $2D$. See P.M64412 lines 14–28.

Consider two pairs $(f,g)$ and $(f',g')$ with nonzero determinant
$H=fg'-f'g$. At a finite node use $H=f(g'-vf')-f'(g-vf)$.
Both local equations cannot vanish to order higher than the order
of $H$. The same argument at infinity uses the degree deficits.
One of the two local scores is therefore at most $2r_H-a$, where
$r_H$ is the order of $H$ in ambient degree $D+D'$, and the other
is at most $a$. [Summing](ScoreSeparation.lean#L25-L93) and using
[the degree bound](ProjectiveScoreBounds.lean#L48-L68) gives

$$
\operatorname{score}(f,g)+\operatorname{score}(f',g')\le0.
$$

A zero determinant between coprime pairs means they differ by
a nonzero constant and [give the same map](ScoreSeparation.lean#L95-L123).
This recovers P.M60514 lines 39–49 by a different argument. The
archive first constructs a basis satisfying order constraints.
The direct inequality holds for arbitrary weights and pairs with
nonzero determinant. For a fixed pair, [changing the weights](ScoreSeparation.lean#L125-L138)
changes the score by at most the sum of the absolute changes.

Set $q=p^e$ and $a_e=2\lfloor q\omega/2\rfloor$. The pair
$(1,X^q)$ [induces the identity map](FrobeniusScore.lean#L30-L57).
Indeed $X^q-v=(X-v)^q$ over $\mathbf F_p$, so each finite order is
$q$, as is the order at infinity. Its score is
$k\min(a_e,2q-a_e)-2q$. As $0\le q\omega-a_e<2$, the
[normalized score converges](FrobeniusScore.lean#L59-L108) to
$k\min(\omega,2-\omega)-2$. This is the witness calculation in
P.M90542 lines 136–155 and P.M21198 lines 14–48, 65–75.
For $\omega\le1$ and $k\omega>2$ the witness eventually earns
positive score. The separation inequality forces every maximizing
pair to give the identity map.

## Why a best score exists and its direction stabilizes

A positive score is decisive, but even weights give more. Suppose
the prescribed orders at distinct nodes are $2n_v$ and put
$S=\sum_v n_v$. The archive constructs two independent polynomial
pairs with degree bounds $S-G$ and $S+G$ for some $0\le G\le S$.

To see the construction, start with $(1,0)$ and $(0,1)$ at degree
zero. Raise a single order by one. The two pairs are kept in order
of increasing ambient degree.

* If the first pair already meets the new requirement, multiply the
  second pair by the node factor and raise its ambient degree by one.
  At infinity [the factor is one](LocalOrders.lean#L30-L40), so
  increasing the ambient degree supplies the missing order.
* Otherwise [pad the first pair](OrderBasis.lean#L144-L164) to the
  degree of the second, preserving its local expansion at that node.
  Subtract a scalar multiple from the second pair to cancel its first
  possible nonzero coefficient there. Multiply the original first pair
  by the node factor and raise its degree bound by one.

Each step increases the sum of degrees by exactly one and preserves
independence. The determinant has all the prescribed zeros. Factoring
them out [uses up the entire degree budget](LocalOrders.lean#L242-L255),
so only a nonzero constant remains. [Normalize it to one](OrderBasis.lean#L210-L220).
This is P.M80790 lines 157–224 and P.M15191 lines 118–186.

For a coprime quotient $g/f$, count its degree plus each missing
order of agreement. A common multiplier of $f$ and $g$ can make up
the shortfalls, and must pay for each one. This [least possible
degree](OrderCost.lean#L91-L118) is the cost $C$, and the score is
$2S-2C$. A quotient represented by the first basis pair has cost
$S-G$. Any different quotient makes a nonzero determinant with the
first pair, forcing cost at least $S+G$. So the [best score](ScoreBasis.lean#L26-L78)
is $2G$ and every other quotient scores at most $-2G$. This includes
$G=0$. See P.M21141 lines 37–95 and P.M01257 lines 15–59.

For arbitrary real weights $\omega_v\ge0$, scale by $p^e$ and round
down to even weights $a_{e,v}$. Let $M_e$ be the maximum score.
[Frobenius expansion](ScoreExpansion.lean#L197-L230) multiplies the
score and the weights by $p$, preserving optimality. In the zero-score
case, expand both basis pairs to preserve the equal-degree certificate.
Expanding from scale $e$ to scale $e+j$ allows the two maxima to be
[compared at one scale](ScoreLimit.lean#L81-L93). Thus

$$
\left|\frac{M_{e+j}}{p^{e+j}}-\frac{M_e}{p^e}\right|
 \le \sum_v \left|\frac{a_{e+j,v}}{p^{e+j}}-\frac{a_{e,v}}{p^e}\right|
 \le \frac{2k}{p^e}.
$$

Each of the two normalized weights lies in the same interval
$[\omega_v-2/p^e,\omega_v]$. Hence the maxima after normalization
are Cauchy with a nonnegative limit. For a positive limit, fix one
scale at which a winning score after normalization exceeds the sum
of the rounding errors. Expand that winning pair to later scales.
Its normalized score stays positive eventually, so all late winners
[give the same map](ScoreLimit.lean#L175-L203). At limit zero the
selection theorem imposes no such requirement. This proves P.M60514
lines 171–204, P.M54024 lines 49–74 and 129–177, and P.M34018 lines 15–37.

With two weight vectors and distinct selected maps, positive gains
ensure that both maps have stabilized. Compare the two pairs at the
second weight vector. Their scores sum to at most zero there. Changing
back the weights on the first pair costs at most the total absolute
weight change. Passing to the limit gives [the switch bound](ScoreSelection.lean#L85-L106)
of P.M34018 lines 61–78.

Now take all weights equal to $\omega$. The positive Frobenius score
calculated above gives the exact gain $k\omega-2$ when $2<k\omega$
and $\omega\le1$. [Continuity](NodeResponse.lean#L55-L97) covers the
boundary for $k>2$. For $k=2$ the interval reduces to one point,
and the two-node degree bound gives gain zero directly. These are
P.M21198 lines 65–116. The [resulting scalar response](NodeResponse.lean#L99-L113)
proves all four laws for these nodes, including P.M06269 lines 20–27.
Identifying the geometric residual with the response field still
requires the representation described above.
