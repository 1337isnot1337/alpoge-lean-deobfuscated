# Why the segment error is a difference of squares

The [single exchange](ProjectiveExchange.md) uses two equalities for
the interpolation of a pair of consecutive levels. Here we trace them
back to a geometric decomposition and prove the underlying integrals.
We also prove how a common base cancels when interpolation is
transported to an auxiliary cone. The residual decomposition and
transport remain inputs.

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
