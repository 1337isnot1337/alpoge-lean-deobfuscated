# Why the segment error is a difference of squares

The [single exchange](ProjectiveExchange.md) uses two equalities for
the interpolation of a pair of consecutive levels. Here we trace them
back to a geometric decomposition and prove the underlying integrals.
The geometric decomposition itself remains an input.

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
P.M08575 lines 106–112 and 117–122.

For the input $x$ and interpolated value $h$ at a fixed point,
[HasProfileSplit](ProfilePlane.lean#L45-L58) assumes a common base
contribution $D$ and an auxiliary point $z$ satisfying

$$
\|x\|^2=D+\|F(\gamma,0)\|^2,\quad
\|h\|^2=k^2D+\|z\|^2,\quad
d(h,kx)=d(z,F(k\gamma,0)).
$$

These are the roles of P.M52519 lines 121–141. The archive gives
$D=2a^2jL$, but its value cancels. At each active frequency suppose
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
