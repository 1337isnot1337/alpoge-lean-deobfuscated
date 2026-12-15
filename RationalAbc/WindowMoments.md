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

## A route through single indicators

[The centered argument](IndicatorShift.lean#L52-L103) reaches the same
two-profile conclusion without assuming a representation for arbitrary
profiles. It still needs geometry on a single measurable slice $I$.
Write $\chi(\mu)=\max(\mu,0)\mathbf1_I(\mu)$ and $P_v=D_v(\chi)$.
Distinct directions must give orthogonal profile cones. The
[common-axis input](IndicatorFrame.lean#L28-L42) says that $P_v\boxplus P_w$
is the same point $V$ for $v\ne w$, and supplies an opposite $V'$.
The pairings of each profile point against $V$ and $V'$ must sum to
zero, as in P.M47207 lines 76–101.

[The dual construction](DualSlice.lean#L25-L39) gives another way
to supply this frame. Write $H_v$ for the hyperplane point. Across
different indices, $P_v$ and $H_w$ are opposite. At matching indices
they pair to zero. It is enough to have the axis and its inverse
decomposed using one companion for each index, as in P.M37070
lines 293–302. Cancellation gives [both translations](DualSlice.lean#L84-L110)
of the midpoint $\tfrac12(P_v\boxplus H_v)$. Distinct midpoints
are opposite, so their sum disappears when two translated points are
added. Thus [every pair gives the same axis](DualSlice.lean#L129-L153).
The translated center below is exactly this midpoint.

Set $L_v=P_v\boxplus\tfrac12V'$. Translation along this pair is
reversible. Thus $P_v=L_v\boxplus\tfrac12V$, and distinct $L_v,L_w$
[are opposite](IndicatorFrame.lean#L59-L78). If $\beta$ vanishes on $I$,
$D_v(\beta)$ pairs to zero with every $P_w$. To see that it also
[pairs to zero with $V$](IndicatorFrame.lean#L80-L105), decompose $V$
using $v$ and a second direction, then apply the orthogonal product
formula in those two cones. This avoids assuming that the pairing
distributes over arbitrary box sums. Cancellation gives the same
vanishing against $V'$ and hence every $L_w$.

Two geometric inputs [remain explicit](IndicatorShift.lean#L31-L50).
Interpolation on $0,1,\infty$ must recover the centered family.
On the chosen $k$ nodes, adding $\omega L_v$ to background data
orthogonal to all $L_w$ must add the selected gain times the selected
centered point to the output. These specialize P.M47207 lines 152–164
and P.M35418 lines 46–51. They concern interpolation in the cone.
The scalar score alone supplies neither input.

Each node also contributes $\omega V/2$. The [shift law](InterpolationShift.lean#L73-L81)
brings their sum outside the interpolation. With gain $g$, return
$gV/2$ to the selected point. The common coefficient is now
$(k\omega-g)/2=1$ in the active range. The selected point is $P_s$
whenever $g>0$. Thus a new slice adds $(1+g)\chi$ to the first
profile and $\chi$ to the second, exactly [the indicator step](IndicatorInterpolation.lean#L41-L86)
for the desired split.

For a general profile on $[1,p)$, [round the nonzero ratios up](ActiveApproximation.lean#L56-L110)
to multiples of $\delta$ capped at one. This variant of P.M98009
lines 78–140 keeps each ratio in the active range and preserves its
support. There are only finitely many distinct ratios. Add their
disjoint slices successively. The input changes by at most $p\delta$,
the first output profile by at most $kp\delta$, and the second stays
unchanged on the support of the measure. [Continuity at the nodes](InterpolationContinuity.lean#L43-L65)
and the [squared-integral estimate](ProfileContinuity.lean#L27-L53)
let us pass to the limit. This recovers the active conclusion of
P.M68397 lines 159–175 under the stated geometric hypotheses.

## Passing from approximating families to a centered one

The [transfer law](InterpolationTransfer.lean#L33-L51) allows a
different weight at each prime-field node. Adding the family of
directions $L$ with weights $\omega$ to a compatible background adds
a single direction at the output, with coefficient given by the
limiting polynomial score. The other part of the law says that
pairings of a background with any two distinct directions cancel.

Suppose the law holds for $L'$ and all of its prime-field directions
are within $\varepsilon$ of those of $L$. At node $v$, changing the
direction moves the input by at most $\omega(v)\varepsilon$.
The sharp interpolation bound sums these errors. Changing the selected
output direction costs at most $g\varepsilon$, where $g$ is the gain.
Thus the [total error](InterpolationTransfer.lean#L53-L88) is bounded
by $(\sum_{v\in N}\omega(v)+g)\varepsilon$. The cancellation
error is at most $2\|y\|\varepsilon$ for background $y$. Both bounds
give exact identities if available for every positive $\varepsilon$.

The [Frobenius step](InterpolationTransfer.lean#L120-L147) rescales
the family by $p^{-j}$ by rescaling the weights. A change of the
selected map at zero gain has no effect. P.M35418 lines 19–36 use
[approximants](CenteredLimit.lean#L30-L44) with errors bounded by
$3\sqrt{\operatorname{val}(\top)}/(2p^j)$. The archive then passes
through a larger lattice. An embedding preserving value, top and
meets induces an isometry of the filtration cones. If interpolation
commutes with this map, [the error estimate descends](InterpolationTransfer.lean#L90-L114).
The extension may vary with $\varepsilon$.

For the [specialization to a common weight](CenteredLimit.lean#L66-L100),
the background must cancel on every step against the three pairs
from $0,1,\infty$. For opposite directions this follows from
cancellation of their two pairings, so vanishing of each pairing
suffices. The remaining geometric inputs are the approximating families
with their finite interpolation laws, their compatible backgrounds,
and the extensions and commutation law used to remove the atomless
hypothesis. P.M35418 lines 38–51 make the latter reduction for total
value one.

The factor three in the approximation bound has a concrete source.
At a reference node, the approximant samples the original filtration
at $\lceil a-1/2\rceil/Q$ with $Q=p^j$. After rescaling, each level
moves by at most $1/(2Q)$. Comparing the two filtrations by translations
gives [distance at most $\sqrt{\operatorname{val}(\top)}/(2Q)$](TripleApproximation.lean#L28-L45).
For three nodes at weight one, the active gain is $3-2=1$ and the
selected map is the identity. Taking background zero thus [recovers
the entire approximating family](TripleApproximation.lean#L51-L67)
from those nodes. The original family has the same recovery property
by hypothesis. Applying the sharp distance bound on the three inputs
[adds their errors](TripleApproximation.lean#L69-L93), exactly as in
P.M93192 lines 109–128. Constructing the flags that provide the sampled
steps in P.M93192 lines 39–68 remains a geometric input.

## Recovering the formula from small quotients

In P.M34042 lines 33–77 the directions may be unbounded. The
[limit argument](LocalEstimate/QuotientTransfer.lean#L100-L127) needs the
formula for the projected inputs on a sequence of quotients by $O_n$
with $\operatorname{val}(O_n)\to0$. The ambient filtrations do not have
to converge to one another. The quantities being compared are real
distances, even though their underlying spaces vary with $n$.

Write $q_O$ for restriction to the interval $[O,\top]$, taking each
step $S$ to $S\vee O$, and $J_O$ for interpolation there. The
[order input](LocalEstimate/QuotientInterpolation.lean#L97-L103) is
$q_O(Jz)\le J_O(q_Oz)$ at every level. To see how close these are,
suppose the input levels are bounded by $R\ge0$ and $k$ nodes occur.
Order preservation and [interpolation of constants](LocalEstimate/QuotientInterpolation.lean#L60-L85)
give a bound $kR$ on the output levels. Their squared distance is at
most $2kR$ times their first moment gap. [First moments add](LocalEstimate/QuotientInterpolation.lean#L38-L45),
and projection subtracts exactly the pairing with the indicator of $O$.
By Cauchy–Schwarz that pairing has absolute value at most
$\sqrt{\operatorname{val}(O)}$ times the norm of its other argument.
This gives the [explicit estimate](LocalEstimate/QuotientInterpolation.lean#L105-L130)
from P.M34577 lines 77–96,

$$
d(q_O(Jz),J_O(q_Oz))^2
\le 4kR\left(\sum_v\|z_v\|\right)\sqrt{\operatorname{val}(O)}.
$$

For unbounded data, [truncate first](LocalEstimate/QuotientInterpolation.lean#L143-L176)
so the sum of the tails is below $\varepsilon/4$. Each route through
the diagram incurs this cost once, by the four-point estimate and
contraction of $q_O$. Choosing $O$ small enough makes the bounded
comparison cost at most $\varepsilon/2$. This is P.M83911 lines 27–48.

Now take the interpolation formula in a quotient. Count five errors
when comparing the original two sides.

1. Restriction can [decrease their distance](LocalEstimate/QuotientMetric.lean#L108-L130).
2. Interpolation of the total input need only commute approximately with restriction.
3. At each node, restriction can [change the doubled midpoint](LocalEstimate/QuotientTransfer.lean#L42-L52).
4. The background interpolation introduces a second commutation error.
5. There is one more doubled midpoint at the output.

All five tend to zero. The [resulting transfer law](LocalEstimate/QuotientTransfer.lean#L131-L157)
also recovers cancellation by polarizing the limiting distances. It
assumes order and probe estimates on the original and quotient
operators, one-sided compatibility, and transfer on the projected
families for arbitrarily small $O$. The archive obtains those
families by constructing bounded models in P.M34042 lines 18–23
and 38–47. Their construction remains separate. Here the operator
on a quotient acts directly on the interval of lattice elements.

## Where the two order comparisons come from

The [finite matrix calculation](LocalEstimate/JetSteps.lean#L28-L86)
uses the same radius $R=fq^f$ at all nodes. Write $D=|N|R$ for the
sum of the radii. To read the output at the unscaled level $a$, set
$e=\max(0,D-\lceil a\rceil+1)$.

* At each node, coefficient $j$ must lie in the input step at $R-j$.
  Apply the matrix changing homogeneous coordinates at that node and
  intersect the resulting coefficient spaces over the nodes.
* Start in dimension $\min(e,2D+1)$ and take the sum of the permitted
  monomial shifts into dimension $e+2D$. Pull back along multiplication
  by the product of the node forms, each raised to $2R$.
* Evaluate the resulting $e$ coefficients at the homogeneous
  representative of the desired output point.

Why keep every coefficient? P.M91655 lines 28–29 define the constraint
using all $j$ in the current dimension. For the rounded inputs,
[the tail is unrestricted](LocalEstimate/JetSteps.lean#L106-L114).
Indeed $j\ge 2R$ gives $R-j\le -R$, where even equality gives the
whole space. P.M49581 lines 28–30 use this to prove an alternative
description via truncation after the inverse coordinate change.

Why can we evaluate at a node? P.M67832 line 38 uses
`D.v565840.v892529`. P.M07097 line 30 and P.M49581 line 285 express
its step by the denominator construction in P.M91655 lines 30–35.
The query vector need only be
[nonzero](LocalEstimate/JetSteps.lean#L101-L104), as both $(a,1)$ and
$(1,0)$ are. The simpler `D.v892529` of P.M49581 line 128 returns zero
at a node. P.M07097 lines 33–34 identify the two away from the nodes.

For a quotient by $O$, work with preimages in
the original module. Every matrix image must then include the kernel
in each output coordinate. The [matrix image formula](LocalEstimate/TraceInterval.lean#L36-L41)
proves this correction. With $O=\bot$ the correction disappears.

The [finite comparison](LocalEstimate/JetSteps.lean#L88-L99) uses
monotonicity of matrix images, preimages, joins and meets. It applies
both to ordered inputs in the same space and to an input compared
with its projection. [Truncation and rounding preserve that order](LocalEstimate/JetLimits.lean#L29-L47).
The passage in P.M34577 lines 25–42 then uses [closure under limits](LocalEstimate/JetLimits.lean#L69-L109).

The [combined reduction](LocalEstimate/JetLimits.lean#L111-L124) needs
the actual convergence of these finite stages in the ambient space
and the quotient spaces. The [limit hypothesis](LocalEstimate/JetLimits.lean#L49-L61)
keeps the original node indexing and applies the stage map to the
nodes and query point. The archive reindexes by the image under the
inverse Frobenius map in P.M67832 lines 35–38. At a requested
level $a$ of the rescaled filtration the output is read at level
$aq^f$, matching the input scaling. The comparison needs only a
common stage map. Identifying the reindexed models and proving
convergence for that map remain separate tasks.

One can supply the stages in the actual subquotient module. The
[lift of the finite output](LocalEstimate/JetTrace.lean#L85-L91) agrees
with the matrix calculation above at every level. The proof uses
the adjunction between trace and lift for the interval $[O,\top]$.
The lift of a matrix preimage uses the one-coordinate instance of
the calculation in P.M24813 lines 54–55. Intersections lift unchanged.
For joins, add the kernel to the join of the lifted subspaces, a
formula that also handles the empty join.

The [filtration isometry](LocalEstimate/JetTransport.lean#L28-L41)
comes from the valuation-preserving interval isomorphism of P.M21307
lines 51–69. It transports both the finite-stage limit and the fibre
identity. Hence [the native version](LocalEstimate/JetTransport.lean#L149-L171)
takes each operator on its own module, with identical finite-stage
requirements upstairs and downstairs. The [two transport lemmas](LocalEstimate/JetTransport.lean#L110-L144)
justify that change of inputs. These are additional arguments in this
reading. Both versions assume jet limits and four-point probes for
the ambient model and **every** quotient (`down` and `four'`). Only
the projected transfer law (`small`) is required along a family of
quotients with arbitrarily small kernel value.

## Why the critical weight is enough

There is a second route to the active split. It uses the same
common-axis data and three-node normalization. For $k\ge3$, the
[remaining centered identity](CriticalProfile.lean#L29-L33) is just
vanishing at weight $2/k$, with zero background. The [specialization](CriticalProfile.lean#L112-L135)
of the centered formula takes the constant weight $2/k$. For $k\ge2$
the active law of P.M06269 lines 20–27 gives zero gain. Thus the
selected direction drops out and the zero background interpolates
to zero. Supplying the formula itself still requires the geometric
construction. P.M35418 lines 15–20 and 37–51 work over an algebraically
closed field of characteristic $p$, with total mass one for the last
approximation. The proof below uses two
additional inputs, the probe difference inequality from P.M77331
lines 33–35 and the opposite-point case of the two-node formula
from P.M12300 lines 76–79. The following argument is an alternative
derivation of P.M68397 lines 159–175 for this model.

First treat profiles assembled from finitely many disjoint slices.
Write $\chi$ for the identity function on the support of $\gamma$
and zero elsewhere. Put $g=k\gamma-2\chi$. Let $z$ be the interpolated
point at $s$ and $V=D_s(\chi)\boxplus D_t(\chi)$. The claimed point
is $V\boxplus x$, where $x=D_s(g)$.

* Compare $\gamma$ to $(2/k)\chi$. By the [shift law at the threshold](CriticalProfile.lean#L35-L52)
  the latter interpolates to $V$. At each node the distance between
  the two inputs equals $\|x\|/k$. The [sharp interpolation estimate](SharpProbe.lean#L24-L53)
  comes from subtracting the two supporting inequalities and using
  the probe difference bound. It gives $\operatorname{dist}(z,V)\le\|x\|$.
* For one slice $\chi_i$ of weight $\omega_i$, let $P=D_s(\chi_i)$.
  The [three-node section](SliceProbe.lean#L32-L69) for this slice has
  squared norm $\|P\|^2/2$. At a node of the triple remove the other
  two opposite inputs, whose interpolant vanishes. Away from the
  triple use the off-node inequality. Either way the probe attains
  its norm bound there. The probe distance bound then controls
  scaling down to $\omega_i\le1$. The remaining slices pair to
  zero with the centered points. [Testing](SliceProbe.lean#L71-L118)
  and returning the common component gives
  $\langle z,P\rangle\ge(k\omega_i-1)\|P\|^2$.
* Multiply these inequalities by $k\omega_i-2$ and [combine them](ActiveTests.lean#L73-L131).
  The lower bound becomes $\langle z,x\rangle\ge\langle V\boxplus x,x\rangle$.
  The pairing with a box sum is at least the sum of the pairings,
  which is the required direction. Expanding squared distances now
  gives $\operatorname{dist}(z,V\boxplus x)^2\le0$, [identifying the point](CriticalProfile.lean#L74-L109).

[The conclusion](ThresholdSplit.lean#L44-L101) passes to arbitrary active
profiles using the same rounding argument. For $k<2$ the active condition
forces the profile to vanish on the support. For $k=2$ the pair
formula already gives the required vanishing.

To feed this result into the pair estimate, add back the two common
directions with [the base calculation](ProfileBase.lean#L125-L158).
The [transport step](ThresholdBase.lean#L26-L35) uses just two
norms and one distance. They determine the polar pairing, hence
the distance from the output to $k$ times the input. The [combined
statement](ThresholdBase.lean#L44-L70) supplies the profile model
used for the first two conclusions of P.M47456 lines 93–99. Constructing
the auxiliary data and matching those three metric quantities in
the original cone are separate geometric requirements.

## How finite sections give the two estimates

The preceding argument uses a four-point estimate for probes and the
two-node formula for opposite inputs. Each can be reduced to a statement
about finite stages.

At length $q$, take $q$ shifted copies of a fibre input and the
$q$-coordinate filtration of a section. The first operation multiplies
distance by $\sqrt q$ (P.M17947 lines 74–76). For the second, squared
norms are at most $q$ times their original values and pairings are at
least $q$ times their original values. Polarization bounds its distance
factor by $\sqrt q$ too. In the [four-point inequality](FourPointLimit.lean#L58-L91)
for the cone pairing these factors give $q$. Divide by $q$ and take
the limit of differences of pairings, then cancel the common positive
stage scale. See P.M74142 lines 31–35, P.M74262 lines 34–44 and
66–74, and P.M67200 lines 83–91 and 117–122. The result extends to
[arbitrary pairs of sections](FourPointLimit.lean#L30-L56) by approximating
both sections at the same stage. The representation maps, bounds,
convergence, joint density and continuity estimate in the section
variable are inputs here.

For two nodes, let $x_0,x_1$ be integer-step filtrations and $y$ the
output of the finite construction. The product test says that the
intersection of the two input steps is contained in the output step
at the sum of their levels. It suffices to have this at offsets
$R_i-j_i$, with $j_i$ natural. [Round each level up](PairLimit.lean#L28-L55)
to the next integer. The input steps do not change and the output step
can only decrease. A level above the cutoff makes the intersection
bottom. This is the reduction in P.M88110 lines 69–98.

The step inclusions put $x_0\boxplus x_1$ below $y$. The first moment
of $y$ is bounded above by the sum of the input first moments. Since
the first moment increases strictly under strict order, [the two
filtrations agree](PairLimit.lean#L57-L72). The archive obtains the
moment identity from Hermite dimension counting in P.M07097 lines
46–55. The [limit argument](PairLimit.lean#L74-L93) uses the same
scale for the two inputs and the output. Continuity of $\boxplus$
gives the full [two-node formula](PairLimit.lean#L95-L125), hence
vanishing for opposite inputs. See P.M67548 lines 84–87 and P.M12300
lines 76–79. The finite product test, first moment bound and existence
of convergent stages remain explicit assumptions of this reduction.

For the actual [approximation sequence](PairApproximation.lean#L28-L75)
of P.M02811, take $q>1$, multiply each input by $q^f$, truncate at
$fq^f$, round to integer levels and divide by $q^f$. The distance
to the original input is at most the distance to its truncation at
$f$ plus $\sqrt{\operatorname{val}(\top)}/q^f$. Both terms tend to
zero. The [two-node outputs](PairApproximation.lean#L80-L109) therefore
converge too, as soon as the integer product and moment bounds hold
and the interpolant is defined by the limit of those stages.

The [finite first moment](IntegralMoment.lean#L23-L81) comes from
integrating one step per unit interval. With radius $R$ there are
$R$ nonpositive intervals contributing the subtraction of
$\operatorname{val}(\top)$. If $d_j$ denotes the dimension of the
space of sections at length $j$, the step at level $R-j$ contributes
$d_{j+1}-d_j$. The [sum telescopes](IntegralMoment.lean#L83-L101)
to $d_{2R}$ since $d_0=0$. The Hermite count at that length adds
the first moments of the inputs plus the same correction, because
their radii sum to $R$. This proves the moment equality from the
dimension increments and count of P.M07097 lines 46–55.

## Recovering the weighted formula from even integer weights

The finite hypothesis is [the integral formula](LocalEstimate/EvenTransfer.lean#L103-L114)
of P.M14438 lines 60–66. Assume it for every maximizing coprime pair.
Use the same projective nodes to approximate a family of real weights
$\omega$ by the even integers $2\lfloor p^j\omega/2\rfloor$. Their
[rounding error](LocalEstimate/EvenTransfer.lean#L51-L58) before
dividing back is at most two. For each $j$, choose one sufficiently
large cutoff for all the background filtrations on this finite set of
nodes. [Clipping and rounding](LocalEstimate/EvenTransfer.lean#L36-L49)
keeps each background step admissible if both extreme elements are
admissible.

The [combined error](LocalEstimate/EvenTransfer.lean#L125-L156) at
this scale is at most
$$
 |C|\big(2r+2(1+\sqrt{\operatorname{val}(\top)})\big).
$$
Here $r$ is the common norm of the selected directions. The weight
error costs $2r$ per node. Each background is rounded twice in the
comparison, once inside each interpolation. The four-point probe
bounds each output error by the sum over the nodes.

After division by $p^j$ this bound tends to zero. A positive limiting
gain gives eventual stability of the selected map. For zero gain the
[scaled direction tends to zero](LocalEstimate/EvenTransfer.lean#L60-L88)
whether or not that map stabilizes. This proves the
[fibre equality](LocalEstimate/EvenTransfer.lean#L158-L178) of
P.M04596 lines 106–121 assuming prime-power scaling. The cancellation
clause still requires orthogonality.

## Why prime powers commute with interpolation here

When both the input nodes and the query come from the prime field,
[inverse Frobenius fixes them](LocalEstimate/PrimeScaling.lean#L118-L137).
Consequently all the [evaluation and coefficient matrices](LocalEstimate/PrimeScaling.lean#L43-L54)
agree with those for the identity coordinate change. Assume the
[integral formula](LocalEstimate/PrimeScaling.lean#L33-L39) of
P.M12300 lines 33–35 and the jet limits. They give a
[convergent sequence](LocalEstimate/PrimeScaling.lean#L61-L75) for
the interpolation $J$ on this fixed set of nodes. Write $z_f$ for
the clipped, rounded version of $p^fz$. Then
$p^{-f} J(z_f)$ converges to $J(z)$.

Compare the stages for $w=p^j z$ at $f$ and for $z$ at $f+j$.
The normalized inputs $p^{-f} w_f$ and $p^{-f} z_{f+j}$ both tend
to $w$. The four-point estimate bounds the distance between the
two outputs normalized by $p^{-f}$ by the sum of those input
distances. Hence $J(w)=p^j J(z)$. This
[proof by comparison](LocalEstimate/PrimeScaling.lean#L79-L112)
recovers exactly the specialization used in P.M04596 lines 85–87.
The full coordinate covariance of P.M12300 lines 85–90 lies outside
this argument.

## The remaining finite geometry

The input to the even-weight argument was a formula for **any**
maximizer. The geometry in P.M96181 lines 65–75 only treats a
primitive representative of the first column of a gap basis. Here
is how the two statements meet.

1. [Move the chart](ScoreCharts.lean#L70-L102) so every prime-field
   input and query, including infinity, has a finite coordinate. The
   mapped basis bounds every competing score in the larger field.
   The new pair has the old score and gives the transported map.
2. The doubled directions are assumed integral. [Integer scaling and
   doubled midpoints](LocalEstimate/IntegralClosure.lean#L37-L90)
   keep integer steps, so we may choose [one radius](LocalEstimate/IntegralClosure.lean#L92-L99)
   for each of the original and weighted lists separately. Using the
   integral formula and projective covariance, [read the outputs](LocalEstimate/GapFibre.lean#L96-L122)
   in the finite chart.
3. If the maximizing pair represents the first column, the score is
   $2G$, where $G$ is the degree gap parameter. Otherwise its score
   is at most $-2G$, but a primitive representative of that column
   scores $2G$. [Maximality forces $G=0$](LocalEstimate/GapFibre.lean#L45-L66).
   The direction term drops out, so a tie needs no canonical choice.
   [This proves the even-weight formula](LocalEstimate/GapFibre.lean#L126-L164)
   given the finite split.

To prove that split, it suffices to supply the [odd integer shifts](LocalEstimate/GapResolution.lean#L48-L59)
and show that the directions have zero first moment. For each finite
test and primitive representative, write the identity as a finite sum
of endomorphisms $T_i$ in the coordinates at the query. Set
$\delta_i=G(2i+1)$. The term $T_i$ must kill the directional step
above $\delta_i$ and take the background step at integer $c$ into
the weighted output step at $c+\delta_i$.

For real cutoffs $a,b$, either $a>\delta_i$ and the term vanishes,
or $\lceil b\rceil+\delta_i\ge a+b$. [Summing the images](LocalEstimate/GapResolution.lean#L61-L79)
gives the step inclusion. [Equality of first moments](LocalEstimate/GapResolution.lean#L81-L116)
then gives the reverse inequality.

### Producing the odd shifts from an action

The [block identities](LocalEstimate/WeightAction.lean#L27-L50) come
from P.M33961. The diagonal matrix with entries $t^{-1},t$ acts on
weight $i$ by $t^{-2i-1}$. The two elementary shears have opposite
triangular patterns. Each [admissible background](LocalEstimate/WeightAction.lean#L66-L95)
is stable under the whole action. An upper triangular change of
basis fixes each upper weight space. This explains why a transported
[direction depends only on the first column line](LocalEstimate/WeightAction.lean#L126-L150).

1. Enumerate the finite nodes. Divide both columns of the interpolation
   basis by $Q=\prod_v(X-b_v)^{n_v}$. Their determinant was $Q^2$,
   so the [rational frame](LocalEstimate/RationalFrame.lean#L101-L132)
   has determinant one. At the query, even if this frame has a pole,
   [Bézout gives a polynomial frame](LocalEstimate/RationalFrame.lean#L141-L156)
   with prescribed primitive first column. Write $u$ for the action
   of its value there.
2. Use $T_i=uP_i u^{-1}$ for the weight projections $P_i$. Their
   [finite sum is one](LocalEstimate/OddProjections.lean#L30-L41).
   Transporting the half-integral weight $i+1/2$ and scaling by $2G$
   gives the [cutoff](LocalEstimate/OddProjections.lean#L53-L70)
   $G(2i+1)$, also when $G=0$.
3. [Stability of the jet](LocalEstimate/JetStability.lean#L40-L58)
   allows us to apply $u^{-1}$ to the input. The remaining
   [projected transfer](LocalEstimate/FrameTransfer.lean#L30-L49)
   must show that $uP_i$ shifts each resulting integer level by
   $G(2i+1)$. This is the rational-section argument of P.M96181
   lines 26–37, treated below.

[The assembly](LocalEstimate/WeightAction.lean#L152-L164) also assumes
the action data, finite support, the step formula for the directions,
their zero first moments and identification of integral interpolation
with the jet output. It concludes the affine gap law for backgrounds
admissible for this action.

### Transporting a projected section

The [local lattice](LocalEstimate/RationalSections.lean#L164-L201)
allows a vector in level $a$ at node $b$ to have a pole of order
$a$. A negative level requires vanishing. Test these lattices at
every node, regularity elsewhere in the affine line and regularity
at infinity after multiplying by $X^c$. Then take the
[span over the rational function field](LocalEstimate/RationalSections.lean#L206-L225).
A vector in the span need not be regular at the query.

Here the correction to the frame matters. The [shifted span](LocalEstimate/RationalAction.lean#L122-L166)
at level $c$ uses weight-$i$ sections satisfying the test at
$c-G(2i+1)$. The upper shear raises $i$ by some $l\ge0$, lowering the
required level by $2Gl$. A diagonal acts by a scalar on that
weight. Hence the upper triangular correction preserves the span.
The [node calculation](LocalEstimate/SectionTransfer.lean#L50-L71)
then supplies the shifted local tests for the original frame.

[Reading the result at the query](LocalEstimate/SectionTransfer.lean#L73-L104)
uses two further inputs. The first is a compatible rational action
with regularity and specialization as in P.M87624 lines 24–37.
The second is the [jet section formula](LocalEstimate/SectionTransfer.lean#L39-L48)
from P.M76080 lines 114–129. It identifies the finite output step
with the values of sections in this span that admit a value at the
query. The input step supplies a section and a value. The corrected
frame transports both and the output step receives the new value.

### Reading jets as rational sections

Let the nodes be distinct finite points $b_j$ with a common radius
$R$. Put $Q=\prod_j(X-b_j)^R$ and $d=\deg Q$. The coefficient
construction uses $Q^2$ as its common denominator. A constrained
polynomial of length $e$ has a simpler interpretation. Dividing it
by **one** copy of $Q$ gives a section at integer level $c$ whenever
$c+e\le d+1$. Indeed the $i$th coefficient in the coordinate
$X-b_j$ belongs to the filtration step $R-i$, and at infinity
the numerator has degree at most $e-1$ when nonzero. See
[polynomial changes of coordinates](LocalEstimate/SectionPolynomials.lean)
and [the forward implication](LocalEstimate/JetRepresentatives.lean)
for P.M77634 lines 17–49 and P.M76080 lines 27–77, 120–129.

The span is taken over $K(X)$. Multiplying by a monomial or undoing
a nonzero denominator preserves membership there. Thus every jet
output at a finite query admits a representative with that value,
including when the query is a node. The zero-length case contributes
only zero.

In the other direction start with a **single section** $w$ over an
algebraically closed field, with integral jumps bounded by $R$.
The vector $Qw$ is regular at every finite point. In a basis each
nonconstant denominator would have a root. The bound at infinity
forces the polynomial coordinates to have degree below $e$ if
$d<c+e$. This [direct reconstruction](LocalEstimate/PolynomialReconstruction.lean)
takes the place of P.M77634 lines 51–67 and 132–144. To recover a
particular coefficient condition, apply every functional vanishing on
the required filtration step. Divisibility of the resulting scalar
polynomial by $(X-b_j)^{i+1}$ kills its $i$th coefficient. See
[the node test](LocalEstimate/SectionConstraints.lean) for P.M76080
lines 79–112.

### What happens to denominators at the query

To go from one section to an arbitrary element of its rational span,
fix the diagonal length $e=\max(0,d-c+1)$. The auxiliary family
$A_e(f)$ consists of length-$f$ columns whose product by $Q^2$
belongs to the span of shifts of the constrained columns of length
$\min(e,2d+1)$. Its diagonal $A_e(e)$ is exactly the coefficient
space used by the jet output. [Multiplication by a polynomial](LocalEstimate/JetMultiples.lean)
raises the allowed length by its degree. The calculation commutes
the two multipliers as in P.M49581 lines 203–208.

For $e\le 2d+1$ the constrained columns themselves lie in $A_e(e)$.
Any single section therefore becomes represented after multiplication
by $Q$. The [cleared space](LocalEstimate/ClearedSections.lean)
of vectors admitting some nonzero polynomial multiplier is a
$K(X)$-subspace. It contains the rational span. Now factor a clearing
multiplier at $s$ as $(X-s)^k q$ with $q(s)\ne 0$. Provided the
original vector has a value at $s$, each division by $X-s$ leaves a
regular vector there. [Recover the shorter polynomial](LocalEstimate/ValueCancellation.lean)
using algebraic closure as above, then apply cancellation in the family.
The resulting value is $q(s)$ times the desired one. This is the role
of P.M77634 lines 72–130 and 151–166.

[The comparison](LocalEstimate/JetSaturation.lean) over an algebraically
closed field takes two properties of $A_e$ as inputs. One can cancel
$X-s$ while reducing the length by one, and every evaluation at $s$
in any length lies in the image at length $e$. These are the pieces
of P.M49581 lines 200–211 and 285–292 needed even at a node. For
$e\ge 2d+1$ the section $Q\otimes x$ at level $-d$ supplies a constant
representative in $A_e(1)$ for every $x$, since step $-R$ is the whole
space. Diagonal control alone then gives every value at the query.
This branch needs neither the chosen section nor cancellation.

### Finite support gives polynomial shears

Let $\pi_i$ be the weight projections and suppose that $\pi_i=0$
outside $-m\le i<m$. In a lower shear, a term of displacement
$\ell$ sends the block $j$ into $j-\ell$. To see this, set the
parameter to one in the lower block law and use orthogonality of
the projections. The upper shear similarly sends $j$ into $j+\ell$.
Thus on each pair of blocks only one term can contribute, and
$\ell>2m$ contributes nowhere. [Summing the blocks](LocalEstimate/BoundedShears.lean)
gives polynomial formulas of degree at most $2m$ for both shears.
The diagonal sum uses the same finite support. This is P.M83111
lines 26–33 and 76–116.

### Why the two coefficient properties hold

Here is a direct proof for these finite nodes over an algebraically
closed field. The archive uses a more general length comparison in
P.M49581 lines 154–211 and 252–292. Write $D=Q^2$ and let $m$ be
the capped generator length $\min(e,2d+1)$.

**Cancellation.** Suppose $(X-s)w$ belongs to $A_e(f+1)$ for a
polynomial column $w$ of length $f$. The case $f=0$ is trivial.
[Divide the shifts](LocalEstimate/JetDivision.lean) in
$(X-s)Dw$ by $X-s$ to obtain
$$
(X-s)Dw=u+(X-s)v.
$$
Here $u$ is constrained of length $m$, since each shift has scalar
remainder, and $v$ is in the shifted span of length $f+2d$. The
difference $Dw-v$ is already polynomial and becomes $u$ after
multiplication by $X-s$, so it has a representative of length $m$.
It also [passes the node tests](LocalEstimate/JetNodeTests.lean).
Dividing $Dw$ by $Q$ leaves $Qw$, allowed at every node by step
$-R$. Dividing $v$ by $Q$ passes because polynomial shifts preserve
the local lattices. These two facts put $Dw-v$ in the constrained
space of length $m$. Adding back $v$ gives
[$w\in A_e(f)$](LocalEstimate/JetCancellation.lean).

**Evaluation.** For $f\le e$ pad a column with zeros. To lower
length $f+1$ with $e\le f$, choose $t\ne s$ outside the nodes.
Every $w\in A_e(f+1)$ admits $u\in A_e(e)$ matching its value at
$t$. Indeed the same division at $t$ gives a short remainder with
value $D(t)w(t)$, and $D(t)\ne 0$. Now
$$
w+\frac{X-s}{s-t}u
$$
has value $w(s)$ at $s$ and vanishes at $t$. Cancel $X-t$ to
get a column of length $f$ with value $w(s)/(s-t)$ at $s$.
The image is linear, so the nonzero scalar causes no loss.
[Induction on length](LocalEstimate/JetEvaluation.lean) gives
diagonal control and hence `jet_section_formula`. This discharges
the section comparison in `WeightAction.projected_transfer` over
algebraically closed fields. The compatible rational action is
still required.

### Extending the action from K to K(X)

Take an infinite field $K$. A matrix $g$ over $K(X)$ specializes
at all but finitely many $c\in K$. Say that a $K(X)$-linear map
$F$ realizes $g$ when, outside a finite exceptional set, it carries
a vector with value $x$ at $c$ to one with value $\rho(g(c))x$.
The exceptional set is chosen before the vector. This is a
different construction of the public conclusion of P.M28492 lines
148–194. The private theorem at lines 129–147 also handles
extensions other than $K(X)$.

For the [two shears](LocalEstimate/ShearValues.lean), use their
finite polynomials and specialize term by term. Composition preserves
the condition. Every determinant-one matrix over $K(X)$ is a product
of shears, which gives existence. For [uniqueness](LocalEstimate/GenericValues.lean),
test on $1\otimes x$. If two candidate images agree at almost all
$c$, every scalar coordinate of their difference has numerator zero
at infinitely many points. Thus it is the zero polynomial. This
explains the infinite-field requirement. Over a finite field the
cofinite condition gives no information.

[Choose the unique operator](LocalEstimate/GenericAction.lean)
for each matrix. The product and identity laws give a group action.
The [torus formula](LocalEstimate/LiftedAction.lean) follows by
specialization where both $t$ and $t^{-1}$ are regular, since its
exponents $-2i-1$ may be negative.

A prescribed evaluation point might lie in the exceptional set.
To remove that restriction, [factor into shears](LocalEstimate/LocalShears.lean)
again, now over the ring of functions regular at that point.
In the first column, either the lower entry or the sum of the two
entries is a unit by the determinant identity. At most one row
addition is needed before pivoting. [Apply the shear formulas](LocalEstimate/ShearExtension.lean)
in this factorization. They preserve regular vectors of every
shear-stable subspace at any point, including infinity, and give
the required specialization at every finite point where the matrix
is regular.

### Where the denominator can be dropped

The [off-node comparison](LocalEstimate/OffNodeJets.lean) needs only
a field and distinct finite nodes, with common integral radius $R$.
At a finite query $t$ outside the nodes we have $D(t)\ne 0$. If
$e\le 2d+1$, a shifted generator evaluated at $t$ is a scalar
multiple of the original value. Dividing by $D(t)$ gives one
inclusion. Multiplication by $D$ already lies among the permitted
linear combinations of shifts, giving the converse.

For $e\ge 2d+1$, every vector $x$ occurs as a value. The polynomial
$Dx$ passes all the [local coefficient tests](LocalEstimate/SectionConstraints.lean)
and its value is $D(t)x$. In the cleared family the constant vector
$x$ itself works, because $Dx$ has length at most $2d+1$. This
identifies the two images in P.M49581 lines 285 and 294 at $(t,1)$.
In particular the comparison needed for the arithmetic calculation
works over the rational numbers as well as the residue field.

### The bounded case of projected transfer

For $K$ algebraically closed and weights supported in $[-m,m)$,
[combine the two constructions](LocalEstimate/GeometricTransfer.lean).
The extension of the action supplies the representation of P.M83111
lines 118–122. Its projections and shears are the original ones by
construction. The jet comparison gives the rational sections. The
projected transfer of P.M96181 lines 26–37 now follows directly for
the directions attached to that action.

The [doubled directions](LocalEstimate/DoubledDirections.lean)
have integral jumps at $2i+1$ and radius $2m$. This supplies the
integrality needed to pass to an even fibre. The theorem
`bounded_even_fibre` still asks for the interpolation laws
`IntegralJetSteps` and `ProjectiveCovariance`, as well as centered
directions and the identification of their steps with the prescribed
weight cuts.

### From attainable values to an energy bound

Consider the three coefficient tests at zero, infinity and one.
[TripleColumns](LocalEstimate/TripleColumns.lean) writes them as
a forward test, a reverse test and a translation. If the column has
length at most $2R$, complementary cuts from the first two flags force
it to vanish. Each additional coefficient permits a new value at one.
The [loss](LocalEstimate/ColumnLoss.lean) is the length of the target
step at one minus the length attained. These losses are nonnegative.

* Summing them over $s+d≤4R$, with $s≥0$ and $d≥1$, costs at most the
  difference between two triangles of dimensions. In
  [WindowMoments](LocalEstimate/WindowMoments.lean) a step indexed by $j$
  occurs $2r-j$ times for a filtration bounded at radius $r$. At $r=3R$
  the constant terms cancel, and complementary reflected steps
  [cancel the first moments](LocalEstimate/WindowSum.lean). What remains
  is half the difference of two squared norms.
* The reading needs only one inequality from the dimension count in
  P.M07097. A [change of coordinates](LocalEstimate/WindowChart.lean)
  places all nodes in the affine line away from zero. At that query
  [multiplication by X](LocalEstimate/AffineWindow.lean) carries the
  shorter constrained space into the kernel of evaluation. This bounds
  the dimension of the output step by the jump in dimension of the
  constrained space. [ChartEnergy](LocalEstimate/ChartEnergy.lean)
  uses equality of evaluation norms to return to the requested query.
  The two output filtrations need not be equal.
* A square of $W²$ entries in the triangle has an entry of loss at most
  the total divided by $W²$. In [WindowShift](LocalEstimate/WindowShift.lean)
  the binomial coefficient at order $p^q n$ is constant on each interval
  of the prescribed width $p^q$. On a column with small loss, this
  gives the diagonal estimate up to the boundary and tail errors.

### From opposite weight cuts to transfer at real weights

An integer weight index $i$ corresponds to the level $i+1/2$.
The [Weyl matrix](LocalEstimate/WeightReflection.lean) exchanges
the coordinate lines and conjugates the diagonal torus to its inverse.
A nonzero matrix block from $j$ to $i$ therefore requires
$t^{-2i-1}=t^{2j+1}$ for every nonzero $t$. Over an infinite
field this forces $i=-1-j$. The archive has extra identities for
its representation in P.M83922 lines 43–49. Our argument uses
infinitude in their place.

In particular the upper cut at $k$ becomes the strict lower cut
at $-k$. At infinity this is the [opposite filtration](LocalEstimate/OppositeDirections.lean).
The two first moments are negatives, but the coordinate change
preserves the distribution. Both moments vanish. For any two
distinct directions, take [a single frame](LocalEstimate/FrameOpposition.lean)
with those two columns up to scaling. Any admissible subspace is
stable under that frame. Its [indicator is fixed](LocalEstimate/FrameOperators.lean),
so transporting the two opposite filtrations preserves cancellation
on it.

The [bounded case of transfer](LocalEstimate/BoundedWeightTransfer.lean)
now supplies both conclusions of P.M35418 lines 25–27. The identity
for even weights extends to nonnegative real weights by prime-power
scaling and the four-point estimate. Cancellation holds at every
step of each admissible background filtration. This requires an
action with bounded weight support, the integral jet formula,
the four-point estimate and convergence of
the inverse Frobenius jet approximations. The passage to unbounded
weight indices is explained below.

### Why changing the projective coordinates preserves the answer

[Substitution](LocalEstimate/HomogeneousJets.lean) acts on a column
of length $e$ as a homogeneous form of degree $e-1$ when $e>0$.
For instance the constant polynomial represented at length three
corresponds to $Y^2$. It vanishes at infinity. This is why
[multiplication](LocalEstimate/JetConvolution.lean) and
[evaluation](LocalEstimate/JetSubstitution.lean) use prescribed degrees.

Fix a projective change of coordinates. Apply each inverse Frobenius
iterate to its matrix entries as well as to the points.
In [local coordinates](LocalEstimate/ProjectiveNodes.lean) the matrix
now takes the second axis into the second axis. A monomial with
exponent $i$ can contribute only at indices $j\ge i$, where the
filtration cut $R-j$ admits a larger subspace. This [preserves the
constraints](LocalEstimate/JetPullback.lean). The permitted shifts
transform into linear combinations of shifts of the same degree bound.

Each node factor changes by a nonzero scalar. Their product can be
cancelled inside a subspace [before evaluating](LocalEstimate/JetDenominator.lean).
The denominator itself may vanish at the query. Thus the argument also
works at a node. The inverse frame gives the reverse inclusion.
The two [sequences of approximations](LocalEstimate/JetCovariance.lean)
agree term by term, proving projective covariance from the jet limits.
This discharges the change-of-coordinates input of the bounded transfer
theorem. It still requires the integral formula and the four-point
estimate in addition to those limits and the bounded representation.

### Removing the bound on weight indices

The upper tail $T_N$ contains the blocks $i\ge N$.
Apply the lower shear with parameter one. Take the join $O_N$
of the projections of this image onto all weights. Why is this
space admissible?

1. The [block formula](LocalEstimate/SignedShears.lean) identifies
   the projection from weight $j$ to weight $j-l$ with the action of
   the coefficient $U_l$. Thus $O_N$ is generated by all the
   images under $U_l$ of individual weight spaces $j\ge N$. It contains
   $T_N$ since $U_0=1$.
2. [Comparing the same block](LocalEstimate/ShearPowers.lean)
   in $u(\alpha)u(1)=u(\alpha+1)$ gives
   $U_lU_m=\binom{l+m}{m}U_{l+m}$. The sum over intermediate weights
   is finite. Coefficient comparison uses an infinite field and works
   in positive characteristic. This proves stability under the lower
   coefficients and the weight projections.
3. The lower shear of parameter one on $T_N$ and the upper shear
   of parameter one on the opposite tail $i<-N$ give the same
   subspace. Both frames point along the line of slope one. This
   [second presentation](LocalEstimate/WeightTails.lean) supplies
   stability under the upper coefficients as well.

The two tails have equal length. Each of the $2N$ middle projections
has length at most $\ell(T_N)$, so
$\ell(O_N)\le (2N+2)\ell(T_N)\to 0$ by the second moment bound.
The [quotient resolution](LocalEstimate/WeightQuotient.lean) is supported
in $[-N,N)$, and the [induced action](LocalEstimate/ActionQuotient.lean)
has precisely the traced directions. Taking traces sends admissible subspaces
to admissible subspaces, hence does so step by step for the
background filtrations. Now [apply bounded transfer on the
quotients](LocalEstimate/WeightTransfer.lean) and take the limit using
[JetTransport](LocalEstimate/JetTransport.lean).

This recovers the prime-field conclusion of P.M35418 lines 25–27 for
unbounded weights under explicit interpolation hypotheses. The
ambient interpolator and every quotient interpolator must satisfy
the four-point estimate and use the same inverse Frobenius and
scaling parameters in their respective jet limits. There is no
separate equality assumption between the interpolators. The proof
of `transfer_of_native_limits` compares these limits after taking
the trace to a quotient. The integral jet formula is required only
on quotients by admissible subspaces. Constructing these
interpolators and handling general configurations remain separate steps.

### Why the third flag suffices

At precision $p^{-j}$, take opposite directions $D(0)$ and $D(∞)$.
The [integer resolution](LocalEstimate/ReferenceFlags.lean)
has upper cut at $i$ given by the step of $D(0)$ at $i/p^j$
and strict lower cut by the step of $D(∞)$ at $-i/p^j$.
The sample of $D(1)$ supplies a third flag $F_i$.

Suppose an action carries the upper flag to $F$ by the lower shear
of parameter one. How does one know that the backgrounds in
`tripleBackground D` are admissible? Their steps split along the
three pairs of cuts. The first pair ensures stability under the
weight projections. For the others, [ThirdFlag](LocalEstimate/ThirdFlag.lean)
uses triangularity. Shearing a single weight at parameter one keeps
its original diagonal component, and the rest lies strictly to one
side. Splitting along the third flag and that strict tail keeps the
sheared vector in the same background. Projecting back out recovers
each coefficient. The Lean argument uses subspace images and the
modular law, so it also applies without a choice of basis.

[ReferenceTransfer](LocalEstimate/ReferenceTransfer.lean) applies
weight transfer on each mesh. [The approximation argument](TripleApproximation.lean)
then gives transfer on the extension of $D$ by the inverse of the
prime-node embedding. The theorem assumes opposition for all distinct prime-field
directions, as in P.M90152. Only the three reference pairs are used
here. It also assumes the three-node fixed-point law, absence of
atoms for the filtrations at zero and one, and
an action realizing the third flag for every such resolution. The
jet limits and four-point probes are required upstairs and for all
quotients. The theorem takes the integral jet formula on every
quotient, so it can be applied to whichever subspaces are
admissible for the action at each mesh. It does not assume a
uniform bound on the sampled weight indices.

### Building the action from one binomial estimate

Fix the integer resolution $G$ and let $P$ be the third flag.
Assume that the diagonal operator with entry $\binom{-i-1}{n}$ on
weight $i$ sends $P_j$ into $P_{j-n}$, for every $n$ and $j$.
[BinomialShifts](LocalEstimate/BinomialShifts.lean) gives two more
such estimates, replacing $-i-1$ by $-i$ and $i+1$.

* [BinomialShears](LocalEstimate/BinomialShears.lean) uses the first
  estimate on $G$. The second applies to the reflection $i↦-i-1$.
  The two shears send opposite flags to $P$ at parameter one.
* [Diagonal scaling](LocalEstimate/ShearRepresentation.lean)
  transports that equality to parameters $s$ and $s^{-1}$.
  The Weyl word at $t≠0$ [exchanges the flags](LocalEstimate/WeightFlags.lean)
  and sends weight $i$ to weight $-i-1$. Thus the ratio of the Weyl
  words at $t$ and $1$ acts by $t^{-2i-1}$ on weight $i$.
* [Triangular rigidity](LocalEstimate/FlagTriangular.lean) promotes
  the identities on flags to identities of operators. The
  [presentation by shears](LocalEstimate/ShearPresentation.lean)
  gives the group action. In [FlagRealization](LocalEstimate/FlagRealization.lean),
  `sampled_third_flag` supplies the action required by
  `transfer_of_third_flags`, once the shift estimate holds on every
  mesh.

### From a finite window to an exact shift

The three flags at zero, infinity and one have distinct jobs.
The first two give integer weight spaces on a mesh of width $h=p^{-j}$.
The third is where the diagonal operator must respect a level, up to
a prescribed shift $nh$. The exact inequality follows in two limits.

1. The finite estimate `SampledTriple.FiniteWindowBound` allows a
   further loss $θ$ and two error terms. In
   [WindowEnergy](LocalEstimate/WindowEnergy.lean), the fixed value at
   one and the sharp distance estimate show that the difference of
   squared cone norms grows at most linearly with the scale. The
   denominator $W^2$ grows quadratically for fixed positive $θ$.
2. The remaining [window error](LocalEstimate/WeightWindow.lean)
   charges two tails and finitely many boundary slices. Enlarge the
   window first. Atomlessness then makes every slice small as $θ$
   decreases to zero. [WindowLimit](LocalEstimate/WindowLimit.lean)
   applies left continuity of the third flag to remove the level loss.

[WindowTransfer](LocalEstimate/WindowTransfer.lean) thus replaces the
construction of the third flag by a finite estimate on every mesh.
It uses integral jet steps on the ambient lattice and retains the
quotient interpolation hypotheses. The
[coefficient calculation](LocalEstimate/WindowCoefficients.lean) is one
ingredient of the finite estimate. Dividing by $X-1$ bounds a space of
polynomials by a sum of spaces of attainable values at one.

[WindowConclusion](LocalEstimate/WindowConclusion.lean) supplies the
finite estimate for the rounded triple. Its theorem
`transfer_of_reference_nodes` needs the interpolation formulas and
four-point tests on the ambient space and on each quotient. On the
reference directions it assumes all distinct pairs are opposite, the
three values are fixed and the distributions at zero and one have no
atoms. The finite estimate and the action on each mesh are now proved.

### Why the no-atoms hypothesis disappears

The extension in P.M57972:16–30 changes the ambient valued space.
Its comparison map preserves lengths at `Unit`, hence distances between
filtrations. The construction keeps cancellation on the three pairs
of reference nodes. The following argument works with the restrictions
of the families to prime-field directions.

1. [One perturbation](LocalEstimate/HalfFrame.lean) uses a family of
   disjoint lines meeting each old image in half its length. Taking
   the old top shows that the lines themselves have length one half.
   Shift the old filtration by the line indicator centred at one half,
   scaled by `c > 0`. The joint measure factors because the half-length
   rule holds for each pair of steps. Thus the new law is the old law
   convolved with equal masses at `±c/2`, and displacement is `c/2`.
   This is the calculation in P.M70192:17–46.
2. [Iteration](LocalEstimate/FinitePerturbation.lean) takes
   `cₙ = p^(-(i₀+n))`, with the initial exponent chosen large. Since
   `2 cₙ₊₁ ≤ cₙ`, after `n` steps the displacement is at most
   `c₀ − cₙ`. Applying the same shifts to bounded approximants
   controls the tails independently of depth. See P.M70192:95–156.
3. At finite depth the noise can have atoms. For each `n`, at every
   later depth its mass on any half-open interval of width `2 cₙ`
   is at most `2⁻ⁿ`. Convolving with a probability measure keeps that
   bound. [The interval estimate](LocalEstimate/NoiseLimit.lean)
   uses the formula for a limiting step to bound the mass of a
   singleton by `2⁻ⁿ` for every `n`. No claim about convergence of
   singleton masses is needed.
4. [The diagonal map](LocalEstimate/DiagonalLimit.lean) puts the old
   comparison values in the same ultraproduct as the perturbations.
   [Opposition and cancellation](LocalEstimate/NoiseUltralimit.lean)
   pass to the limit by the box and inner-product identities.
   [The extension](LocalEstimate/AtomExtension.lean) assembles these
   statements as in P.M68785:53–87, using interpolation compatibility
   to retain the fixed-node equations.
5. [The descent](LocalEstimate/AtomTransfer.lean) applies the
   reference-node theorem upstairs and pulls one error estimate back
   along the diagonal map. The extension can depend on the tolerance.
   Letting the tolerance tend to zero gives the transfer law of
   P.M35418:37–51, hence centred interpolation.

### Why the added perturbation is still fixed

In [the doubled space](LocalEstimate/DoubleModel.lean) take two
copies of the old coordinates and halve the length. A repeated
subspace still has its old value. Each direction gives the graph
$(w,tw)$, with $(0,w)$ at infinity. Inside a repeated subspace
$A\oplus A$, the graph cuts out one copy of $A$. Projection onto
a coordinate recovers $w$, so this cut has half the old value.

1. [Linear sections](LocalEstimate/LinearJetTest.lean) give lower
   bounds on the output filtration. At the pair zero and infinity
   the two complementary axes [fill the first step](LocalEstimate/PairIndicators.lean).
   At three nodes [the first step remains full](LocalEstimate/IndicatorTriangle.lean).
   The polynomial with coefficient vectors $(w,0)$ and $(0,w)$
   [fills the graph at the second step](LocalEstimate/LineInterpolation.lean).
   The first moment leaves no room for extra mass. The output for
   indicators is the graph indicator translated by one.
2. [Translation](LocalEstimate/TranslationLaw.lean) adds the three
   input offsets. Centering each input by subtracting half therefore
   gives exactly the centered graph indicator at the output.
   Prime scaling gives the same conclusion after multiplying by
   $p^{-i}$.
3. To add the repeated background, use [the matrix action](LocalEstimate/DoubleAction.lean)
   with [two weight spaces](LocalEstimate/DoubleResolution.lean)
   of indices $0,-1$. Both [shear block identities](LocalEstimate/DoubleWeights.lean)
   reduce to two-by-two matrices. The resulting [weight directions](LocalEstimate/DoubleDirections.lean)
   are the centered graph indicators. Every repeated subspace is
   stable under all these matrices.
4. Apply bounded weight transfer twice, first with the repeated
   background, then with zero background. The selected direction
   and its gain agree in both formulas. Thus the shifted output is
   the doubled midpoint of the two separate outputs, each already
   fixed. [This argument](LocalEstimate/DoubleTransfer.lean) supplies
   the shift in P.M70192:62–69 for every exponent. It avoids a
   general independence theorem by working with these specific graphs.

### Moving the nodes and taking the ultralimit

The compatibility used in the no-atoms argument holds even when the
query and the nodes move under Frobenius. The [reindexing](LocalEstimate/TwistedNodes.lean)
uses the injection on the entire finite set. The coefficient matrices
at the image points are precisely the twisted matrices, and their
common denominator is the same product in a different order.

To scale the inputs by $p^j$, move the nodes and query by $j$ inverse
Frobenius steps. In the [comparison at precision $f$](LocalEstimate/TwistedScale.lean)
these locations then move by $f$ more steps. This matches the original
interpolation at precision $f+j$. The coefficient spaces can have
different radii. The sharp distance estimate compares the results
by the sum of the rounding errors at the common nodes.

For integral data, [every operation on the coefficient spaces](LocalEstimate/JetUltraproduct.lean)
commutes with the ultraproduct class map. Only finite sums and
intersections occur there. Real steps require more care. With integer
jumps, one nearby level below the threshold already gives the same step
in every component. This [computes the input step](LocalEstimate/IntegralUltralimit.lean)
using one class. On the output side, left continuity recovers the
limit step after taking the finite classes.

Finally choose [one mesh](LocalEstimate/MovedUltralimit.lean) for the
finitely many inputs. After truncating at a common radius, round
to multiples of $p^{-f}$. The interpolation identity is exact on
that mesh by scaling and the integer calculation. For arbitrary inputs,
[the two distance errors](LocalEstimate/InterpolationUltralimit.lean)
are each at most the number of nodes times the mesh approximation
error. Sending the latter to zero proves commutation for an arbitrary
ultrafilter with component masses at most one, as needed for the
extension. This implements P.M83911:49–90,105–108 in the teaching model.

**How to get the jet limits.** Under the integral jet rule and four-point
probe, [one Frobenius step](LocalEstimate/OneStepScale.lean) is equivalent
to the jet limit. Move every node and the query by inverse Frobenius and
scale the input by $p$. The resulting output must be $p$ times its old
value. Iterating gives P.M12300:85–90. For convergence, round at mesh
$p^{-f}$ and use the integral rule at the moved nodes. The distance error
tends to zero by the four-point estimate.

The [section argument](LocalEstimate/FrobeniusSection.lean) proves this
step by comparing the two maximizing sections. The [shift](LocalEstimate/SectionShift.lean)
on the completed section lattice acts on [every filtration step](LocalEstimate/FrobeniusLattice.lean).
For [price](LocalEstimate/SectionPrice.lean) the reverse inequality uses
the same approximation one stage later, even if the price is infinite.
For [probes](LocalEstimate/SectionProbe.lean) continuity extends the
generator identity to all sections. These are the two calculations
behind P.M14359:74–104 and P.M77331:72–78.

Where does the factor $p$ come from? At length $pm$ each residue
class has $m$ columns, so [the deficit](LocalEstimate/PullbackDegree.lean)
is multiplied by $p$. In a [finite probe](LocalEstimate/PullbackProbe.lean)
each of the $p$ residue classes also scales the integration variable by
$p$. Dividing by $pm$ leaves one factor of $p$ after normalization.
See P.M11309:18–55, P.M49649:69–93 and P.M75561:75–81.

On actual jet subspaces the [block calculation](LocalEstimate/ResidueBlocks.lean)
only assumes that the pulled-back space separates by residue classes.
Coordinate restrictions preserve this product and the lengths add
(P.M05482:129–143). The [integrability proof](LocalEstimate/ResidueIntegrals.lean)
bounds the change from the zero test by a sum of shifted absolute
centered values of the input filtration. This supplies P.M17947:94–98
at zero background without using a uniform bound on the filtration.

**Remaining inputs.** The starting mass is one. For each valued space
the interpolation family needs the four-point probe and integral jet
rule. Jet limits can be supplied directly, or by realizing interpolation
on a [section model](LocalEstimate/SectionJetLimits.lean). The latter
requires the completed lattice, sample pullback, evaluation, cost and
probe formulas, probe normalization and continuity, and finite scaling
laws. [The residue version](LocalEstimate/ResidueJetLimits.lean) replaces
the last two scaling laws with the length and test decompositions,
bounded length increments, integrability and convergence of the finite
probes. For the subspace tests the preceding calculation supplies the
test decomposition and integrability from the block splitting. These realizations are conditional. The [comparison script](../scripts/check_atom_transfer.py)
checks twenty-two translated source signatures, including three width
lemmas and the moving-node formula given one-step scaling, and checks
the composition to centered interpolation.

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
