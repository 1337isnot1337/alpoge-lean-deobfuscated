# Recovering a polar pairing from distances

In a Euclidean space the excess distance from $n$ to a point far along a
unit ray in direction $u$ tends to $-\langle n,u\rangle$. The [Lean proof](Busemann.lean)
first studies this limit in a metric space, then identifies it on a cone.

## The distance normalization

A ray of speed $c$ satisfies $d(\gamma(s),\gamma(t))=c|s-t|$ for
nonnegative $s,t$. Define
$\delta_t(n)=d(\gamma(t),n)-ct$.
For $s\le t$ the triangle inequality through $\gamma(s)$ gives
$\delta_t(n)\le\delta_s(n)$. The reverse triangle inequality bounds
$\delta_t(n)$ below by $-d(\gamma(0),n)$. Thus its limit exists and equals
its infimum $b_\gamma(n)$, the function `busemann`. It vanishes at the
base point. Each excess is 1-Lipschitz in $n$, and the limit inherits
that bound.

## Why the archive uses a different formula

Project 11, P.M08252 lines 35–37 define the ray condition and then
take the limit of a squared-distance quotient. For $t>0$,

$$\frac{d(\gamma(0),\gamma(t))^2-d(n,\gamma(t))^2}{2t}
  = -c\,\delta_t(n)-\frac{\delta_t(n)^2}{2t}.$$

The last term tends to zero because the excess has a finite limit.
`IsGeodesicRay.tendsto_sq_dist_quotient` proves convergence.
`IsGeodesicRay.squaredDistanceLimit_eq` identifies the archive's
`limUnder` with $-c\,b_\gamma(n)$ under the ray hypothesis.

## Radial rays

In a Hadamard metric cone let $\gamma(t)=t\cdot x$. Its speed is
$\|x\|$. Expand the squared distance using the polar pairing and use
homogeneity in the second argument. The same quotient becomes

$$\langle n,x\rangle-\frac{\|n\|^2}{2t}.$$

Its limit is $\langle n,x\rangle$. Uniqueness of limits in
`coneNorm_mul_busemann_smul` therefore gives
$\|x\|b_\gamma(n)=-\langle n,x\rangle$. This identity holds even at
$x=0$. Division in `busemann_smul` requires $x\ne0$.
See P.M70436 lines 13–16 and P.M10674 lines 26–32 and 70–73.

## Cancellation for a pair of points

`IsConeOrthogonal n n' z` means that the two pairings with $z$ sum
to zero. The individual pairings may be nonzero. This condition from
P.M70436 lines 30–31 is preserved by a common nonnegative rescaling
of the pair and by a nonnegative rescaling of $z$. For $z\ne0$ the
radial formula now gives $b_{t\mapsto t\cdot z}(n)+b_{t\mapsto t\cdot z}(n')=0$.
