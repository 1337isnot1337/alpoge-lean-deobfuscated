# One reference mass for all the shifted boxes

The local estimate uses two different facts about the same Gaussian pairs. A slab should have small probability. An inner box should have enough probability left after accounting for all the shifts used in the kernel estimate.

For each Witt coordinate $\beta$ at level $j_\beta$, take two independent centered Gaussians $(x_\beta,z_\beta)$ with variance $(j_\beta+1)\sigma^2$. The pairs are independent across coordinates. Write $b$ for their number and $\mu$ for the [product law](Gaussian.lean).

## A thin slab

For a nonempty set $T$ of coordinates, the sum $\sum_{\beta\in T}x_\beta$ is Gaussian with variance at least $\sigma^2$. Its density is bounded by its value at zero. Since $\sqrt{2\pi}\ge 5/2$, the [slab estimate](Slab.lean) gives

$$
\mu\left\{c\le\sum_{\beta\in T}x_\beta\le c+w\right\}\le\frac{2w}{5\sigma}.
$$

The nonempty hypothesis matters. With $T$ empty and $c=w=0$, the event has probability one.

## A slice of the inner box

Use the [scaled parameters](../LocalEstimate.md) $A,N,\Delta,R$. Each pair must satisfy $A\le x+z<A+\Delta$ and $0\le z<R$. For fixed $x$ the first condition cuts out $[A-x,A+\Delta-x)$ on the second axis. Its length is always $\Delta$.

The inner box adds $\Delta+6\le A+\Delta-x<2\Delta$. Equivalently, $A-\Delta<x\le A-6$. Throughout this interval the entire slice lies in $[0,2\Delta)$ and $2\Delta\le R$. Bounding both densities from below on the slice gives the product estimate in [P.M38660](Boxes.lean). In particular, the inner mass $v$ satisfies $2\,\mathrm{massLowerBound}\le v$.

## Why the shift costs at most a factor of three

For a subset $I$, put $k=\lceil N\rceil$ on the coordinates in $I$ and $k=0$ elsewhere. The new condition is $\Delta\le A+\Delta-x-k\le 2\Delta+6$. The interval for $x$ is now $[A-\Delta-6-k,A-k]$.

1. Its width grows from $\Delta-6$ to $\Delta+6$. The inequality $80b\le\Delta$ bounds the ratio by $\exp(1/(4b))$.
2. The density can increase when the interval moves closer to zero. The inequalities $\Delta\le N$ and $8bAN\le (j_\beta+1)\sigma^2$ give another factor of at most $\exp(1/(4b))$.
3. Multiplying over all $b$ pairs gives at most $\exp(1/2)<3$. The same $v$ works for every subset $I$.

For example, take $b=n=1$, $a=5$, $e=1/4$ and $\sigma=25600$. The [scale conditions](Parameters.lean) hold with equality in the lower bound for $\sigma$. Then $A=128000$, $N=640$ and $\Delta=80$. The inner interval for $x$ is $(127920,127994]$. Shifting the one coordinate gives $[127274,127360]$. These values illustrate the geometric estimate alone.

## Pay for all the coordinates

[Chebyshev’s inequality and a union bound](Density.lean) put the probability of any $z_\beta\ge R$ below or equal to $1/\sigma$. The [numerical step in the kernel argument](ShiftCost.lean) combines this with the shifted mass bound. The cost per coordinate is at most

$$
c=\exp(-(a-1)^2/4)\,3v+\mu\{\exists\beta,\ z_\beta\ge R\}+\frac{1}{2\sigma}.
$$

The tail condition $6b\le\exp((a-1)^2/4)$ gives $bc\le v/2+3b/(2\sigma)$. The mass left is therefore at least $\mathrm{massLowerBound}-3b/(2\sigma)$. Passing from this measure estimate to the lengths of lifted cells still requires the algebraic part of P.M43350.

The [integration](../../Integration/LocalGeometry.lean) supplies the slab and box estimates to [the original local assembly](../../Integration/LocalEstimate.lean). The source modules are P.M13835, P.M32309 and P.M38660 in project 11.

## A positive probability at every large scale

Project 11 also uses a second choice of box in P.M59107 and P.M21260.
Here the aim is to find one positive lower bound that survives every
sufficiently large rescaling. Write $b$ for the number of coordinates.

In [FlatBoxes](FlatBoxes.lean), restrict each sum $x_\beta+z_\beta$ to the
half-open interval $[A,A+\Delta)$. The other coordinate can be either $z_\beta$
or $A+\Delta-x_\beta$. Each change of variables preserves volume. Thus a slice
with base $G$ has volume $\Delta^b \operatorname{vol}(G)$ in either description.
For $G$ inside $[0,4N]^b$, the Gaussian probability differs from
$r \operatorname{vol}(G)$ by at most a fraction $10 b \varepsilon$ of that quantity.
Here $r$ is the joint density at the center times $\Delta^b$.

The [uniform choice](UniformBoxes.lean) uses the simplex $G$ of
nonnegative vectors with sum strictly below $N$. Subtracting the outer
tail from the outer region gives exactly the slice with $z$ in $G$.
The open upper endpoints matter for this equality of sets. Since
$100(b+1)\varepsilon ≤ 1$, the probability of this event is at least half of
$r \operatorname{vol}(G)$.

Why can the lower bound stay positive as $\sigma$ grows? The density at
the rescaled center contributes $\sigma^{-2b}$. The strip width contributes
$\sigma^b$ and the inscribed cube in the simplex contributes another $\sigma^b$.
The three powers cancel. The proof also handles $b=0$ using empty
products.

The comparison with the probability is the measure calculation from
P.M06566. The identification of this probability with a relative
length in a geometric realization is a separate step. P.M19465 uses
the same probability to control the errors for smaller weighted cuts.

## Comparing a finite count with probability

[CountedMass](CountedMass.lean) takes the cell length $\ell\ge 0$ and
grid weights $w_\beta\ge 1$ as inputs. Suppose one cell satisfies

$$
\left|\left(\prod_\beta w_\beta\right)\ell-r\right|\le |C_0|\varepsilon r.
$$

For a cut with weights in $[0,1]$ and at least one weight at least
$1/2$, count the grid points in the cut simplex and multiply by $\ell$.
Rounding coordinates down bounds the count from below. In the other
direction a grid cell can cross each cutoff by at most $b$. Enlarging
both cutoffs by $4b\Delta$ covers this loss. The
[volume comparison](BoxGrowth.lean) controls the extra volume.

At a common cutoff the resulting count times $\ell$ differs from the
Gaussian probability of the slice by at most $C\varepsilon$ times
the probability of the retained region. The constant depends only on
the coordinate set and $C_0$. In particular the estimate still makes
sense when the cut has zero volume.
