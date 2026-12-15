# Why a single congruence window suffices

Fix a slot $l$ of depth one and put weight one on that slot and zero elsewhere. Let $u$ divide the positive coordinate $z_l$ and write $\phi=g\sqrt{\kappa'}$ with $0\le g\le Q$. The requested [frame inequality](MovingGrid.lean#L77-L84) bounds the cost from the translated cut at real threshold $v$ to the base cut at $v-g$ by $3\lambda J/Q^2$. The second bound in [PrimeStep.cap_bounds](../FirstPrimeBounds.lean#L141) and the integer box give $z_l\le\exp(3J)$, hence [the divisor bound](CongruenceBudget.lean#L25) $\log u\le3J$.

## A cut below the threshold

Write $x$ and $y$ for the integer levels of the two frame cuts. They exceed the corresponding real levels $v\sqrt{\kappa'}$ and $(v-g)\sqrt{\kappa'}$ by at most $2\delta$, where $\delta=\lambda/Q^4\ge1$.

The [window data](CongruenceWindows.lean#L43-L58) supply two cut families at the ends of a path of scale $k>0$. They also supply a selection law for every interval of positive integer length. [Apply that law](CongruenceWindows.lean#L132) to the interval
$$
kx-k\lceil\delta\rceil<c\le kx.
$$
The first auxiliary cut is at $c$ and the second is at $c-k\lceil\phi\rceil$. After [dividing the levels by $k$](CongruenceWindows.lean#L60-L84), the first differs from $x$ by less than $\lceil\delta\rceil$, hence by at most $2\delta$ since $\delta\ge1$. For the second, moving down by $\lceil\phi\rceil$ adds at most one unit of rounding error. The difference between the two frame rounding errors has absolute value at most $2\delta$. This gives $2\delta+1+2\delta\le5\delta$.

## Three costs

* **Outer comparisons.** At scale $k$, the path supplies a residue error bound $2k\lambda/Q^{60}$. The [change of tuple](CongruencePath.lean#L105) weakens this to $k\lambda/Q^{52}$, using $Q\ge100$. The selected family's [scalar law](ScaledCongruence.lean#L30) divides this error by $k$. The [real-level comparison](../RankCuts.lean#L129-L187) then applies at $c/k$ and its translate. The exceptional-set coefficient is four for the scaled cut and three for the original cut. Each pair approximates the same local subspaces. [Rank stability](../RankStability.lean#L30) turns this into two global rank distances. The two directed relative ranks needed by the cost triangle inequality [sum to at most](CongruenceBudget.lean#L91) $30/Q^4$. Multiplying by $\phi\log u\le 3Q\lambda J$ gives $90\lambda J/Q^3$.
* **Middle comparison.** The selection law bounds the cost at the rounded exponent multiplied by the window length. A common reference term cancels between the upper and lower degree estimates. The [average bound](CongruenceBudget.lean#L60) is $5\lambda J/Q^5$. Monotonicity lets us return to $\phi$ because both intermediate cuts are regular.

The [triangle inequality](CongruenceBudget.lean#L107) adds these costs. Since $Q\ge100$, their sum fits in the stated allowance. The result [cost_of_window](CongruenceWindows.lean#L96) supplies the congruence argument of [frame_of_directions](DirectionEstimate.lean#L118), alongside the [separate Liouville bound](DirectionEstimate.md).

## Scope

This reads project 11, P.M40186 lines 60–293. The degree projections come from P.M97351 lines 233–238 and P.M70656 lines 15–19. The selection law projects P.M14276 lines 125–127, and the [scaled cut comparison](ScaledCongruence.lean#L51) reads P.M88351 lines 67–194 with the common coefficient $c=2$ for degree loss $cJ^2$ and at most $cJ^6$ exceptional primes. The comparison allows $c+2=4$. The argument still needs arithmetic path data, compatibility of scaling with the global cuts, and the degree estimates. It establishes a conditional step in the moving grid construction.

## Recovering the endpoints from the path

The [path input](CongruencePath.lean#L77) uses the same tuple throughout the argument. At index $n$, subtract $n$ times the lower label from the upper label of the distinguished coordinate. Applying the same update to two tuples preserves their agreement outside the original error event. The [closeness condition](../FrameAgreement.lean#L36-L39) applies to every coupling whose failure probability is at most $98$ times the tolerance. If the new sample has failure probability at most $90$ times the tolerance, switching tuples adds at most one more unit. Since $90+1\le98$, the original condition applies. The bound $2J^6$ on exceptional primes is unchanged.

At index zero this update is the identity. At index $z_l$ it [cancels every shear in slot $l$](CongruencePath.lean#L46) because that slot has just one coordinate. All other slots have zero weight. The [supported shear law](../NeutralShear.lean#L44) therefore compares the second endpoint with the base tuple. [Path.toWindow](CongruencePath.lean#L126) puts both comparisons into the window data using the same scaling rule. The actual arithmetic path, its degree bounds and its selection law still have to be supplied.

## Putting the two estimates into a frame

[UnitModel.frame_of_paths](FrameFromPaths.lean#L32) handles one allowed choice of prime and grid step. The [actual frame](../IntegerSupply.lean#L37) has cap $m$ times the rounded grid height. The second half of [PrimeStep.cap_bounds](../FirstPrimeBounds.lean#L141) therefore gives the cap bound used above. The original box supplies the [coupled samples](../FrameSamples.lean#L86) required to compare ranks. The construction assumes paths and direction data and applies their two estimates to the same motion and level choices. The map `point` fixes the base and moved points before the expressions are chosen. The separate [auxiliary point](DirectionEstimate.lean#L73) may depend on both expressions.

The [selection argument](CongruenceSelection.md) gives a way to discharge the selection field of each path. The frame constructor still needs the path itself, the motion and its upper control, normalized total rank, the scaling and height identities, and the comparison data for supported directions. In particular this step does not prove the existence of a moving grid.
