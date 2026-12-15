# Building an integer frame and comparing ranks

The [selection argument](RankSelection.md) needs two distinct primes. The first, $q$, clears denominators. The second, $p$, compares ranks simultaneously for a finite list of tests. Here we construct the frame at $q$ and establish the input to that second choice, an estimate for **one expression at a time** over varying $p$.

## Choosing the first prime

A Witt coordinate has a row of at most $Q^{13}+1$ edges. There are at most $Q$ coordinates. Each edge can lose up to $J^6$ primes. Each of the at most $Q$ weight directions has a separate [exception bound](FirstPrimeBounds.lean#L34-L77), also at most $J^6$. Finally at most $2QJ$ primes divide $M$. The total loss is strictly below the available $J^9/2$ primes. See [the union argument](FirstPrime.lean#L81-L116), P.M17789 lines 103–176.

Only after choosing $q$ do we set

$$m=\left\lfloor\frac{J/Q^{13}-t^2}{\log q}\right\rfloor,\qquad
k_l=m\left(\lceil \tau_l Q^{13}\rceil+1\right).$$

Rounding down loses at most $\log q$, and $t^2+\log q\le J/Q^{60}$. Multiplying by at most $Q^{13}+1$ still loses less than one increment of $J/Q^{13}$. The extra increment in the definition of $k_l$ gives the [cap bounds](FirstPrimeBounds.lean#L121-L173) $\tau_l J\le k_l\log q\le2J$, P.M42109 lines 95–115.

## Coupling the endpoints

[The frame](IntegerSupply.lean#L36-L44) reads two integer variables per Witt coordinate. Their joint law is assumed to be a product of uniform boxes. Reducing the coordinates modulo $p^n$ and coupling to one uniform tuple costs at most $\sum_\alpha 2p^n\exp(-z_\alpha)$ in probability of any disagreement. Here $z_\alpha\ge t^2$ and $n\log p\le 11nt$. From $11n+20\le t$ and $\log J\le t$ each ratio $p^n/\exp(z_\alpha)$ is at most $J^{-2}$. [Summing](FrameSamples.lean#L64-L113) gives a bound of $J^{-1}$, which fits inside $J^{-1/2}$. This uses P.M40161 lines 167–184 and the [joint coupling](TupleCoupling.lean).

## From filtration distance to one rank comparison

The [motion argument](MovingCuts.md) supplies a regular global cut at an integer level $l$. At a good prime its filtration is within $\lambda/Q^{52}$ of the first residue family. Shearing replaces $(E_0,E_1)$ by $(E_0+zE_1,E_1)$, so any agreement of the original integer and residue samples persists. Multiplying the second component by a unit leaves this first family unchanged. Switching to the exact family costs at most another $\lambda/Q^{52}$. See [the comparison](RankCuts.lean#L129-L197), P.M88351 lines 67–194.

An admissible atom has a weight at least $1/2$. Its [diagonal Gram term](RankDensity.lean#L59-L87) alone gives variance $v\ge\kappa'/4\ge\lambda^2/12$. Hence $\sqrt{2\pi v}\ge\lambda/2$. With smoothing radius $r=\lambda/Q^{35}$ and distance $e\le2\lambda/Q^{52}$, the Gaussian estimate gives

$$2(e/r)^2+2r/\sqrt{2\pi v}\le 8/Q^{34}+4/Q^{35}\le Q^{-32}.$$

Moving from $l$ to the real threshold costs at most $2|l-\beta\sqrt{\kappa'}|/\lambda\le4/Q^4$. Thus the [total rank distance](RankAtoms.lean#L49-L67) at an atom is at most $5/Q^4$, P.M72146 lines 201–223.

## Why the tree costs only linearly many exceptions

The rank distance is $d(X,Y)=r(X\vee Y)-r(X\wedge Y)$. Monotonicity and the modular identity make both [lattice operations](RankReduction.lean#L37-L83) nonexpanding in either argument. Reduction can introduce a separate defect at each internal node. The degree estimate bounds the sum of those defects over primes, weighted by $\log p$. [Discarding](RankEvaluation.lean#L85-L122) the primes where one defect exceeds $Q^{-60}$ costs at most $J^6$ more primes at that node.

Each leaf costs $3J^6$ exceptional primes. A binary expression with $s$ leaves has $s-1$ internal nodes, so [induction](RankEvaluation.lean#L126-L153) gives a loss of at most $(4s-1)J^6$ and distance at most $5s/Q^4+(s-1)/Q^{60}$. For instance, three leaves cost eleven units of $J^6$. Rounding those eleven up to twelve gives the simpler per-leaf bound used in [selection](RankAtoms.lean#L70-L92), P.M99090 lines 158–171 and 199–202.

## Remaining inputs

[GridSupply](IntegerSupply.lean#L55-L64) still requires a grid with the endpoint box law, the arithmetic transfer estimates for edges and directions, the moving representatives, the fixed-vector and transport data, and the [arithmetic potential inequalities](PotentialEncoding.md) used to construct the tagged rank model. The [reduction laws](RankReduction.lean#L92-L112) and [Gaussian identities](RankCuts.lean#L35-L50) are explicit hypotheses about the geometry. The [last theorem](IntegerSupply.lean#L90-L98) also uses the earlier level and lift inputs. The coordinate experiment supplies locality and sampling once it is identified with the arithmetic model. The [local level model](LevelSystems.lean) interprets the first-family laws used for neutral weights.
