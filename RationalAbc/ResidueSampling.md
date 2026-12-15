# Why a uniform residue can track the integer sample

The [sampling requirement](SizeLifts.lean#L20-L23) asks for a map on the **same probability space** as the integer sample. For every real size $z$ and every natural $q\ne 0$, there must be a uniform residue $E$. When $z\ge 0$, the chance that $E$ disagrees with the reduction of the integer sample must be at most $2q/e^z$. There is no primality assumption. The conclusion for $z<0$ asks only for uniformity.

The [proof](ResidueSampling.lean#L163-L179) separates two questions. How close are the distributions? Can we arrange that closeness as pointwise agreement outside a small exceptional set? Independent samples would generally fail the second test, even if the two distributions coincide.

## Build a common finite experiment

The [sample space](CoordinateExperiment.lean#L24-L42) has one independent coordinate for each $(n,\ell)\in\mathbb N^2$. Its value is uniform on $\{0,\ldots,n+1\}$. The second index supplies arbitrarily many copies of each alphabet. A local function depends on a finite set of these coordinates, even when its codomain is infinite.

For a finite coordinate set $I$, [restriction and extension](CoordinateExperiment.lean#L44-L67) read those coordinates and fill the rest with zeros. Any function depending only on $I$ is unchanged by this round trip. The [finite marginal](CoordinateExperiment.lean#L69-L101) gives each assignment to $I$ probability
$$
\prod_{(n,\ell)\in I}\frac1{n+2}.
$$
Taking the union of two supports makes both observations functions of one finite uniform draw. No independence of the two observations is required.

To [draw uniformly](CoordinateExperiment.lean#L111-L136) from a set with $q\ge 2$ elements, choose a coordinate $(q-2,\ell)$ and relabel its values by an equivalence. Choosing a fresh $\ell$ avoids any prescribed finite support. For $q=1$ the empty product already has one outcome. For the [centered integer sample](CoordinateExperiment.lean#L138-L166), take $q=2\lfloor e^z\rfloor+1$ and $\ell=0$, then subtract $\lfloor e^z\rfloor$ from the representative. The assumption $z\ge 0$ guarantees $q\ge3$.

These calculations [prove the six experiment laws](CoordinateExperiment.lean#L174-L193). The [concrete sampling theorem](CoordinateExperiment.lean#L201-L205) has only the numerical arguments $z,q$ and the requirement $q\ne0$.

## Count the missing ends of the box

Let $M=\lfloor e^z\rfloor$ and $k=\lfloor M/q\rfloor$. The [centered coordinate](ResidueSampling.lean#L125-L141) gives the uniform law on $[-M,M]\cap\mathbb Z$. Compare it with the uniform law on
$$
I=[-qk,qk+q)\cap\mathbb Z.
$$
For each $a\in[-k,k]\cap\mathbb Z$ and $b\in[0,q)\cap\mathbb Z$ there is exactly one integer $qa+b$ in $I$ with that quotient and remainder. Thus [dividing the aligned interval](UniformRemainders.lean#L195-L244) yields a product of uniform laws. Also $k=\lfloor e^{z-\log q}\rfloor$, which explains the smaller box in the quotient.

Write $M=qk+r$ with $0\le r<q$. The original interval loses $r$ integers on the left and gains $q-1-r$ on the right when replaced by $I$. The [finite-set estimate](UniformRemainders.lean#L40-L72) allows $q$ points on each side and controls the different denominators. For the [event-supremum distance](SampleBox.lean#L24-L27) this gives
$$
d(\mu_{[-M,M]},\mu_I)\le \frac{2q}{2M+1}\le\frac{2q}{e^z}.
$$
[Mapping to an event preimage](SampleBox.lean#L145-L152) cannot increase this distance. The [remainder estimate](UniformRemainders.lean#L269-L274) follows by projection.

For example, take $e^z=10$ and $q=3$. The original integers run from $-10$ to $10$ and the aligned interval runs from $-9$ to $11$. Both have 21 integers. Each has seven representatives of each residue. The true discrepancy is zero here, while the estimate permits $6/10$.

## Align the actual maps

The [finite matching lemma](FiniteCoupling.lean#L38-L74) minimizes the number of disagreements between $f(x)$ and $g(e(x))$ over permutations $e$ of a finite uniform experiment. On the bad set $D$, no second value $g(e(x))$ can equal any first value $f(y)$ with $y\in D$. Swapping $e(x)$ and $e(y)$ would otherwise repair at least one mismatch without damaging any good point. The event $B=f(D)$ therefore satisfies
$$
\Pr[f\ne g\circ e]=\Pr[f\in B]-\Pr[g\in B].
$$
[Reading the first map through the inverse permutation](ResidueSampling.lean#L73-L90) preserves its uniform law and leaves the second map fixed. [Casting representatives back to residues](ResidueSampling.lean#L145-L159) lets us use the distribution comparison proved above. Finally the code wraps one residue in a function indexed by Unit to match the family type.

## What if several coordinates must agree?

For a finite family of local integer maps $Z_i$ and one nonzero modulus $q$, write $R_i=Z_i\bmod q$ with values in $[0,q)\cap\mathbb Z$. Let $U$ be the product of the uniform laws on this interval. The [tuple theorem](TupleCoupling.lean#L142-L148) supplies a jointly uniform tuple $E$ with
$$
\Pr[\exists i,\ E_i\ne (Z_i : \mathbb Z/q\mathbb Z)] = d(\operatorname{Law}(R),U).
$$
Every such tuple satisfies the [lower bound](TupleCoupling.lean#L110-L120). If an event contains the first tuple and omits the second, the tuples must disagree. To [attain equality](TupleCoupling.lean#L122-L140), apply the finite matching lemma to tuple values. The [representative calculation](TupleCoupling.lean#L82-L108) identifies the target law on integer tuples. The [Unit specialization](TupleCoupling.lean#L150-L162) recovers the original single-sample bound.

For example, take $q=2$ and let both $Z_1$ and $Z_2$ equal the same fair bit. Each marginal is uniform. The pair gives all its mass to the diagonal, which has probability $1/2$ under the uniform product. The variation distance is exactly $1/2$, since the two diagonal points each have excess mass $1/4$. Every jointly uniform pair therefore mismatches in at least one position half the time or more. Taking $E_1=Z_1$ and $E_2$ an independent fair bit realizes the minimum.

## Source correspondence and remaining inputs

* Project 11 P.M66599 lines 12–99 and P.M74467 lines 12–273 have full drafts in [SampleBox](SampleBox.lean#L29-L124) and [UniformRemainders](UniformRemainders.lean#L20-L290). The first also uses P.M02194 lines 14–15 and translates the variation results of P.M60024 lines 36–119.
* [FiniteCoupling](FiniteCoupling.lean#L22-L74) follows P.M63189 lines 13–16, P.M17797 lines 103–109 and P.M12605 lines 35–67. P.M12605 lines 70–85 extend a permutation to the ambient coordinates. We only need to precompose one finite map with the inverse permutation.
* [CoordinateExperiment](CoordinateExperiment.lean#L24-L193) specializes P.M64137 lines 13–49 and P.M27058 lines 13–29, 73–74. The finite marginal argument uses P.M17797 lines 15–27, 50, 89–101, 116–124, P.M60024 lines 14–18, P.M74183 lines 13–16 and P.M13429 line 88. Fresh coordinates use P.M70893 lines 28–46. The conversion to residues uses P.M32900 lines 30–34 and P.M11481 lines 14–22. We use the evaluation marginal directly. P.M84161 lines 17, 30–31, 202–203 define and localize the integer sample.
* [TupleCoupling](TupleCoupling.lean#L20-L162) follows P.M17797 lines 55–60, P.M60024 lines 121–135, P.M19073 lines 32–49, P.M43777 lines 14–85 and P.M48730 lines 42–50. The direct [centered law](ResidueSampling.lean#L125-L141) implies the zero variation estimate of P.M48730 lines 19–40. The remaining sections of these source modules are outside this argument.
* The [size construction](CoordinateExperiment.lean#L207-L218) applies to a model whose [four experiment fields](ResidueSampling.lean#L183-L191) are the ones constructed here. Its remaining inputs are the height bound, arithmetic supply, degree nonnegativity, level lift estimate, first-family laws and exchange. Identifying these four fields for a proposed arithmetic model is still necessary. The same identification gives [closure under postcomposition](CoordinateExperiment.lean#L220-L226), used again when selecting primes.
