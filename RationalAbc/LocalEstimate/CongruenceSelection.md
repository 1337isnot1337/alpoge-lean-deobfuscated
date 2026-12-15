# Where does the selected cut come from?

The [path to the two endpoint comparisons](CongruenceWindows.md) uses a selection law. For each positive index $n$, divisor $u$ of $n$, and integer $G\ge0$, let $f(a)$ be the prime cost from the initial filtration cut at $a$ to the endpoint cut at $a-Gk$. The objective is to find an integer $a$ in any specified interval $(a_0,a_0+m]$ of positive integer length $m$ with
$$
m f(a)\le kD(y)-D(F(0))+J.
$$
Here $y$ is the source filtration, $F$ the path, and $D$ the global degree. The [selection theorem](CongruenceDegrees.lean#L137) supplies this argument under the hypotheses below.

## A local evaluation bound

Fix a prime $p$. Write $v_p$ for the exponent in a natural number. At level $R-j$ the available [expansion](CongruenceImage.lean#L49) controls local evaluation by the $j+1$ coefficients in the coordinate $X+n$ at the endpoint $F(n)$, whose interpolation parameter is $-n$. To bound the relative index, it suffices to put each contribution into the join of the target cut with the unit lattice shifted by $Gv_p(u)$. Two comparisons [prove this inclusion](CongruenceImage.lean#L63).

* If $i<G$, the term uses level $R-j-ik\ge R-j-Gk$. Antitonicity puts its cut inside the target cut. Shifting by the nonnegative $iv_p(n)$ only shrinks it.
* If $i\ge G$, divisibility gives $iv_p(n)\ge Gv_p(u)$. This contribution is inside the shifted unit lattice.

The triangle inequality for the local relative index now bounds the shifted index at this prime by the loss at evaluation. The global cost sums the real values of these indices weighted by $\log p$ over the prime divisors of $u$. This argument uses P.M66005 lines 42–102. Its [projection laws](CongruenceImage.lean#L28) remain inputs. The translated expansion follows under the additional reduction and coefficient hypotheses below.

## A telescoping sum

A word of length $j$ is a vector of $j$ polynomial coefficients. The admissible vectors form the intersection of the transformed step spaces in P.M91655 lines 28–29. The [degree data](CongruenceDegrees.lean#L60) use real sequences $d_j$ and $h_j$ for the word degree and the degree of the kernel of evaluation on words of length $j+1$. Their interpretation as degrees of the indicated spaces is external to this step. For every $j\ge0$ we assume summability and two inequalities from P.M88585 lines 32–46. Evaluation compares $d_{j+1}-h_j$ with the degree of the initial cut at $R-j$, accounting for the weighted prime losses. Multiplication bounds $h_j$ from above in terms of $d_j$. Combining them removes $h_j$. With $E(v)=v\log(2v)$, the [one-step estimate](CongruenceDegrees.lean#L94) bounds the loss over any finite set of primes, weighted by $\log p$, by
$$
d_j-d_{j+1}+\deg(F(0)_{R-j})+4E(2j+2).
$$

[Sum over $0\le j<2R$](CongruenceDegrees.lean#L107). The word terms give $d_0-d_{2R}$ and the cut terms give $-D(F(0))$. The first word degree is nonpositive. The terminal degree bound supplied from P.M40518 lines 88–94 costs $90R^2\log(2kR)$ in addition to $kD(y)$. For $k\ge1$ the [step errors](CongruenceDegrees.lean#L39) cost at most $96R^2\log(2kR)$. This explains the factor $186$ in P.M04268 lines 54–91. Under `Preconditions` at the [actual parameters](CongruenceSelection.lean#L153), $k=Q^{122}$ and $R=k\lfloor t^{b+16}\rfloor$, the combined error is at most $J$.

## Averaging on an arbitrary interval

The cost [vanishes off $(-R,R]$](CongruenceSelection.lean#L54). At or below $-R$ both cuts are top, and at integer levels $a\ge R+1$ the first cut is bottom. All costs are nonnegative, so the sum over any window is bounded by the sum over that fixed interval. Interchange the prime and level sums, apply the total bound at the prime divisors of $u$, and [choose a cut no worse than the average](CongruenceSelection.lean#L88). This is P.M80180 lines 9–83.

The resulting law fills the [selection field](CongruencePath.lean#L97) of a proposed path. It assumes the interpolation and degree data described above and the bounded endpoint filtrations. The construction of the arithmetic path and its comparison with the residue family remain separate.

## Where the translated expansion comes from

The interpolation parameter for path index $n$ is $-n$. In the local coordinate $X+n$, a coefficient of index $i$ contributes $n^i$ at zero. For example, a quadratic with translated coefficients $a,b,c$ evaluates to $a+nb+n^2c$. The [translation matrix](CongruenceCoefficients.lean#L26) has entry $\binom{j}{i}n^{j-i}$ for $i\le j$ and zero below the diagonal. It has [determinant one](CongruenceTransport.lean#L25) and agrees over $\mathbb Q$ with the [change of homogeneous coordinates](CongruenceCoefficients.lean#L31).

The [transport lemma](CongruenceTransport.lean#L51) takes a bound on the rational coefficient space in translated coordinates. At level $a$, the given bound puts coordinate $i$ in the step at $a-i(k-2)$. As $a-ik\le a-i(k-2)$, antitonicity puts it in the step at $a-ik$. Applying the translation again recovers the original space. The [reduction conditions](CongruenceTransport.lean#L40) pass this inclusion to the local coefficient space. To obtain the translated bound used by `Coefficients`, specialize to $a=R-j$, identify the reduced rational space with `words j` and match the reduced steps with the local cuts of $F(n)$ using `identify` and `embed`. These identifications are additional data.

Finally, [evaluation at zero after translation](CongruenceCoefficients.lean#L38) gives the row $(1,n,\ldots,n^j)$. The [row estimate](CongruenceCoefficients.lean#L52) reduces containment of the whole image to containment of the individual terms. Since $v_p(n^i)=iv_p(n)$, the assumed identification of integer multiplication with a lattice shift yields [the expansion used above](CongruenceCoefficients.lean#L87).

Both required inclusions [follow from monotonicity and an image inequality](CongruenceReduction.lean#L23). The latter must hold for all integral matrices between arbitrary finite index types. For coordinate products, apply it to each coordinate projection. For a translation, apply it to the integral inverse and then translate back. These comparisons only need the indicated inclusions, whereas P.M50779 lines 71–86 give equalities.

These are passages of P.M54162 and P.M66005. The rational estimate from P.M90125 lines 160–162, monotone reduction with the image inequality of P.M32461 lines 33 and 40–41, and the local action of integers remain hypotheses.

## From normalized interpolation to an arithmetic path

[Path.of_interpolation](InterpolatedPath.lean#L33) combines two uses of a single family $F$ in P.M04019 lines 114–203. It assumes regularity at all indices. Its coefficient and degree data supply [selection for every positive index](CongruencePath.lean#L97-L100) by [WordDegrees.select](CongruenceDegrees.lean#L137-L143). The hypothesis `atPoint` supplies a step-degree bound and a comparison to a residue tuple whenever the primitive point $(-n,1)$ has height $\log(\max(n,1))\le J^{3/2}$. The path uses only the indices $0\le n\le\exp(3J)$. Their [logarithmic heights](CongruenceErrors.lean#L28) are at most $3J\le J^{3/2}$ since $J\ge9$.

Write $d$ for the depth parameter `T.n`, $k=Q^{122}$, $e=\lambda/Q^{60}$ and $\varepsilon=J^{-1/2}$. Any $x\le -t^2$ works. In the application $x$ is the lower logarithmic scale minus the upper one. At index $n$ subtract $n$ times the entry at `(digit,true)` from the entry at `(digit,false)`. Assume the normalized comparison from P.M02979 lines 13–29 for $F(n)/k$ with the original weights at this updated tuple. [Returning to the original scale](CongruenceErrors.lean#L105) uses homogeneity of the witness family $\zeta$ and scales both its weights and the distance by $k$.

The [preconditions](../WitnessSelection.lean#L27-L35) include $d\le Q$, $100\le Q$, $Q^{200}\le t$, the [scale bounds](../RuleSizes.lean#L23-L27) $J,b\ge20$, $\log J\le t$, and the [witness identity](../SizeWitness.lean#L151) $\lambda=\lceil t^b\rceil$.

* **Distance.** The normalized estimate gives $e+1+\lambda\sqrt{d/k}$. Since $d\le Q$ and $Q\ge100$, the radical is at most $1/(10Q^{60})$. Also $Q^{61}\le t\le\lambda$ gives $e\ge100$, so the [total](CongruenceErrors.lean#L71) is at most $2e$.
* **Couplings.** The hypothesis applies to every coupling with failure probability at most $100\varepsilon-2k\exp(x)$. The [spacing estimate](CongruenceErrors.lean#L42) uses $x\le-t^2$, $k\le t$ and $\log J\le t$ to bound $k\exp(x)$ by $\varepsilon$. This leaves at least $98\varepsilon$.
* **Exceptional primes.** The bound $J^6+J^5$ is at most $2J^6$.

This supplies the comparison in the [path data](CongruencePath.lean#L93-L96). The normalized interpolation estimate and the [other hypotheses](InterpolatedPath.lean#L33-L55) remain to be furnished for the chosen tuple and path.

## From global degree to the degree of each step

Put $H=k=Q^{122}$ and $\rho=\lfloor t^{b+16}\rfloor$. P.M93939 lines 38–40 assign the interpolation family the [cost](NormalizedComparison.lean#L113)
$$
B=kD(y)+c_0(k\rho)^2\log(2Hk\rho)
$$
for source $y$. These parameters are positive by the preconditions. In the more general numerical lemma $H$ and $\rho$ may vanish and the formula uses Lean's convention $\log 0=0$.

The [normalized comparison](NormalizedComparison.lean#L126) starts from two estimates. For a test point of height $h$, assume the global degree of the output is at most $B+(k\rho)^2h$ as in P.M94647 lines 41–48. Also assume the local comparison in P.M56624 lines 17–32. Write $u=J^{1/20}$. The proof bounds $k\rho$ by $u^2$, $B$ by $u^{30}$ and the output degree by $u^{40}=J^2$. The added exceptional primes cost at most $u^{100}=J^5$. For the local error, each of the $d$ [tail differences](NormalizedComparison.lean#L37) of the two interlaced rows lies in $[0,1]$. Hence their weighted moments differ by at most $d\kappa$. Combining this with the exchange error bounds the normalized distance by $e+1+\lambda\sqrt{d/k}$.

The path needs a bound on **each cut**. Assume the global degree is the sum of the negated step degrees at integer levels in $(-R,R]$. All those terms are nonnegative by regularity. Outside the interval assume the endpoint laws and that top and bottom have degree zero. Then [one step costs at most the total](InterpolationDegrees.lean#L28). [Specializing the estimates](InterpolationDegrees.lean#L57) supplies the two bounds in `atPoint` when these hypotheses hold at every required test point.

## The exchange estimate at one prime

Fix a uniform label system $E$ and $k>0$ distinct residue nodes. At a node $N_i$, add $N_i$ times the second distinguished row to the first. More generally, at the test point the new first row is $\beta E_\alpha+\chi E_\gamma$, with $\beta$ a unit. The homogeneous coordinates are $(\chi,\beta)$, in the opposite order from the row coefficients. The affine query $q$ satisfies $q\bar\beta=\bar\chi$ in the prime field. The general lemma calls this query $s$. In the [arithmetic specialization](RawInterpolation.lean#L57), $s$ names the integer index instead, so $q=-s$ and $(\beta,\chi)=(1,-s)$.

These invertible changes preserve uniformity. The [Gram identity](IndexedEstimate.lean#L70) gives the same norm $r$ for the residue-family value at every node and for the target $z$. Call the exact interpolant $w$. The [indexed norm bound](IndexedEstimate.lean#L54) gives $\|w\|\le kr$. The exchange hypothesis gives $\langle w,z\rangle\ge kr^2-\mu$, where $\mu$ includes both the weighted moment difference and the exchange error. Using $\|z\|=r$, $\|w/k\|=\|w\|/k$ and $\langle w/k,z\rangle=\langle w,z\rangle/k$, the squared cone distance satisfies
$$
d(w/k,z)^2 \le r^2 + r^2 - 2(r^2-\mu/k) = 2\mu/k.
$$
If $d(x,w)\le\delta$, then $d(x/k,w/k)=d(x,w)/k$, so the [triangle inequality](IndexedEstimate.lean#L27) bounds $d(x/k,z)$ by $\delta/k+\sqrt{2\mu/k}$.

In the [local estimate](IndexedEstimate.lean#L80), the error is $\delta=ke_0+b$ from $k$ node errors of at most $e_0$ and an output error of at most $b$. The next step explains how to obtain the stability and node estimates under additional hypotheses.

## Which primes and which couplings work?

Assume $2k+8\le S.\mathrm{minPrime}$ and $2H<S.\mathrm{minPrime}$. As above, $\rho$ is the common radius at each node and $B$ is the interpolation cost `nodeBudget`. Write $\eta=S.\eta>0$. The local distance estimate needs two kinds of control.

* **At every node.** Start with a comparison at the source valid for all couplings of failure probability at most $p$, outside one exceptional set of cost $m$. At every prime in $S$, suppose each prescribed fibre value $u_{P,v}$ can be moved back to the reduced source by an isometry whose coordinate renaming agrees with the corresponding shear except with probability at most $\delta$. The [transport argument](NodeComparisons.lean#L43) gives a comparison at every node for every coupling of failure probability at most $p-\delta$. The cost stays $m$ because the original set was chosen before the node.
* **At the output.** Take distinct integer nodes $N_v$ of magnitude at most $H$ and a natural index $s$ with $-s\ne N_v$ for all $v$. For primes greater than $2H$ the nodes [remain distinct](InterpolationReduction.lean#L25). Primes dividing some $-s-N_v$ can put the test point on a node. If $\log(\max(s,1))+\log(H+1)\le T$, each such nonzero integer has absolute value at most $\exp T$. Together these divisors cost at most $2kT$. Suppose the nonnegative errors $\tau_P$ have weighted sum $\sum_P \tau_P\log P\le 2k\rho B$ on every finite set, and the squared output distance off the nodes is at most $4k\rho\tau_P$. [Discarding primes](InterpolationReduction.lean#L38) with $\tau_P>\eta$ costs at most $4k\rho B/\eta$ since each discarded prime contributes at least $\eta/2$ by the [lower bound for the logarithm of a prime](../SelectionExceptions.lean#L100). The resulting distance is bounded by $\sqrt{4k\rho\eta}$.

For the projective operator restricted to residues, assume the [four-point probe inequality](IndexedStability.lean#L21). It bounds the change of the interpolant by the sum of the input distances. [Passing to residue labels](IndexedStability.lean#L37) uses injectivity. Two distinct integer nodes could otherwise coincide modulo the prime.

At a prime satisfying both controls, [undo the shear](CongruenceCoupling.lean#L49) at the test point, then [apply a shear](CongruenceCoupling.lean#L28) at each node. This preserves the new tolerance $p-\delta$ and lets the [single-prime comparison](RawInterpolation.lean#L31) use a common sample. [Taking the union](InterpolationExceptions.lean#L29) gives the distance conclusion for the output scaled by $1/k$ of P.M56624 lines 17–32 at $(-s,1)$ within the allowed $m+4k\rho B/\eta+2(k+1)T$. The last $2T$ is spare because the second coordinate is a unit.

The final theorem takes the node estimate, output estimate and stability as inputs, together with the coordinate experiment, cone operations and exchange for the same interpolation model. It allows arbitrary integer $s$ and real $h$. For the output estimate above we specialize to $s\in\mathbb N$ and $h=\log(\max(s,1))$. The reduction-error sum and the squared-distance estimate are separate inputs. The estimate here supplies only the distance conclusion used by P.M02979.

## From individual cuts to both error estimates

Set $R=k\rho$. The following argument gives a sufficient choice of $\tau_P$ for the distance estimate. It uses the directed relative value at each level, so it does not recover the norm identity in P.M35098 lines 61–68.

The integer cuts in $(-R,R]$ are $R-j$ for $0\le j<2R$. The cut indexed by $j$ uses sections of order $e=j+1$. Let $\delta_{e,P}$ be a nonnegative penalty for reduction at this order and set
$$
\tau_P=\sum_{j=0}^{2R-1}\delta_{j+1,P}.
$$
A cut is a filtration step. For subspaces $U,V$ of valued lengths $\ell(U),\ell(V)$, the directed relative value $\operatorname{rel}(U,V)=\ell(U)-\ell(U\cap V)$ measures how much of $U$ is missed by $V$. Write $x$ for interpolation after reduction and $y$ for reduction after interpolation, represented as filtrations on the same lattice. Assume both have integral levels of radius $R$, equal first moments and directed cut errors
$$
\operatorname{rel}\bigl(x(R-j),y(R-j)\bigr)\le\delta_{j+1,P}.
$$
The [grid integral](CutReduction.lean#L36) sums these errors. Equality of first moments makes the absolute difference integral twice its positive part. The two levels lie in $[-R,R]$, so multiplying the absolute difference by $2R$ bounds its square. This gives $d(y,x)^2\le4R\tau_P$.

For the arithmetic sum, assume each section space has nonpositive degree $D_e$. For every finite set $F$ of primes suppose
$$
-kd + \sum_{P\in F}\delta_{e,P}\log P - 90R^2\log(2HR)\le D_e,
$$
where $d$ is the common node degree. For the coefficient $S.c_0$ in the size witness, write
$$
B=kd+S.c_0 R^2\log(2HR)
$$
for the [node budget](NormalizedComparison.lean#L113). If $S.c_0\ge90$, the [weighted sum](ReductionCost.lean#L46) of $\tau_P\log P$ on $F$ is at most $2RB$. For distinct nodes bounded by $H$ and $s\in\mathbb N$ with $-s$ off the nodes, the [combined result](ReductionCost.lean#L64) also requires $2H<S.\mathrm{minPrime}$ and $\log(\max(s,1))+\log(H+1)\le T$. It assumes the output distance equals the filtration distance at primes where the reduced labels are distinct and the query avoids them. The conclusion is the exceptional-set estimate from the preceding section.

## Where the penalties come from

For a constraint matrix $t$ and target subspace $\Lambda$, a section is a vector $u$ satisfying $tu\in\Lambda$. On the product of the full coordinate space and $\Lambda$, the matrix $[t\mid-I]$ has kernel $\{(u,tu):tu\in\Lambda\}$. The first projection [recovers the section space](SectionKernel.lean#L38) with [zero kernel](SectionKernel.lean#L48). Thus, when the domain length is preserved, [rank-nullity](SectionKernel.lean#L67) converts loss of image length to gain in section length.

Field reduction maps the old section space [into the new one](SectionSpecialization.lean#L41). The same image inclusion for the evaluation row places the evaluation of the reduced sections inside the reduction of their old evaluation. Consequently [one finite graph penalty](SectionSpecialization.lean#L66) bounds the directed relative value after evaluation. There is no second charge for the evaluation row. Here $\delta$ is any finite upper bound for the field-level relative value, which is itself finite. To take $\delta$ from an integral model requires the additional comparison of P.M32461 lines 60–68. The next section identifies the matrix evaluations with the two filtration cuts.

The [degree estimate](SectionGraph.lean#L47) takes the finite-prime degree inequality, the matrix height estimate, the projection bound, the image rank bound $2R$ and nonpositive image degree as hypotheses. For $1\le R,H$ and $e\le3R$, the matrix term contributes at most $6R^2\log(2HR)$. The projection error has argument $e+2R$. The two height errors have argument $e+4R$ from the sum of the domain and target dimensions. Each argument is at most $7R$, and each error [costs at most](SectionGraph.lean#L24) $28R^2\log(2HR)$. This gives $6+3\cdot28=90$. [Applying these bounds](SectionGraph.lean#L73) at every active order produces the required section costs. For $H=k$ and $R>0$, the [empty prime set at order $2R$](SectionGraph.lean#L94) gives the terminal inequality in `WordDegrees` if its degrees are those of these sections.

## How a section space computes a filtration cut

Here take $k$ distinct integer nodes $N_i$, common radius $\rho$, $R=k\rho$ and a query $q=-s$ away from the nodes for $s\in\mathbb N$. Work over $\mathbb Q$ and over the chosen field of characteristic $P$, assuming the reduced nodes remain distinct and avoid $q$. The construction uses the finite affine case of P.M24916, P.M49581 and P.M35098.

The [columns at node $n$](SectionRows.lean#L26) are the coefficients of $(X-n)^j$. The change of basis is upper triangular with diagonal one, so its inverse is integral. For a vector polynomial of degree below $e$, [read the first $2\rho$ local coefficients](SectionRows.lean#L57), padding by zeros if needed. The $j$-th coefficient must lie in the input filtration at $\rho-j$. For later indices $j\ge2\rho$, the hypothesis `IntegralLevels` makes the allowed space full at all levels at most $-\rho$. Thus the [space of sections](SectionRows.lean#L77) is the preimage of the product of the allowed spaces under this matrix. Write it as $A_e$. At level $R-j$, the [query step](SectionCuts.lean#L36) is the evaluation of $A_{j+1}$ at $q$. This uses the equality of evaluated coefficient and constraint spaces away from the nodes. For the [bounds at the two ends](SectionLevels.lean#L23), level $R+1$ uses order zero and gives the zero step. At level $-R$, evaluation at order $2R+1$ is surjective even at a node.

### Why the first moments agree under the reduction laws

Write $M=\ell(\top)$ for the total value on one coordinate. Here $\ell$ denotes the valued length on subspaces. The first moment of a filtration $x$ integrates $\ell(x(a))-M\mathbf 1_{a\le0}$ over real levels $a$. In the [integer-step formula](../IntegralMoment.lean#L35), this reduces to a finite sum with correction $-RM$.

1. At node $n$, [multiplication by $X-q$](SectionMultiplication.lean#L65) sends $u_i$ to $u_{i-1}+(n-q)u_i$, with missing entries read as zero. Each allowed subspace contains its predecessor. Thus multiplication preserves the conditions and [triangular elimination](SectionDivision.lean#L21) recovers them because $n-q$ is invertible.
2. In the basis at $q$, the same multiplication just shifts coefficients up one position. This describes the unconstrained kernel of evaluation. Applying [division at every node](SectionDivision.lean#L66) from step 1 then identifies $A_j$ with the kernel on $A_{j+1}$. By [rank-nullity](SectionNullity.lean#L88), the length of the step at $R-j$ equals $\ell(A_{j+1})-\ell(A_j)$.
3. At order $2R$, vanishing of all the scalar rows forces divisibility by $\prod_i(X-N_i)^{2\rho}$, of degree $2R$. The [square matrix is injective](SectionHermite.lean#L59), hence invertible. A right inverse also [gives surjectivity on vector coefficients](SectionHermite.lean#L94). Distinctness gives coprime factors here and was also used to count the nodes in the query formula. The terminal length calculation only needs surjectivity.
4. The jump formula holds at every natural index. Only $j=0$ through $2R-1$ enter the sum. The initial length is zero. At the last order, [the section has the length of the product space](SectionMoments.lean#L27). Hence the first moment plus $R$ times the total value is that length. [Reduction of the product](SectionProducts.lean#L69) follows from reduction of each input step, by integral coordinate inclusion and projection. Assume that the reduced output steps agree at every real level with the reductions of the original steps. Preservation of length and total value then gives [equal first moments](SectionMoments.lean#L64) for the filtration interpolated from reduced inputs and the reduction of the original interpolated filtration.

For example, for one node $n$ and $\rho=1$ a linear polynomial $a+bX$ has local coefficients $(a+bn,b)$. At $q$ it evaluates to $(a+bn)+(q-n)b$. When $q-n$ vanishes in the residue field, evaluation loses its dependence on the second local coefficient. This illustrates the reason for excluding such primes before dividing.

The [comparison of evaluated steps](SectionCuts.lean#L60) charges the graph penalty once per order. Together with equality of moments this gives the [squared-distance estimate](SectionComparison.lean#L53) of P.M35098. The [good-prime argument](SectionComparison.lean#L93) from P.M70770 takes realization of the filtrations, the field reduction laws, the graph penalty bounds and the section costs as inputs. Its conclusion supplies the output comparison used in the [distance argument](InterpolationExceptions.lean#L29) for P.M56624 lines 17–32.

## Computing the section costs from degree laws

Write $D$ for the degree function on rational subspaces, $\lambda_P(t,S)$ for the integral loss at a prime $P$ and $tS$ for the image of a rational subspace $S$ by an integral matrix $t$. The [matrix defect](SectionDegree.lean#L35) in P.M69642 is
$$
D(S)-D(S\cap\ker t)-D(tS)+\sum_P\log(P)\,\lambda_P(t,S).
$$
The [degree laws](SectionDegree.lean#L42) are assumptions about admissible subspaces. They include normalization, closure, nonpositive degrees, finiteness of the weighted sum in the extended nonnegative reals and upper bounds for the defect. Since $\log P>0$, finiteness of the sum rules out [any infinite individual term](SectionDegree.lean#L65). After conversion to real values, [any finite subsum](SectionDegree.lean#L72) is bounded by the full sum.

For an integral node filtration $z$, the [filtration degree](SectionNodeDegree.lean#L30) is $-\int D(z(a))\,da$. The full and zero spaces have degree zero. Thus only levels in $(-\rho,\rho]$ contribute, and each integer contributes once. With [admissibility and additivity for coordinate products](SectionNodeDegree.lean#L23), the [degree of the product of node conditions](SectionNodeDegree.lean#L69) is minus the sum of the filtration degrees. This is $-kd$ when each node has degree $d$.

For $|n|\le H$ with $H\ge1$, [Taylor expansion](SectionHeight.lean#L21) gives the inverse matrix at node $n$ by replacing $n$ with $-n$. Its entry in row $i$, column $j$ is $\binom{j}{i}n^{j-i}$ for $i\le j$, and zero otherwise. Thus its absolute value is at most $(2H)^j$ and the [whole graph matrix](SectionHeight.lean#L56) has entries bounded by $(2H)^{e-1}$ at positive order $e$.

Applying the finite bound to projection with the empty set of primes gives the [projection estimate](SectionDegree.lean#L97). The [section costs](SectionCharges.lean#L24) now follow from the height law, the projection estimate and the bound on image length from total value one. To use these costs in the distance estimate the [comparison for integral matrices](SectionCharges.lean#L62) must still be provided. The comparison bounds the field-level loss by $\lambda_P$ and is the additional hypothesis from P.M32461.
