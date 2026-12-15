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

Put $H=k=Q^{122}$ and $\rho=\lfloor t^{b+16}\rfloor$. P.M93939 lines 38–40 assign the interpolation family the [cost](NormalizedComparison.lean#L117)
$$
B=kD(y)+c_0(k\rho)^2\log(2Hk\rho)
$$
for source $y$. These parameters are positive by the preconditions. In the more general numerical lemma $H$ and $\rho$ may vanish and the formula uses Lean's convention $\log 0=0$.

The [normalized comparison](NormalizedComparison.lean#L229) starts from two estimates. For a test point of height $h$, assume the global degree of the output is at most $B+(k\rho)^2h$ as in P.M94647 lines 41–48. Also assume the local comparison in P.M56624 lines 17–32. Write $u=J^{1/20}$. The proof bounds $k\rho$ by $u^2$, $B$ by $u^{30}$ and the output degree by $u^{40}=J^2$. The added exceptional primes cost at most $u^{100}=J^5$. For the local error, each of the $d$ [tail differences](NormalizedComparison.lean#L37) of the two interlaced rows lies in $[0,1]$. Hence their weighted moments differ by at most $d\kappa$. Combining this with the exchange error bounds the normalized distance by $e+1+\lambda\sqrt{d/k}$.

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
for the [node budget](NormalizedComparison.lean#L117). If $S.c_0\ge90$, the [weighted sum](ReductionCost.lean#L46) of $\tau_P\log P$ on $F$ is at most $2RB$. For distinct nodes bounded by $H$ and $s\in\mathbb N$ with $-s$ off the nodes, the [combined result](ReductionCost.lean#L64) also requires $2H<S.\mathrm{minPrime}$ and $\log(\max(s,1))+\log(H+1)\le T$. It assumes the output distance equals the filtration distance at primes where the reduced labels are distinct and the query avoids them. The conclusion is the exceptional-set estimate from the preceding section.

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

Write $D$ for the degree function on rational subspaces, $\lambda_P(t,S)$ for the supplied local loss at a prime $P$ and $tS$ for the image of a rational subspace $S$ by an integral matrix $t$. The [matrix defect](SectionDegree.lean#L35) in P.M69642 is
$$
D(S)-D(S\cap\ker t)-D(tS)+\sum_P\log(P)\,\lambda_P(t,S).
$$
The [degree laws](SectionDegree.lean#L42) are assumptions about admissible subspaces. They include normalization, closure, nonpositive degrees, finiteness of the weighted sum in the extended nonnegative reals and upper bounds for the defect. Since $\log P>0$, finiteness of the sum rules out [any infinite individual term](SectionDegree.lean#L65). After conversion to real values, [any finite subsum](SectionDegree.lean#L72) is bounded by the full sum.

For an integral node filtration $z$, the [filtration degree](SectionNodeDegree.lean#L30) is $-\int D(z(a))\,da$. On one coordinate the full and zero spaces have degree zero by assumption. The integral-level condition gives the full space at and below $-\rho$ and zero above $\rho$. Thus only levels in $(-\rho,\rho]$ contribute, and each integer contributes once. With [admissibility and additivity for coordinate products](SectionNodeDegree.lean#L23), the [degree of the product of node conditions](SectionNodeDegree.lean#L69) is minus the sum of the filtration degrees. This is $-kd$ when each node has degree $d$.

For $|n|\le H$ with $H\ge1$, [Taylor expansion](SectionHeight.lean#L21) inverts the [matrix with columns](SectionRows.lean#L26) $(X-n)^j$ by replacing $n$ with $-n$. Thus the inverse has columns $(X+n)^j$. Its entry in row $i$, column $j$ is $\binom{j}{i}n^{j-i}$ for $i\le j$, and zero otherwise. Thus its absolute value is at most $(2H)^j$ and the [whole graph matrix](SectionHeight.lean#L56) has entries bounded by $(2H)^{e-1}$ at positive order $e$.

Applying the finite bound to projection with the empty set of primes gives the [projection estimate](SectionDegree.lean#L97). For the graph matrix $[t\mid -I]$, adjoining the full first factor preserves degree. The assumptions make the image admissible with nonpositive degree. Its length is at most $2k\rho$ by normalization. Combining these facts with the finite-prime bound and the height law gives the [section costs](SectionCharges.lean#L24) for any admissible $\Lambda$ of degree $-kd$.

In [the application](SectionComparison.lean#L93), take $\Lambda$ to be the product of the rational node conditions and supply the [comparison for integral matrices](SectionCharges.lean#L62) at each selected prime. This extra assumption from P.M32461 bounds the field-level relative value by $\lambda_P(t,S)$ for every integral matrix and every rational subspace. Admissibility of the graph domain ensures that converting this upper bound to a real number and back preserves it. The estimate uses $90\le S.c_0$ to absorb the coefficient $90$, while $2H<S.\mathrm{minPrime}$ keeps the reduced node labels distinct.

## What zero evaluation pays for

Given a rational jet at $-s$ with distinct integer nodes of size at most $H$, the [degree criterion](SectionArithmetic.lean#L24) controls a specified distance at primes in $S$. It assumes the query avoids the nodes, admissibility and equal node degrees, the degree laws, field realizations and a comparison of field and integral image losses. With $c_0\ge90$, $H\ge1$, $2H<P_{\min}$ for the [witness lower bound](../SizeWitness.lean#L84) and $T\ge\log(\max(s,1))+\log(H+1)$, it gives distinct residue labels and distance at most $\sqrt{4k\rho\eta}$ outside an exceptional set of cost at most $4k\rho B/\eta+2(k+1)T$, with $B$ the [node budget](NormalizedComparison.lean#L117).

Now take $s=0$, $R=k\rho>0$ and $H=k$. To pay for the shift between levels in the selection argument, write $S_e$ for the [sections of length $e$](SectionZero.lean#L36) and $V_e$ for [those in $S_{e+1}$ vanishing at zero](SectionZero.lean#L40). The [division lemma](SectionZero.lean#L43) gives $V_e=X S_e$. Multiplication by $X$ inserts an initial zero. [Projection onto the tail](SectionZero.lean#L51) sends $V_e$ onto $S_e$ with zero kernel, and its matrix has entries bounded by one. Applying the height law to this projection gives the [degree bound](SectionZero.lean#L64) with [word error](CongruenceDegrees.lean#L27)
$$
D(V_e)\le D(S_e)+2 E(2e+1),\qquad E(m)=m\log(2m).
$$
This recovers the estimate of P.M88585:32–40 for these sections. The archive uses a splitting identity with a division estimate.

The [defect bound](SectionZero.lean#L81) controls evaluation at zero on $S_{e+1}$. Its kernel is $V_e$ by definition. For distinct nodes avoiding zero, [the image calculation](SectionCuts.lean#L36) identifies the image with the query step at $R-e$. Write $d_a$ for the degree of that step at level $a$ and $\lambda_{e,P}$ for the [loss of the evaluation row](SectionWords.lean#L60). Combining these facts gives
$$
D(S_{e+1})-D(V_e)-d_{R-e}+\sum_P\log(P)\lambda_{e,P}\le 2E(e+2).
$$
[Summability](SectionWords.lean#L45) follows from finiteness of the weighted sum in the extended nonnegative reals. The [assembly of word degrees](SectionWords.lean#L70) supplies the per-length estimates in [WordDegrees](CongruenceDegrees.lean#L60). It needs the distinctness, node, degree and admissibility assumptions above, plus identifications of the initial filtration degree, step degrees and row losses.

After [restricting to finitely many primes](CongruenceDegrees.lean#L94), [summing over $0\le e<2R$](CongruenceDegrees.lean#L107) telescopes the section degrees. The step degrees sum to minus the [degree of the zero-query filtration](SectionWords.lean#L26), since $R-e$ visits every integer in $(-R,R]$ once.

## Moving the query with Hasse derivatives

The calculation in P.M66005:10–40 uses a projective estimate at shift $i(k-2)$ and weakens it to shift $ik$ for $k\ge 2$. A larger shift gives a lower level, hence a larger allowed subspace by antitonicity. The affine argument here proves the bound at $ik$ directly. It leaves the sharper projective estimate open in this route.

Set $R=k\rho$. For $k$ finite nodes $N_v$, let $D^{[i]}f$ denote the coefficient of $Y^i$ in $f(X+Y)$. The [cleared derivative](SectionHasse.lean#L53) is
$$
T_i f=\left(\prod_v(X-N_v)^i\right)D^{[i]}f.
$$
For $e>0$ and input degree below $e$, we reserve length $e+ik$, meaning output degree below that bound. This allows slack. For a nonzero derivative, differentiation alone lowers the degree by at least $i$, so the degree is even below $e+i(k-1)$. At any node, [clearing the linear factor](SectionHasse.lean#L38) ensures that divisibility by $(X-N_v)^a$ persists for every $a$. Equivalently, the [matrix in local coordinates](SectionColumns.lean#L51) has no entries in rows $r<a$ of column $a$. Row $r$ therefore uses only the first $r+1$ input coefficients. Their allowed subspaces are nested, which is why [the constraints persist](SectionTranslated.lean#L24).

At an off-node query $q$, [evaluation of $T_i f$](SectionColumns.lean#L64) gives the $i$-th Taylor coefficient at $q$ multiplied by $\prod_v(q-N_v)^i\ne0$. For example, over $\mathbb Q$ at nodes $1,2$ and $q=-1$, $f=a+bX$ gives $T_1f=(X-1)(X-2)b$ and $(T_1f)(-1)=6b$. The construction reserves length $2+2=4$ even though the actual degree is at most two. In general, starting at length $j+1$ gives the [coefficient bound](SectionTranslated.lean#L53) at level $R-j-ik$.

For $q=-n$, the translated basis consists of powers of $X+n$. Its integral change of basis has determinant one. The [transport to a local lattice](SectionTransport.lean#L27) uses the reduction laws for coefficient boxes and invertible integral matrices. The [prime realization](SectionLocal.lean#L27) still supplies the local projection, reduction, identification of steps, action of positive integers and agreement of row losses. Assume that all queries use the same admissible box of constraints, that nodes are distinct and avoid every query, and that the degree laws hold. Then Lean derives [the coefficient inputs](SectionLocal.lean#L52), including the translated inclusion and finiteness of the loss at zero.

Finally [selection from jets](SectionSelection.lean#L27) uses the coefficient inclusions for all jets and identifies the loss at zero with the evaluation loss in the global sum. The $k$ distinct integer labels of magnitude at most $k$ avoid every $-n$ for $n\ge0$, so they permute $1,\ldots,k$. At $k=Q^{122}$ and $\rho=\lfloor t^{b+16}\rfloor$, the witness bounds give the selection field of [Path](CongruencePath.lean#L97) for every positive path index $i$, divisor $u$ of $i$, shift parameter $g$ and positive interval length $m$. This step also assumes admissible node steps, a common filtration degree, agreement of the initial filtration and step degrees, antitone steps and endpoint bounds. The low endpoint holds at every query, the high endpoint only at zero. The other fields of the path are separate.

## Bounding a single cut at the moving query

The estimate in P.M94647 lines 41–62 invokes P.M69642 lines 90–91, a bound on the degree of an entire output filtration for general projective inputs. In the application at P.M04019 lines 148–166 it suffices to bound one integer step at a time, provided its degree agrees with that of the corresponding step of a given affine jet. The general law remains a separate question.

Take $q=-s$, $h=\log(\max(s,1))$, $R=k\rho$ and $B=kd+c_0R^2\log(2HR)$, the [node budget](NormalizedComparison.lean#L117) for common node degree $d$. Assume $c_0\ge90$ and $H\ge1$. Let $S_{j+1}$ be the [constrained sections](SectionCharges.lean#L24) of length $j+1$, and write $E(m)=m\log(2m)$ for the [word error](CongruenceDegrees.lean#L27). For distinct nodes away from $q$, [evaluation](SectionCuts.lean#L36) sends $S_{j+1}$ onto the jet step $x(R-j)$. Its row has entries $1,q,\ldots,q^j$ bounded in absolute value by $\exp(jh)$. The image has length at most one. Apply the [matrix height law at the empty prime set](SectionQuery.lean#L39) and use nonpositivity of the kernel degree to get
$$
-D(x(R-j)) \le -D(S_{j+1}) + jh + 2E(j+2).
$$
The graph estimate with empty correction set bounds the first term by $B$. For $0\le j<2R$, $(R-1)^2\ge0$ gives $j\le2R-1\le R^2$. Also $j+2\le4R$, so $2E(j+2)\le4(j+2)^2\le64R^2$ by $\log u\le u$ for positive $u$.

The [numerical lemma](NormalizedComparison.lean#L130) bounds $B+R^2h+64R^2$ by $J^2$ under the witness and size hypotheses. The [cut estimate](SectionQuery.lean#L68) covers every integer level $c$. It uses the row bound for $-R<c\le R$ and zero degrees of the top and bottom spaces on the two tails. For $R=0$ only the tails occur.

[Combining the degree and distance estimates](SectionPoint.lean#L30) uses $H=k=Q^{122}$ and the same rational jet $E_0$ in both calculations. At primes $P\in S$ where the labels remain distinct and $-s$ avoids them modulo $P$, the realization hypothesis supplies a field jet $E$ and a filtration $w$ with the reduced steps of $E_0.x$. It identifies the distance between the reduction of $y$ and the chosen interpolation of residue inputs with $\operatorname{dist}(w,E.x)$. This identification, the node comparisons, exchange, stability and the general field loss inequality are assumptions. The numerical lemma allows $J^5$ for the additional exceptions in the degree criterion, on top of $J^6$ for node comparisons.

For the [indexed affine operation](../AffineInterpolation.lean#L85), assume the [integral jet formula](PrimeScaling.lean#L35) for the chosen interpolation and agreement of reduction with the input steps. The [residue construction](SectionResidues.lean#L27) embeds the distinct residue labels into the projective line, extends the input by zero and uses the formula to obtain a jet. The proof chooses the interpolated value as its output. The conclusion records only the distance equality and step agreements. In particular, the second witness is the supplied $w$, and its agreement with the reduced steps of the rational output at $q$ is carried through unchanged.

The [stability argument](IndexedStability.lean#L37) bounds the resulting output distance by the sum of the input distances. It assumes the [four-point inequality](../SharpProbe.lean#L25) bounding a mixed difference of the probe by a product of distances, agreement of the fibre operations with the [metric cone](../SingleExchange.lean#L183) and its addition, and preservation of local maps under postcomposition. The exchange estimate for this same interpolation is a separate input.

## One exceptional set for all nodes

The earlier [transport argument](NodeComparisons.lean#L43) accepts prescribed fibre values and a choice of isometries and renamings at each prime. Here the box law produces one permutation per node before any prime is chosen. The resulting fibre values are reductions of global objects assigned to these permutations.

Assume the integer tuple $Z$ has the [exact product box law](../FrameSamples.lean#L30) at logarithmic scales $z$. The shear at node $N_v$ adds $N_v$ times row $\gamma$ to a distinct row $\alpha$. This is written as `undo Z α γ (-N v)` because `undo` subtracts its parameter.

First consider any translation of row $\alpha$ independent of that row, bounded by $B$ in magnitude on the ideal box. Apply the same translation to the tuple law and to the product law. Total variation contracts under this common map, so any initial discrepancy $\pi$ still bounds the discrepancy of the translated laws. Only for the product law do we discard [the null complement of the box](BoxShear.lean#L72). [Conditioning on all other rows](BoxShear.lean#L82) gives a [one-dimensional translation bound](../UniformRemainders.lean#L175) of $2B/\exp(z_\alpha)$. The triangle inequality now bounds the distance from the translated tuple law to the original product law by $\pi+2B/\exp(z_\alpha)$.

For [the shear](BoxShear.lean#L132), take $B=|N_v|\exp(z_\gamma)$. Here $k$ counts the nodes and bounds each $|N_v|$. With $\pi=0$, [matching the two laws](BoxNodeShift.lean#L26) supplies a [permutation of sample outcomes](BoxNodeShift.lean#L55) with probability at most $\delta=2k\exp(z_\gamma-z_\alpha)$ of a mismatch in **any** coordinate. The permutation depends on the node. It can be chosen before the prime and residue test.

Given a coupling to that node shear with error at most $p-\delta$, [pull it back](BoxNodes.lean#L29) using the inverse permutation. The new coupling has error at most $p$ by the union bound. For [simultaneous node comparison](BoxNodes.lean#L46), assume an assignment $r\mapsto y_r$ of global objects to permutations. At every prime in the witness, the distance for $y_r$ against any uniform residue test must equal the distance for $y$ against the test precomposed with $r^{-1}$. This identity is assumed whenever both directions reindex, though the proof uses only the chosen permutations. No group action laws are imposed. One `CloseOn` estimate for $y$ now controls all nodes on the same good primes because it applies to every admissible coupling there. Constructing such an assignment and matching the steps and degrees of $y_r$ to the interpolation inputs remain separate requirements.

## Using one family of jets for the whole path

[Path.of_estimates](PathEstimates.lean#L26) isolates two tasks in P.M04019 lines 137–203. For each $i$ with logarithmic height at most $J^{3/2}$, bound the step degrees and compare the normalized output with the residue samples. For every positive $i$, including indices beyond this height range, select an affordable shift in any requested interval. The earlier [word-based adapter](InterpolatedPath.lean#L33) supplies selection from explicit coefficient and degree data.

[Path.of_jets](JetPath.lean#L51) supplies both estimates from rational jets $E_i$ with query $-i$. Every $-i$ for $i\ge0$ must miss the nodes. Thus all $k$ distinct integer nodes are positive, and the magnitude bound $k$ forces them to enumerate $1,\dots,k$. The labels remain fixed and the input filtrations agree at those labels for all $i$. Thus [the constraint box is fixed](JetPath.lean#L105). The [selection proof](SectionSelection.lean#L27) uses the translated coefficients of these jets, matching the loss at zero with the one in the global sum.

For the [point estimate](JetPath.lean#L114), each prime in $S$ uses one projective interpolation [restricted to residues](../ProjectiveExchange.lean#L28). This restriction is $R$ in the proof and is the operation passed as $I$ to the point estimate. Its four-point inequality gives stability. Its integral step formula, together with the input and output step identifications under field reduction, gives the residue realization. The rational step degrees must agree with those of the global path $F$. This is how the bound on $E_i$ becomes a bound on $F(i)$.

The connector still assumes $90\le S.c_0$, source degree at most $J^{5/4}$, admissible input steps with node degrees equal to the source degree, and the degree identification at zero. It requires the tuple and agreement, scale gap, weight conditions, node distance bound outside at most $J^6$ primes, reference inequalities, regularity and endpoint laws. It also requires the rational and integral realizations, degree laws, field reductions with an image-loss comparison, and projective operations with the stated step, metric, probe and exchange laws. In particular, the [box comparison](BoxNodes.lean#L46) can supply the node bound when the permutation and distance hypotheses hold and its outputs are the chosen node data. Constructing compatible objects for all these assumptions remains open in this route.

## Three inputs to the jet path

**Weights.** Take $s$ to be the indicator of a slot of length one and assume $T.n>0$, as in P.M40186 lines 68–87. The only digit of that slot has depth zero. In the [weight calculation](PathWeights.lean#L17) only its false row has a nonzero entry, a unit at index $0$ in $\mathrm{Fin}(T.n)$. The tails of both rows starting at index $1$ or later vanish. This gives interlacing and total weight $1$, within the $Q^{28}$ budget for every $Q\ge1$.

**Node motion.** To obtain the distance identity for [the simultaneous comparison](BoxNodes.lean#L46), [move both sides back](NodeMotion.lean#L34) by an inverse symmetry. For every permutation reindexing in both directions we assume a global lift and, at each prime of $S$, a compatible symmetry. It must act on steps by a valuation-preserving order isomorphism, reindex by the inverse permutation, and send the reduction of the lift back to the starting reduction. Preservation of meets and valuations makes this [an isometry](FiltrationIndicators.lean#L163). The [family rule](../FirstFamily.lean#L122) turns the transformed target into the test precomposed with the inverse.

**The lower reference inequality.** P.M40186 lines 174–183 pulls the comparison at zero back to the starting frame while preserving degree. The [reference argument](PathReference.lean#L77) uses this frame. Let $J$ be the size parameter in the [selection hypotheses](../WitnessSelection.lean#L27), $N$ a positive integer multiplier, $\lambda\ge1$ the witness scale, $\varepsilon_i=\lambda/Q^i$ and $B=NJ\lambda$. Assume the pulled-back object $y'$ is regular, satisfies the degree and step bounds and admits the stated approximation with error $N\varepsilon_{50}$. When the two symmetry actions and their reindexings agree as in the theorem, [the residue target](PathReference.lean#L30) is fixed by every symmetry fixing the test. Thus the [top estimate](../PotentialTop.lean#L56) bounds the negative of the dual value.

Assume $\mathrm{dual}(y')=D(y')-h$ for a real $h$. P.M12104 lines 21–22 uses a local Busemann contribution here. With $r=\mathrm{norm}(y')\le NQ\lambda$ the [three errors](PathReference.lean#L45) give
$$
h-D(y')\le \varepsilon_{10}Jr+Q^{11}\lambda J N\varepsilon_{50}+\varepsilon_{40}J
\le (\varepsilon_9+\varepsilon_{39}+\varepsilon_{40}) B \le 2\varepsilon_9B.
$$
The first term uses the norm bound, the second equals $\varepsilon_{39}B$, and the third uses $J\le B$. Since $Q\ge100$, the last two together cost at most $\varepsilon_9B$. With the assumed local bound $h\ge N(\mathrm{reference}-\varepsilon_9\lambda J)$ this yields
$$
D(y')\ge N(\mathrm{reference}-3\varepsilon_9\lambda J).
$$
Taking $N=k$ gives the desired lower bound at zero if pullback preserves degree. Constructing the pullback, proving this invariance and its size bounds, the local inequality and the upper estimate on the source are separate tasks.

The [zero-query pullback](ReferencePullback.lean#L29) supplies the approximation used in the lower reference inequality. Assume the moved tuple is exactly $Z\circ r$ for a finite-coordinate reindexing. For every uniform test $E$ at each prime in $S$, the distance for the pulled-back object $y'$ against $E$ must equal the distance for the moved object $y$ against $E\circ r$. [Transporting the coupling](../FiniteRenaming.lean#L89) sends a test on $Z$ to one on $Z\circ r$. Since the zero shear is the identity, the moved object's bound applies.

Write $\varepsilon_i=\lambda/Q^i$ and $\pi=J^{-1/2}$ for the [coupling tolerance](../SelectionApproximation.lean#L59). For $Q\ge100$ the distance budget satisfies $2k\varepsilon_{60}\le k\varepsilon_{50}$ and the exception count satisfies $2J^6\le Q^{10}J^6$. Testing couplings with mismatch probability at most $10\pi$ suffices because the moved bound holds up to $98\pi$. Approximate agreement with the integer shear alone would not supply this exact reindexing.

### Getting the lower bound before constructing the path

[TopControl.reference_of_normalized](NormalizedReference.lean#L31) works with an object $y$ before a path has been constructed. To supply the lower bound in `Path.of_jets`, choose $y=F(0)$ and take the second conclusion of [SectionCosts.at_query](SectionPoint.lean#L30) at $i=0$. The **query** has logarithmic height $\log(\max(0,1))=0$. The theorem's parameter `height` is a separate real $h$ in the dual identity and local bound.

Write $\lambda=S.\mathrm{lam}$, $\varepsilon_i=\lambda/Q^i$ and $\pi=J^{-1/2}$. The point estimate compares $y/k$ with the targets for weights $a$. [Cancelling the scaling](CongruenceErrors.lean#L105) compares $y$ with the targets for $k\cdot a$. Three budgets change.

* The selection hypotheses with $k=Q^{122}$ give [the error bound](CongruenceErrors.lean#L71) $1+\lambda\sqrt{n/k}\le\varepsilon_{60}$, where $n=T.n$. Thus $k(\varepsilon_{60}+1+\lambda\sqrt{n/k})\le 2k\varepsilon_{60}$.
* The [spacing estimate](CongruenceErrors.lean#L42) uses $x\le -t^2$ to give $k e^x\le\pi$. Hence $98\pi\le100\pi-2ke^x$.
* The exception count satisfies $J^6+J^5\le2J^6$ since $J\ge1$.

Assume an exact frame change with the distance identity for **scaled weights**, the size and regularity hypotheses on the pulled-back object $y'$, compatible symmetries and both assumptions on $h$. Pullback and the lower reference argument give $D(y')\ge k(\mathrm{reference}-3\varepsilon_9\lambda J)$, where $\varepsilon_9\lambda J=\lambda^2J/Q^9$. Degree invariance transfers this to $y$ as in P.M40186 lines 180–183.

The **upper** bound for the source is a separate input. P.M97351 lines 233–238 include it in `rep_spec`. P.M40186 takes this bound at line 78, uses degree invariance for the source at line 184, then multiplies its upper bound by $k$ at line 226.

### The two bounds on the source degree

P.M14276 lines 62–64 uses the [weighted reference](SourceBudget.lean#L26)
$$
R=\sum_i z_i\sum_{j=0}^{n-1} a_{ij}(j+1)\kappa.
$$
Here $z_i$ is the size of a label, distinct from the integer shear parameters, and $a_{ij}\ge0$. Under the selection hypotheses, $z_i\in S.\mathrm{sizes}$ gives $0\le z_i\le 2J$. Write $X=\lambda^2J$. If $\sum a_{ij}\le Q^{28}$ then [bounding each row](SourceBudget.lean#L41) gives $0\le R\le 2J n\kappa Q^{28}\le Q^{29}X$, using $n\le Q$ and [the mass bound](../SizeWitness.lean#L152) $\kappa\le2\lambda^2/5$.

For a general lift, assume the degree estimate from P.M87778 lines 14–25, namely $d\le(1+3/\sqrt{t})R+X/t^{13}$. The [numerical argument](SourceBudget.lean#L102) of P.M29632 lines 101–164 converts this estimate into two bounds.

* The [relative error](SourceBudget.lean#L55) costs at most $3X/Q^{71}$ because $\sqrt t\ge Q^{100}$. The last term costs at most $X/Q^{71}$. Thus $d\le R+X/Q^{60}$, the upper comparison used in P.M40186.
* The same additive bound yields an absolute cap. The [scale inequality](SourceBudget.lean#L82) $\lambda t^{29}\le J^{1/10}$ controls $t^{29}$ times one factor of $\lambda$. It also gives $\lambda\le J^{1/10}$ since $t\ge1$. Thus $d\le 2Q^{29}X\le t^{29}X\le J^{6/5}\le J^{5/4}$. This gives the absolute cap for the point estimate.

P.M40186 lines 68–98 choose a slot of length one and use its weights. The only nonzero entry is $1$ in column zero of the row $i=(\mathrm{digit},\mathrm{false})$. The [reference simplifies](SlotSource.lean#L28) to $\kappa z_i$. Assuming every $z_j\in S.\mathrm{sizes}$, we can get [both bounds](SlotSource.lean#L58) directly for the [single lift](../SizeWitness.lean#L115) at this size and column, and for a source of the same degree. The [witness bound on its degree error](../SizeWitness.lean#L159) gives at most $X/t^{17}$, smaller than the allowed $X/t^{13}$.

This specialization is a degree calculation. The single lift provides one coupled test per prime for one coordinate. The path needs a bound for every qualifying tuple test away from a common exceptional set. An independent argument is required to supply that comparison for the same source.

### Passing a tuple estimate to the moved source

The general route assumes two estimates for the same representative $y$ as in P.M87778 lines 14–25. In addition to the raw degree bound it assumes a simultaneous estimate for every suitable residue test. For total weight $s\le Q^{28}$, the [distance budget calculation](SourceComparison.lean#L27) gives
$$
\lambda\left(\frac{4s}{t^3}+\frac{1+s}{t^4}\right)
\le\lambda\frac{1+5s}{t}\le\frac{\lambda}{Q^{60}}.
$$
The raw hypothesis covers [coupled tests](../SizeWitness.lean#L70) with mismatch probability up to $J^{-1/3}$. This is the probability that some coordinate differs from the specified residue. The selection hypotheses imply $100\le t\le J^{1/6}$. Thus [the tolerance calculation](SourceComparison.lean#L46) gives $100J^{-1/2}\le J^{-1/3}$, so [the narrowed comparison](SourceComparison.lean#L64) covers every requested test. At most $J^5$ exceptional primes fit the allowance $J^6$.

Work in the coordinate experiment. Let $Z$ be the starting frame with each $Z_i$ local and $r$ a permutation reindexing in both directions. Assume the moved source has the same degree as $y$ and satisfies the stated distance identity for every uniform test at every prime in $S.\mathrm{primes}$. [Transport to the moved frame](SourceComparison.lean#L79) then gives both degree bounds and the comparison on $Z\circ r$. Indeed, a test $E$ there becomes $E\circ r^{-1}$ on $Z$, with the same mismatch budget. This keeps the same bad primes. When the moved frame has the required box law and compatible node lifts, [the simultaneous node comparison](BoxNodes.lean#L46) uses the resulting comparison as its source hypothesis.

### Getting the tuple comparison from one active row

[The single-slot construction](SlotLift.lean#L75) gives another way to obtain the two degree bounds and the comparison for the **same source**. This is a specialization for P.M40186 lines 68–98. It starts with `SizeWitness.lift_spec` and requires an entropy inequality and a compatible global object for each reindexing. It does not construct the representative package for general weights.

1. The [weight vector](SlotLift.lean#L51) is a single unit at $(i,0)$, where $i=(\mathrm{digit},\mathrm{false})$. A [digit](../Weights/Coordinates.lean#L30) is determined by its slot and a depth strictly less than its length, so this slot has just one digit. Start with the witness lift at size $z_i$, column zero. The [active marginal](SlotLift.lean#L33) of a tuple with zero variation from the product box law and the [canonical draw](../FiniteBoxLaw.lean#L128) both pass the box test. [Align the draws](../BoxRenaming.lean#L74) by a permutation $r$ with mismatch at most $2J^{-5}$. The permutation is chosen before the prime.
2. Assume that for every bidirectional reindexing $r$ there is a global source of the same degree as the lift. For every selected prime and uniform residue test $E$, the distance from the reduced source to the target for $E\circ r$ must equal that from the reduced lift to the target for $E$. At each selected prime, transport the one accurate lift test to obtain a uniform residue $F$. Its target lies within the lift's residue error of the source's reduction.
3. For any permitted tuple test $E$, its [active marginal](SlotTests.lean#L30) $E_i$ is uniform. The [restriction law](../FirstFamily.lean#L120) removes every other label from the target. The [mismatch estimate](SlotError.lean#L33) gives
   $$
   \Pr[F\ne E_i]\le S.\mathrm{mismatch}+2J^{-5}+100J^{-1/2}\le\tau=t^{-15}\le 1/2.
   $$
4. [DifferenceEntropy](SlotTests.lean#L57) assumes an inequality at every selected prime for every pair of uniform maps and every $\tau\le1/2$ at least their mismatch probability. For $F,E_i$ above it bounds the model entropy of $F-E_i$ by the binary entropy of $\tau$ plus $\tau n\,S.\mathrm{logCap}$. The [family distance law](../FirstFamily.lean#L131) and the [numerical estimate](SlotError.lean#L69) use the fixed cap $\tau=t^{-15}$ in the entropy term. This term costs at most $4\lambda/t$, and the original residue error costs at most $5\lambda/t$. Their sum is at most $9\lambda/t\le\lambda/Q^{60}$. The same intermediary $F$ works for every $E$ at the given prime, so [this comparison](SlotTests.lean#L63) discards no primes.

This construction still needs the compatible global motion and the entropy estimate. The node comparison then needs its own family of motions, and the path still requires the jets and the lower reference bound.

### Why a rare mismatch costs little entropy

The model’s entropy operation is abstract. If it agrees on residue differences with the [finite Shannon sum](ResidueDifference.lean#L23) using natural logarithms, [the required entropy inequality follows](ResidueDifference.lean#L58). The maps may be dependent.

Let $p=\Pr[F\ne E]$ and let $m$ be the size of the residue alphabet. In the law of $F-E$, zero has mass $1-p$. Remove that atom and pad its place with a zero entry. For $p>0$ the [tangent inequality](EntropyAtoms.lean#L22) at $c=p/m$ says $-x\log x\le c-x-x\log c$. [Summing it](EntropyAtoms.lean#L34) over the $m$ entries gives at most $-p\log p+p\log m$. For $p=0$ all remaining masses vanish. Adding the zero atom back gives [the bound](EntropyAtoms.lean#L54)
$$
H(F-E)\le h(p)+p\log m\le h(\tau)+\tau\log m
$$
whenever $p\le\tau\le1/2$, using monotonicity of the binary entropy $h$ on this interval. [Counting the fibres](ResidueDifference.lean#L26) in the coordinate experiment supplies the needed total mass and the zero-atom identity. For a prime $P$ the alphabet has $m=P^n$ elements, so $\log m=n\log P\le n\,S.\mathrm{logCap}$.

This is a direct proof of the estimate used in P.M67268 lines 66–77 and P.M14974 lines 98–112. Establishing that the chosen model reads entropy in this way remains a separate identification.

### One family of motions supplies both comparisons

The [joint construction](SourceMotion.lean#L70) uses one map $m(y,r)$ from global objects and coordinate permutations to global objects. It does not use a composition law for $m$. Its [compatibility hypotheses](SourceMotion.lean#L33) apply to permutations that reindex in both directions. A move preserves the degree of a regular input. At each selected prime, a symmetry acting on filtration steps by a valuation-preserving order isomorphism must undo the move on reductions, for every input. This last condition models P.M14673 lines 97–98. The [distance identity](NodeMotion.lean#L36) then holds for every uniform tuple and weight vector.

1. Align the regular lift with the active label $i=(\mathrm{digit},\mathrm{false})$, using a permutation $r$. Feed the identity the [uniform singleton tuple](SourceMotion.lean#L48) with value $E\circ r$. The inverse permutation [cancels](SourceMotion.lean#L106), giving the distance required by [the one-slot construction](SlotLift.lean#L75). The resulting source $y$ satisfies both degree bounds.
2. For $j=(\mathrm{digit},\mathrm{true})$ and nodes with $|N_v|\le k$, [move this same source](SourceMotion.lean#L109) to $m(y,r_v)$ at each node. All $r_v$ are chosen before the prime. The input tuple at node $v$ is the shear with parameter $-N_v$. Its allowed mismatch is $100J^{-1/2}-2k\exp(z_j-z_i)$, and the distance bound stays $\lambda/Q^{60}$. A single exceptional set of size at most $J^6$ suffices.

These are the upper degree, absolute cap and node inputs to [the jet path](JetPath.lean#L51) with $x=z_j-z_i$ and reference $R$. To use that path one must separately show $x\le -t^2$ and realize precisely these node reductions by the integral data. The other hypotheses of the path, including its lower reference bound, still apply. The construction assumes the compatible motions, an exact box law on the given tuple and the entropy calibration on differences of uniform residues.
