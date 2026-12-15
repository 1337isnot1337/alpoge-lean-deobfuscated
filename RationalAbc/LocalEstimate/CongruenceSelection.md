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
