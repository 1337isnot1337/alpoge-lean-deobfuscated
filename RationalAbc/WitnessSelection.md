# From a size witness to the rule inequalities

The [last theorem](WitnessSelection.lean#L155-L162) supplies the raw estimate used in rescaling. It combines two reductions. First construct a common residue family with exchange estimates. Then approximate finitely many lattice ranks simultaneously. The second existence result is still an arithmetic input.

## Why interlacing is enough

Let $A_i$ and $B_i$ be the tail sums of two rows of weights, starting at index $i$. Interlacing says $A_{i+1}\le B_i\le A_i\le B_i+1$. Set

$$b_i=B_i-A_{i+1}, \qquad c_i=A_i-B_i.$$

Then $b_i\ge0$ and $0\le c_i\le1$. The two original rows have entries $b_i+c_i$ and $b_i+c_{i+1}$, with $c_n=0$. Thus each coefficient $c_j$ contributes a spike at $j$ in the first row and at $j-1$ in the second. At $j=0$ there is no second spike. For example, rows $(2,1)$ and $(1,1)$ give $b=(1,1)$ and $c=(1,0)$. The difference of the moments with weights $(i+1)\kappa$ is exactly $\kappa\sum_j c_j$. See [the split](ExchangeWeights.lean#L136-L181) and [the decomposition over all levels](ExchangeWeights.lean#L346-L364), P.M72296 lines 57–98 and 250–269.

To collapse a level system, multiply each row by the level's left endpoint $x$. A Gram pairing then uses $\sum_x x^2\log\rho$, whereas a mixed moment uses $\sum_x x\log\rho$. These [two calculations](ExchangeWeights.lean#L60-L85) feed the [first family](FirstFamily.lean), P.M36592 lines 90–114 and 121–146. The [single-pair input](ExchangeSum.lean#L78-L89) applies after taking out one spike pair. The remaining tail gap is nonnegative everywhere and zero at that pair. The common part has equal rows. [Summing the contributions](ExchangeSum.lean#L159-L200) and using $\sum_j c_j\le n$ gives [the indexed estimate](ExchangeLaw.lean#L40-L80), P.M87647 lines 36–77 and P.M39810 lines 31–62. Its error at prime $p$ is

$$\eta n\kappa+\frac{2nk(2+2n+n\sum a)(|\Lambda|+1)^2L^2}{p}.$$

Here $L$ bounds the right endpoints of all levels in $\Lambda$. Replacing $p$ by the common lower bound $\lceil J^{10}\rceil$ increases this error and makes the estimate uniform.

## Which ranks have to agree?

[The queries](SelectionQueries.lean#L49-L69) list a source $S$, its meet with the target $K$, and two further meets $S\wedge P_f$ and $S\wedge F_f$ per factor. The source uses the chosen threshold at the rule's vertex. $F_f$ uses the rule's own threshold at that vertex in one slot. $P_f$ and $K$ use the small-point tag. See P.M24522 lines 54–69.

* [Expansion](SelectionAtoms.lean#L43-L86) inserts a common box and margin at every leaf. The [size estimate](SelectionLeaves.lean#L121-L143) costs at most $7m^2$ leaves per original leaf. The queries of one rule cost at most $7m^2$ times three times the size of its target. Summing over the rules costs at most $21m^3$, inside the declared budget $w=35m^3$. [The tag and threshold bounds](SelectionBounds.lean#L139-L172) ensure all requests are admissible.
* [The rank model](SelectionPotential.lean#L31-L58) has a potential, an interaction term and a cost for each factor. Its [potential bound](SelectionPotential.lean#L76-L123) for $k$ leaves is $-(3k-2)\varepsilon$. It gives an interaction bound $3w\varepsilon$. Two interactions and one atom comparison cost at most $7w\varepsilon$ for [transport to the origin](SelectionCosts.lean#L35-L87). One more interaction brings the cost to $10w\varepsilon$ per factor. [Summation and division by $N$](SelectionCosts.lean#L154-L236) give an error of $14mw\varepsilon/N$. See P.M33973 lines 17–64, P.M11847 lines 31–81 and P.M24522 lines 143–268.
* [The first prime](WitnessSelection.lean#L61-L71) is chosen before the admissible data. The second prime and local witness may depend on those data but must work for every compatible representative. At the origin the denominator exponent and the numerator vanish, so the representative reduces to zero. This [allows both tags to give the same actual local test](SelectionResidues.lean#L123-L143), P.M36813 lines 91–116.
* A relative length subtracts the rank of a meet from that of the source. [Both rank errors count](WitnessSelection.lean#L86-L100), giving $\delta=2w\varepsilon$. Write $C=\sum_f d_f g_f$ for the sum of the normalized heights times their factor weights. The [transfer](SelectionErrors.lean#L44-L54) adds $(|C-\gamma|+2C)\delta$. With $\varepsilon=1/(1200m^6)$, $mN\ge1$ and $|C-\gamma|+2C\le4m^2$, the [total error](SelectionErrors.lean#L87-L107) is at most $(49+28)/(120m)\le1/m$. See P.M21395 lines 26–36 and P.M17207 lines 5–24.

## What remains conditional

[The common level model](ExchangeLaw.lean#L84-L99) must realize the chosen first family, supply the interpolation and single-pair estimate, and interpret the explicit formulas in the arithmetic model. The [other construction inputs](SizeConstruction.md) include the global height and regular degree bounds, arithmetic supply, sampling and level lifts. [LocalRanks](WitnessSelection.lean#L40-L49) specifies how the local witness computes lengths. [RankSelection](WitnessSelection.lean#L75-L81) still asks for the simultaneous rank approximation of P.M39455 lines 131–136. [The final reduction](WitnessSelection.lean#L145-L162) proves the rule inequalities from these hypotheses. It does not construct the arithmetic model or the simultaneous approximation.
