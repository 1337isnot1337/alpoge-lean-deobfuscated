# One system, two primes and all representatives

[The fixed reduction](FixedReduction.lean#L57-L102) proves the [local step](PreliminarySelection.lean#L176-L191) in uniform preliminary selection. Project 11, P.M86123 lines 121–166, has a delicate order of choices. The first prime $q$ must work for all admissible numerators, denominator exponents and relations. The second prime $p$ can depend on those data, but must work for every compatible representative $z$.

## Before the numerators are known

Write $R$ for the auxiliary size and $\delta=1/(12k^2)$. The cutoff guarantees $J\ge (Q+1)R>0$. Normalize the factor heights to $d_{if}=\log\max(1,|w_{if}|)/J$, each at most $1/4$.

[Discretization](Fixed/Choices.lean#L298-L302) rounds $\tau_l+\delta/k$ and $\gamma_i+2\delta$ upwards to the next multiple of $1/R$, keeping the same value when it is already a multiple. Variable weights are also bounded below by $2/R$. Retain a factor exactly when its exponent $g_{if}$ is positive and $d_{if}\ge1/R$. At most $k$ terms disappear from each sum, each contributing at most $k/R$. The [lower estimate](Fixed/Choices.lean#L192-L234) absorbs this loss and the shift in each retained exponent. P.M07410 lines 177–325 check the resulting [approximation and sum bounds](Fixed/Choices.lean#L30-L59).

Every finite choice gives a [well-formed system](Fixed/WellFormed.lean#L477-L530). Counting the leaves of all the rule expressions uses the [last numerical bound](Fixed/WellFormed.lean#L385-L398). The [threshold check](Fixed/WellFormed.lean#L563-L608) propagates a lower bound of twice the error through every test. We can now select $q\nmid M$ with $q\le2J^{10}$.

## After the numerators are known

At each [stage vertex](Fixed/Data.lean#L54-L81), put the given numerators in the variable slots and the specified factors in the factor slots. The latter inherit the denominator exponents at the prescribed positions. Copies from future stages are zero. At grid vertices the denominators are all one and the relation slots contain integer polynomial evaluations.

The [evaluation bound](Fixed/Data.lean#L166-L241) controls those last slots. For grid coordinates between zero and $B$ and a polynomial of degree at most $k$ with coefficient penalty $Q'=(Q+1)R$, the logarithmic height of the evaluation is at most

$$
J/Q'+(k+1)\log((B+2)(k+1)).
$$

There are at most $(k+1)^k$ monomials, since each exponent is at most $k$ and the number of variables is at most $k$. The logarithmic bound in the local hypotheses lets us [reduce the penalty to $Q$](Fixed/Data.lean#L273-L284). This proves the grid case of [admissibility](Fixed/Data.lean#L351-L507), the input for choosing $p\nmid qM$ and $N$ with $k<R<p$, $R\le N$ and $N^3\le p$.

## After the second prime is fixed

Suppose $q^{a_l}z_l\equiv y_l\pmod{p^n}$. For a relation $P$, take $D$ to be the largest weighted degree $\sum_l a_l d_l$ of a monomial in its support, or zero for the empty support. [Clearing denominators](Fixed/Data.lean#L87-L130) gives an integer equal to $q^D P(y_l/q^{a_l})=0$ and congruent to $q^D P(z)$ modulo $p^n$. Since $p\nmid q$, we obtain $p^n\mid P(z)$. The [expanded representative](Fixed/Data.lean#L132-L163) works simultaneously at every vertex.

One mathematical input remains for this step. [TerminalReduction](FixedReduction.lean#L31-L55), P.M86123 lines 67–87, takes a prime, the congruences, a length function and the rule inequalities. The original proof in lines 88–119 argues that a failure of terminal vanishing would force the same length to be at least one and strictly less than one. It does not choose either prime. Substituting this input into `fixed_reduction` supplies the reduction required by [uniform preliminary selection](PreliminarySelection.lean#L224-L237).
