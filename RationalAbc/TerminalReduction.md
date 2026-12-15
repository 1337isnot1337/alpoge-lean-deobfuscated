# Why a nonzero value would make a rule too long

[Terminal reduction](TerminalReduction.lean#L197-L233) starts after the choices of the primes, representatives and length function. Assume the terminal space contains a polynomial with nonzero value. The proof finds a stage $i$ and puts incompatible bounds on the length $L_i$ from its point test to its rule. The point test uses the threshold $a_i=(3+2(s-i))e$.

## Why every rule is short

Write $\sigma$ for the slack, $R$ for the auxiliary size and $\eta=1/R$. At the base and all earlier stages, the relevant slots are included in the active slots of stage $i$. Their values agree modulo the required powers of $p$. The decrease of at least $2e$ in the point thresholds lets us apply the [single-point estimate](Terminal/Grid.lean#L136-L153), at a cost of at most $\eta$ each.

The grid test also costs at most $\eta$, by a different argument. Its threshold is $2\sigma$. The error bound gives $a_i+5e\le\sigma$, so $x=2\sigma-a_i-2e\ge(1+3e)\sigma>0$ since $\sigma\le1$. For $M=\lceil k/\sigma\rceil$, this gives $k(1+3e)N\le MxN$. The [grid estimate](Terminal/Grid.lean#L164-L252) can therefore use the given extension from the finite grid to the original point. Each relation slot agrees with zero there by divisibility modulo $p^n$. The required threshold after extension is zero, so even the derivative of order zero must vanish.

Set $r_i=L_i+\eta$. Combining the accumulated, grid and base tests costs at most $\sum_{j<i}r_j+3\eta$. A singleton test adds at most $\eta$. The factor sum bounds in the rule inequalities now give the [recurrence](Terminal/Upper.lean#L163-L248)

$$
r_i\le 8k^4\sum_{j<i}r_j+B,\qquad B=(32k^4+1+1/\sigma)\eta.
$$

[Induction on the prefix length](Terminal/Upper.lean#L87-L99) gives $\sum_{j<s}r_j+B\le(8k^4+2)^s B\le1$ by the cost hypothesis. Each $r_i$ is nonnegative. Removing the positive margin $\eta$ gives $L_i<1$.

## Why one rule would have length at least one

[Split off the last summand](TerminalReduction.lean#L69-L92) of the null filtration. If it evaluates to zero, repeat on the previous space. The initial space is zero, so a failure of vanishing yields a nonzero value from a single new stage. This also handles the case $s=0$.

Let $G$ be the witness at stage $i$. Embed $G$ in the original slots and take $\lfloor\mathrm{stageScale}(k,s,i+1)N\rfloor$ identical copies. Their product evaluates to a nonzero number by [congruence on those slots](TerminalReduction.lean#L95-L107). The lower length estimate needs every multiple by a polynomial of total weight below $3eN$ to belong to the rule space. Both [weight allowances](TerminalReduction.lean#L118-L149) admit these multipliers since $3e\le\sigma$. The rule is bounded and has at most $R$ leaves. Thus $L_i\ge1$, a contradiction.

The remaining input is [ProductExtension](TerminalReduction.lean#L152-L178), project 11 P.M65210 lines 126–149. It gives the required membership for arbitrary families of new-stage polynomials, including the constant family used here. P.M86123 lines 97–100 invoke P.M13230 lines 68–291 to supply it. The argument above leaves that product theorem explicit and uses the given grid extension and length estimates.
