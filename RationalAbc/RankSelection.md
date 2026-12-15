# One prime for every rank test

[Rank selection](WitnessSelection.lean#L75-L81) has a delicate order of choices. Given a nonzero integer $M$, first choose a prime $q$ avoiding its divisors. After the points $y$ and exponents $e$ are supplied, choose the global rank model, a second prime $p$ and one uniform sample. **Every compatible representative** must now work in every requested test. The [selection proof](RankSelection.lean#L108-L164) follows project 11, P.M39455 lines 39–136.

## Clear powers before selecting the second prime

Write $Q=100m^3$. The input precision $Q'$ satisfies $Q'\ge Q^{12}$. Each coordinate has a cap $k_l$ with $k_l\log q\ge \tau_lJ$. Admissibility gives $e_{vl}\le k_l$. Define

$$z_{vl}=y_{vl}q^{k_l-e_{vl}},\qquad |z_{vl}|\le q^{k_l}\exp(J/Q^{12}).$$

All points now lie in one [integer box](SelectionClearing.lean#L81-L131), P.M92248 lines 61–100. The origin stays zero. At small points $e_{vl}=0$, so $z_{vl}$ contains the full factor $q^{k_l}$. [Encoding](RankSelection.lean#L56-L66) requires equality between the global tagged rank and the rank at cleared points, as in P.M98938 lines 71–84. Mapping the atoms to these points preserves the number of leaves of each lattice expression.

## Why a single sample works

For each expression with $r$ leaves, [the comparison input](SelectionApproximation.lean#L63-L74) allows $4rJ^6$ exceptional primes. Outside them the rank error is at most $r(5/Q^4+1/Q^{60})$ for **every** uniform sample whose probability of disagreement with the integer sample is at most $90J^{-1/2}$. The separate existence input supplies a uniform sample with disagreement at most $J^{-1/2}$. This uses the scales of P.M14276 lines 147–152 and the numerical consequence of P.M99090 lines 158–171 and 199–202.

The list has at most $35m^3\le Q$ leaves in total. [Add the exceptions](SelectionExceptions.lean#L143-L159), then discard the divisors of $M$ and $q$ itself. The former cost at most $2QJ$ since $|M|\le\exp(QJ)$ and each prime has logarithm at least $1/2$. [Enough primes remain](RankBudgets.lean#L62-L78) because

$$4QJ^6+2QJ+1 < J^9/2 \le \#S.\mathrm{primes}.$$

Even an empty list excludes $q$ separately. [Choose one remaining prime and one sample](SelectionApproximation.lean#L77-L108), P.M99090 lines 148–204. The error per leaf is at most $6/Q^4\le 1/(1200m^6)$. The local scale $\sigma=\sqrt{\kappa'}$ [satisfies](RankBudgets.lean#L46-L59) $m\le Q\le\sigma$ and $\sigma^3\le p$.

## Why representatives can be chosen last

Each coordinate of the sample consists of a pair $(E_0,E_1)$. Send it to $(E_0,q^{k_l}E_1)$ modulo $p^n$. Since $p\ne q$, this is a bijection and [preserves uniformity](SelectionFrame.lean#L61-L84). For any compatible representative $y'$, the congruence $q^{e_{vl}}y'_{vl}\equiv y_{vl}$ yields

$$E_0+y'_{vl}q^{k_l}E_1=E_0+z_{vl}E_1\pmod{p^n}.$$

Thus the [evaluated lattice expression](RankSelection.lean#L71-L89) is unchanged, as in P.M15248 lines 93–115 and P.M39455 lines 96–108. This identity avoids a union bound over representatives.

## What the reduction assumes

[IntegerSupply](RankSelection.lean#L93-L105) still requires the first prime and a common frame with an integer sample and a rank function on integer expressions. It provides encoding, coupled samples and the per-expression comparison before seeing the list of tests. The [integer frame construction](IntegerSupply.md) derives these from additional arithmetic and lattice assumptions. [LocalComposition](SelectionFrame.lean#L61-L63) requires that applying a function to a local random variable preserves locality.

[The raw estimate](RankSelection.lean#L167-L173) uses the [rank-difference length](LocalRanks.lean#L84-L98) for a given residue geometry. It also retains the height bound at 2000, arithmetic supply, nonnegative degree on regular elements, sampling, level lifts and the exchange realization from the [size-witness reduction](WitnessSelection.md). It does not construct that geometry or establish the local estimate for it.
