# Why prime selection needs the outer square

The [large-case argument](../RationalAbc.lean) needs [a single function of four natural numbers](LargeCase.lean#L38-L43) to supply both thresholds in [prime selection](PrimeSelection.lean#L42-L53). A lower threshold $J_0$ restricts the input height $J$. The coefficient parameter $Q$ requires $Q\log\max(1,|c|)\le J$ for every coefficient $c$. Increasing either parameter restricts the inputs, so [monotonicity](PrimeSelection.lean#L56-L65) lets us raise them to a common value.

## Two inputs with different jobs

1. The [preliminary estimate](UniformTransfer.lean#L27-L52) must hold uniformly over the finite index sets. The positions of factors and their integer values are specified first. A prime $q\le 2J^{10}$ avoiding $M$ must work for every admissible choice of numerators $y$, denominator exponents $e$ and relations $\rho$ presented afterwards. The relations vanish at $y_l/q^{e_l}$. The final prime $p>k$ may depend on these data. It avoids $qM$ and must give [terminal vanishing](WeightedPoint/Vanishing.lean#L57-L65) for **every** integral $z$ satisfying $q^{e_l}z_l\equiv y_l\pmod{p^n}$. See project 11, P.M44363 lines 22–36 and P.M35199 lines 26–30.
2. The [pointwise transfer](UniformTransfer.lean#L54-L71) converts one preliminary problem into ordinary prime selection. P.M00169 lines 23–49 apply the preliminary estimate at height $4kJ$ with $M$ multiplied by all the factor values. This makes each such value a divisor of the integer avoided by $q$. The construction in P.M44798 lines 38–85 introduces four auxiliary coordinates and two relations per stage and factor, plus one homogenizing coordinate overall.

The standalone theorem assumes these two inputs. It proves how the uniform thresholds change.

## Count first, then raise the thresholds

Let $a>0$ bound the three original cardinalities. The enlarged sets of variables and relations have sizes

$$
|\iota|+1+4s|\varphi|\quad\text{and}\quad|\kappa|+2s|\varphi|.
$$

Both fit under $a'=(4s+2)a$, as does $|\varphi|$. The [cardinality estimates](UniformTransfer.lean#L73-L105) also give $a',n,s\le k'=1000k^8$ from the original size conditions. Keeping $a'$ separate from $k'$ matters because the preliminary bound $B$ has no assumed monotonicity in its arguments.

Take $b=B(a',s,n,k')$ for both preliminary thresholds. The transfer returns the pair

$$
\left(\max(b,H),b+1\right),\qquad H=\left(10^4 k^8(b+1)\right)^2.
$$

Since $k\ge 1$, we have $H\ge b+1$. Both thresholds can therefore be raised to $H$. This is exactly [the outer square](Height.lean#L21-L23). The [specialization](UniformTransfer.lean#L107-L132) takes $B$ to be the amplified and scaled [explicit growth function](Height.lean#L30-L36).

## Following the proof upstream

P.M51623 lines 32–33 isolate this bound. Lines 25–30 use it through P.M95433 lines 14–27. The [integration](../Integration/UniformSelection.lean#L28-L51) names the ingredients of P.M12451 lines 25–28. Here is where their proofs live.

| Step | Project 11 source | Standalone status |
| --- | --- | --- |
| Choose the scale | P.M74499 lines 6–67 | [Proved](Growth.lean#L23-L92) |
| Realize the prescribed sizes from lifts, then obtain the selection rule | P.M77876 lines 45–60 and P.M35315 lines 10–41 | Uses original proofs. [Integration assembles the lift family](../Integration/Lifts.lean#L154-L197) from P.M98521 lines 65–84. |
| Combine the rule with the auxiliary estimate | P.M56765 lines 104–147 | Uses the original proof. [Integration assembles the estimate](../Integration/LocalEstimate.lean#L79-L90) from P.M02305 lines 28–31. |
| Obtain the uniform preliminary bound | P.M86123 lines 220–249 | Uses the preceding result and [bounded-grid extension](../Integration/Elimination.lean#L105-L108), the first projection of P.M85002 lines 32–40. |
| Convert one enlarged problem | P.M00169 lines 23–49 | The statement is explicit. The proof uses P.M14996 lines 100–206 for the preliminary data, P.M65297 lines 307–333 and P.M21381 lines 272–293 for the new point and relations, and P.M20350 lines 27–52 to descend vanishing. |
| Pass to the common bound | P.M14996 lines 85–98 and P.M00169 lines 8–21 and 51–61 | Proved from the two inputs above. |

The integration uses upstream proofs for the steps still open in this standalone argument. The renamed library includes the source of those steps.
