# Why the preliminary bound is $(Q+1)R$

The [preliminary selection problem](UniformTransfer.lean#L33-L52) asks for a prime $q$ before the numerators, denominator exponents and polynomial relations are known. The [local problem](PreliminaryRules.lean#L185-L202) makes the same choice for a system of rules. It then asks for a second prime $p$ and a scale $N$ that work for all compatible representatives. Each representative may have its own length function satisfying [the upper and lower bounds](PreliminaryRules.lean#L150-L170) and the rule inequalities.

[Uniform preliminary selection](PreliminarySelection.lean#L224-L237) converts the second problem to the first. It uses the fixed-system reduction and two grid extension results described below. This is project 11, P.M86123 lines 170–249.

## The cost of enlarging the system

Let $a$ bound the sizes of the variables, relations and factors. Assume $1\le a\le k$, $1\le n\le k$ and $s\le k$. An [auxiliary slot](PreliminaryBounds.lean#L61-L71) is a variable, a relation, a stage and factor, a stage and variable, or a single extra slot. This gives at most

$$
a+a+sa+sa+1\le (2s+3)a=:c
$$

slots. Each factor slot has depth one. Every other slot has depth $n$. The [injection into slots times $\mathrm{Fin}(n)$](PreliminaryBounds.lean#L212-L232) bounds the number $m$ of Witt coordinates by $cn$.

Write $b=2k+2$. The two [growth parameters](Height.lean#L20-L36) used here are

$$
E=b^{4s+12},\qquad R=b^{(4s+14)cn+10(s+2)}.
$$

The error is $e=1/E$. For positive $k$, the [slack $\theta$](PreliminaryBounds.lean#L134-L165) is the reciprocal of

$$
D=960k^4(k^2+k)(12k^4)^{\max(s-1,0)}.
$$

In particular $M=\lceil k/\theta\rceil=kD$ exactly. The natural subtraction matters when $s=0$. The [last two estimates](PreliminaryBounds.lean#L407-L457) prove

$$
(2s+8)e\le\theta,\qquad (8k^4+2)^s(32k^4+1+1/\theta)\le R.
$$

The [seven local bounds](PreliminaryBounds.lean#L90-L101) include a strict counting inequality for the [count factor](PreliminaryBounds.lean#L58-L59) $C$ evaluated at stage $s$,

$$
\frac{C}{R}<\left(\frac{\theta}{2}\right)^m.
$$

The proof [bounds its numerator and clears the denominator](PreliminaryBounds.lean#L335-L352), using $D\le b^{4s+11}$, $m\le cn$ and

$$
4(s+1)+(4s+11)+(4s+12)cn < (4s+14)cn+10(s+2).
$$

The [numerator estimate](PreliminaryBounds.lean#L187-L205) gives $C\le b^{4(s+1)+(4s+11)}$. Since $2D\le b^{4s+12}$, the displayed exponent comparison gives $C(2D)^m<R$.

## Why two grids appear

The [extension property](PreliminaryRules.lean#L115-L125) tests translated vanishing on an integer box of side bound $B(d,n,M)$ with $B(d,n,M)<p$. It extends vanishing from order $\theta'+\theta$ on that box to order $\theta'$ at every integer point, subject to degree, weight and depth restrictions.

The [chosen grid](PreliminaryBounds.lean#L391-L405) takes the minimum of $(n-1)!(2ndM+1)^n$ and the recursive bound. For each triple $(d,n,M)$, [one of the two input theorems applies verbatim](PreliminarySelection.lean#L165-L174). Consequently the number of grid points can be bounded using the factorial expression, while [the vertices remain indexed by the full recursive grid](PreliminarySelection.lean#L86-L111). The latter enters the size estimate through a [logarithm](PreliminaryBounds.lean#L270-L296).

## The thresholds

For each finite choice of discretized weights, targets, exponents and factors, [the stage system](PreliminarySelection.lean#L118-L154) has size parameter $R$ and depth parameter $n$. The uniform local input therefore provides both its thresholds at $Q=F(c,n,E,R)$. The [fixed-system reduction](PreliminarySelection.lean#L176-L191) accepts any height cutoff $J_1$ with $J_0\le J_1$ and $(Q+1)R\le J_1$. Set $J_0=Q$ and $J_1=(Q+1)R$. Since $R\ge1$, both inequalities hold. The resulting coefficient penalty is also $(Q+1)R$. This is precisely `amplifiedGrowth F`.

## Which proofs the reduction uses

* **Fixed-system reduction.** P.M86123 lines 121–166 choose the discretized data before applying local selection, construct admissible data after $q$ is chosen, and pass from the length inequalities to terminal vanishing. [The three transfers](FullTransfers.lean#L20-L25) supply this reduction.
* **Grid extension.** P.M81580 lines 111–124 supply the recursive version of P.M87160 lines 17–25. P.M85002 lines 32–38 supply the factorial version as the first projection of a conjunction. [Both projections](Elimination/Assembly.lean#L80-L83) now have standalone proofs. The second gives homogeneous elimination. The [recursive argument](RecursiveGrid/Assembly.lean#L83-L105) constructs a separate witness.
* **Uniform local selection.** P.M56765 lines 104–147 derive this from the auxiliary estimate and the selection rule. The [rational specialization](PreliminarySelection.lean#L239-L246) takes $F$ to be `scaledGrowth explicitGrowth`.

The specialization also takes the separate [pointwise bridge](UniformTransfer.lean#L62-L71) as input. The [pointwise argument](UniformTransfer/Pointwise.md) supplies it in the passage from preliminary selection to ordinary prime selection.
