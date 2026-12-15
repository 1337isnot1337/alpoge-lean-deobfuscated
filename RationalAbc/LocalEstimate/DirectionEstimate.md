# From one cut to the Liouville inequality

The [integer potential](../IntegerPotential.lean#L80-L90) uses two lattice expressions. Call their values $X$ and $Y$. The Liouville estimate controls the reduction defect of this pair away from the chosen prime $q$. It subtracts the potential of $X$ at the translated point and the potential of $Y$ at the base point.

## The two intervals

Write $r(T)$ for the lattice valuation and $I_T$ for the indicator filtration of $T$. For $K\le T$, the [pairing difference](FiltrationIdentities.lean#L211) $\langle I_T,x\rangle-\langle I_K,x\rangle$ is the first moment of $x$ restricted to $[K,T]$.

* If $T\wedge x(c)\le K$, every projected step above $c$ is the bottom of the interval. Thus the difference is [at most](LiouvillePairing.lean#L29) $c(r(T)-r(K))$.
* If $T\le x(c)$, each projected step up to and including $c$ is the top. Now the difference is [at least](LiouvillePairing.lean#L42) the same quantity.

Apply the first bound to $[Y,X\vee Y]$ at the chosen integer level and the second to $[X\wedge Y,X]$ at level zero for a nearby filtration. The meet condition in the integer potential is precisely what the first application needs. The second uses the containment supplied in [DirectionData](DirectionEstimate.lean#L71-L88).

The two intervals have equal total value by modularity. This common value is $r(X)-r(X\wedge Y)$, the directed relative rank. The moved filtration $z$ and the original $x$ must have equal first moments by the `same` hypothesis. Substituting this equality lets modularity cancel the first-moment terms when [centering the pairings](LiouvillePairing.lean#L63-L81). Two replacements of the filtration by a nearby one cost at most twice their distance. Moving the filtration once costs at most one more distance. These constants use total lattice value one.

## Where the arithmetic enters

The [degree and height inequality](PrimeCosts.lean#L166) bounds the two potentials and the defect away from $q$ by the potentials of the join and meet plus four. [Apply this at the comparison point](LiouvillePairing.lean#L90). Use an upper estimate twice, at the join and the meet, and a lower estimate twice. The lower estimate is assumed for every subspace, but the proof uses it only for $Y$ and for $R$, which plays the role of the inverse translate of $X$. Three transport hypotheses link $R$ back to $X$ at the cost of one additional error.

The [last step](DirectionEstimate.lean#L91) replaces the integer level $l$ by $\gamma\sqrt{\kappa'}$. The level excess is at most $2\lambda/Q^4$, and relative rank lies in $[0,1]$, so the replacement costs at most $2\lambda J/Q^4$. The [error budget](DirectionEstimate.lean#L37) absorbs all errors into $\lambda J/Q^2$ using $Q\ge100$, [$J\ge20$](../RuleSizes.lean#L25) and $\lambda\ge Q^{60}$.

[The constructor](DirectionEstimate.lean#L118) provides one way to fill the [moving grid's frame](MovingGrid.lean#L72). It still assumes the motions and upper control, the height identification, the congruence estimate and the direction data. In particular it does not construct the comparison point or prove its arithmetic transport laws. These pages cover passages of project 11, P.M82282, P.M79075 and P.M99090.
