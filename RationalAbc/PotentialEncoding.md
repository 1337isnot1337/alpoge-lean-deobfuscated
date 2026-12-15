# Normalizing the arithmetic potential

The [integer frame](IntegerSupply.md) chooses a first prime $q$ and an interpretation $f$ of integer atoms. Given admissible numerators and exponents, [the encoding theorem](PotentialEncoding.lean#L32-L76) constructs the [tagged rank model](SelectionPotential.lean#L31-L57) on that same lattice. Evaluating an expression in this model gives exactly the rank of its cleared integer expression. No second prime is needed at this point.

## One correction term for two bounds

For global subspaces $X,Y$, put $R=r(X)-r(X\wedge Y)$. Let $I$ be the [sum of logarithmic defects away from $q$](IntegerPotential.lean#L33-L40). The potential $\Psi_z(X)$ adds to the global degree of $X$ the local height at the translate by $z$, multiplied by $\log q$. These formulas are P.M12104 lines 18–25 and P.M99433 lines 27–28.

Take one rule. For each factor $i$, set $u_i$ to the absolute value of the corresponding numerator and $g_i$ to the factor coefficient times $N$. Write $\sigma=\sqrt{\kappa'}$ and $C_i$ for the cost with modulus $u_i$ and level $g_i\sigma$. The moduli are pairwise coprime and prime to $q$. The [coprime estimate](IntegerPotential.lean#L63-L66) allows us to charge the sum against **one** defect,

$$\sum_i(\log(u_i)g_i\sigma R-C_i)\le I.$$

For the cleared point $z$ at this rule, the [Liouville estimate](IntegerPotential.lean#L81-L90) gives

$$I\le\gamma\sigma JR-\Psi_z(X)-\Psi_0(Y)+\lambda J/Q^2,$$

where $\gamma$ denotes the rule threshold times $N$. Here $X,Y$ are evaluated expressions satisfying the two order tests. The direction must be supported by the frame. On each coordinate its weight equals the frame weight or zero, and $z$ vanishes wherever the weights differ. The [proof](PotentialEncoding.lean#L136-L174) checks those conditions, extracts pairwise coprimality from the list of factors, and applies both estimates. Dividing by $\sigma J$ gives the [balance law](PotentialScale.lean#L74-L87) with normalized heights $\log(u_i)/J$. This is P.M98938 lines 57–69 and 199–239.

## Accounting for the errors

At $Q=100m^3$ set $\varepsilon=1/(1200m^6)$. The second quadratic mass gives $\sigma\ge0.57\lambda$. Thus $3\lambda J/Q^2$ fits in $\varepsilon\sigma J$, since $3\cdot1200/10000=0.36$. The same allowance covers the constant $4$ in the lattice inequality because $J\ge Q^2$ and $\lambda\ge1$. See [the budget](PotentialScale.lean#L45-L71), P.M98938 lines 29–55.

The [atom cases](PotentialEncoding.lean#L102-L118) use either the translated point itself, a neutral test at the origin, or a small point tested from the origin. The [single-factor congruence](PotentialEncoding.lean#L119-L135) uses a slot of depth one. Its modulus divides the cleared coordinate because clearing only multiplies the original numerator by a power of $q$.

## What remains arithmetic

The [unscaled laws](IntegerPotential.lean#L45-L90) remain hypotheses. These include the defect and cost estimates, the upper potential bound, the three lower atom bounds, the congruence estimate and the Liouville inequality. The proof above translates their use in P.M98938. It does not establish all the geometric estimates that supply them.

A [separate comparison](RankStability.lean#L31-L79) toward the lower atom bounds handles two cuts that approximate the same local test. Their join and meet approximate that test as well. At one prime outside both exceptional sets, rank preservation bounds the difference of their ranks. For two errors of $Q^{-32}$ the global rank distance is at most $Q^{-30}$. Its square root, multiplied by a radius with logarithmic cost at most $Q^8\lambda J$, [costs at most](RankStability.lean#L86-L98) $\lambda J/Q^7$. See P.M72146 lines 139–169 and P.M11911 lines 29–58.
