# Moving one cut and controlling a whole expression

[Encoding a rule](PotentialEncoding.md) needs a lower bound for every allowed atom and an upper bound for a short lattice expression. Both bounds use the same allowance $\lambda J/Q^2$. The proof uses the integer level chosen for each atom throughout. Replacing this level by the real target too soon would introduce an error of order $Q^{-4}$ where we need $Q^{-32}$.

## Comparing two ways to move a cut

Let $\pi=J^{-1/2}$. A motion acts on a tuple of integer random variables and on a global cut. The [motion data](MovingCuts.lean#L39-L73) include an approximation for the moved tuple with error $\lambda/Q^{60}$, valid for couplings with disagreement at most $100\pi$. The intended shear agrees with the moved tuple outside an event of probability at most $\pi$. Consequently a sample coupled to the shear at $90\pi$ is [coupled to the moved tuple](FrameAgreement.lean#L44-L66) with disagreement at most $91\pi$. The larger tolerance leaves room to use that approximation. This is the step in P.M72146 lines 171–178.

The [cut estimate](RankCuts.lean#L129-L197) applied at the very same integer level gives rank distance $Q^{-32}$ or less. Now two motions approximating the same local test have [global rank distance at most $Q^{-30}$](RankStability.lean#L64-L79). The height changes by at most the square root of the rank distance times the radius. The radius multiplied by $\log q$ is at most $Q^8\lambda J$, so the [potential loss](PotentialLower.lean#L61-L70) is at most $Q^{-15}Q^8\lambda J=\lambda J/Q^7$ when the two cuts have equal degree.

## The three allowed atoms

The initial potential bound at the origin is $-\lambda J/Q^4$. [The lower-bound proof](PotentialLower.lean#L73-L120) in P.M11911 lines 104–162 handles three cases.

1. At the matching point, move the cut and the reference point together. Degree and height are invariant, so there is no additional loss.
2. At a neutral atom, the integer point of the atom is zero and the weights satisfy $s\le t$. Each pair of labels uses the same depth. Thus every tail sum of the upper weight is at most the corresponding lower tail sum. Apply the [single-coordinate shear law](NeutralShear.lean#L42-L99) successively. The two cuts now have the same local test at zero. Moving just the cut costs at most $\lambda J/Q^7$.
3. At the reference point zero, a small integer point admits a second motion realizing the same shear. Its displacement costs at most $\lambda J/Q^{10}$. Compare that motion with the prescribed one using the same local test, at a further cost of at most $\lambda J/Q^7$.

Since $Q\ge100$, the [sum of the three allowances](PotentialLower.lean#L35-L50) fits in $\lambda J/Q^2$.

## The upper bound for an expression

A symmetry fixing every entry of a residue sample also fixes every entry after shearing and scaling. Equivariance of the exact family and of its cuts gives the [fixed-space property](FixedVectors.lean#L66-L90) at every atom. Joins and meets preserve it. The unit filtration of the evaluated local space is consequently fixed as well.

For $w\le Q$ leaves, the rank error at the original integer levels is at most

$$w(Q^{-32}+Q^{-60})\le Q^{-30}.$$

The square of the distance between the unit filtrations equals this rank distance. The [fixed-vector estimate](FixedVectors.lean#L106-L135) therefore gives error at most $Q^{-15}$ outside at most $Q^9 J^6$ primes. This uses only $N=1$ of P.M86149 lines 122–147.

[Pull the unit filtration back](PotentialTop.lean#L63-L93) by the chosen motion. The top estimate needs only $10\pi$ tolerance and allows $Q^{10}J^6$ exceptional primes. Duality changes its sign to give the desired upper bound. The norm contributes at most $\lambda J/Q^{10}$, the distance contributes $Q^{11}\lambda J\cdot Q^{-15}=\lambda J/Q^4$, and the remainder contributes $\lambda J/Q^{40}$. Again their sum fits in $\lambda J/Q^2$, as in P.M11911 lines 65–102.

## Where the arithmetic still enters

The proof takes the [action on filtrations](FixedVectors.lean#L36-L53), the [motions and representatives](MovingCuts.lean#L39-L73) and the [raw upper estimate and transport laws](PotentialTop.lean#L37-L60) as inputs. The main missing bridges in this part of project 11 are as follows.

| Needed fact | Where to read the original argument |
| --- | --- |
| A grid with edge transfers, box law and supported directions | P.M17789 lines 26–78 and P.M61457 lines 76–99 |
| Representatives at controlled levels with the base lower bound | P.M70656 lines 65–190 and P.M97351 lines 229–247 |
| Preservation of the approximation under the action | P.M40161 lines 103–106 |
| Equivariance, the height Lipschitz law and the duality formula | P.M12104 lines 43–62 |
| Transport of fixed vectors under a motion and control of unit filtrations | P.M15248 lines 55–88 and P.M96521 lines 158–192 |
| Congruence and Liouville inequalities needed separately for encoding | P.M40186 lines 60–293 and P.M99090 lines 50–127 |

The estimate for neutral atoms uses the interpretation of the family rules supplied by the local level model. The rank reduction, Gaussian laws, and identification of the sampling experiment remain explicit in the [integer construction](IntegerSupply.md).
