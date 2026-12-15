# Why energy descent must stop

[The fixed point theorem](EnergyStepCore.lean#L760-L786) is conditional.
It takes two inputs from the geometric argument.

* [`InitialLift`](EnergyStepCore.lean#L512-L519) supplies a starting lift $u$
  with $d(u,0)^2 \le (\ell t/10)^2$ and the required local bounds.
* [`CoordinateStep`](EnergyStepCore.lean#L527-L546) supplies an update for
  each coordinate. It relates the energy of the new lift to a number $\Psi$
  that also controls the residual of the **current** lift.

These inputs let us ask a numerical question. How many times can we find a
coordinate with defect $\Psi>\eta^2$, where $\eta=\varepsilon\ell/t$?
The answer comes from keeping track of how much squared distance we have
already spent.

## What changes at one step?

The scale assumptions are $t\ge100$, $\ell\ge10^6$, $0<\varepsilon\le1$,
$t^6\le\varepsilon^3\ell$ and $1\le n\le t$. Write $\nu=d(u,0)$.
The coordinate step gives an updated lift $u'$ and real numbers $r,Y,m$
such that

$$
0\le r\le\nu+2,\quad m\ge\ell,\quad
\Psi\le r^2-Y+\frac{4r^2}{m},\quad d(u',0)^2\le Y.
$$

The [energy calculation](EnergyStepCore.lean#L306-L342) uses
$\nu\le3\ell t/2$ to get $r\le2\ell t$. The finite sample term costs
at most $16\ell t^2$, and replacing $\nu^2$ by $(\nu+2)^2$ costs at most
$7\ell t^2$. Consequently

$$
d(u',0)^2\le d(u,0)^2-\Psi+23\ell t^2.
$$

At every possible stage, [the parameter estimates](EnergyStepCore.lean#L343-L355)
give $46\ell t^2\le\eta^2$. So if $\Psi>\eta^2$, the energy falls by at
least $\eta^2/2$. This is the large-defect case of `P.M09101` lines 224–246.

The [Hadamard midpoint calculation](EnergyStepCore.lean#L281-L305)
explains the geometric idea behind that gain. A midpoint of two points
within radius $r$ of the origin has squared radius at most
$r^2-d(x,y)^2/4$. The calculation is separate from the iteration.
The construction of a whole averaging family in `P.M46881` lines 237–339
enters the iteration through the `CoordinateStep` hypothesis.

## Why is there always a fresh name?

The chain uses names $(q_i-2,l_i)$ for $0\le i\le n$.
The size gap $2q_{i+1}J^{45}\le q_i$, with $J\ge1$ and $q_i\ge2$,
ensures that adjacent names differ. A finite set $I$ can contain only
finitely many names of size $q_n$, so we can choose another terminal label.
The [initial chain](EnergyStepCore.lean#L169-L182) uses this observation
with $I$ the image of its first $n$ names.

A large-defect step adds the previous terminal name to $I$. We then
change that last label while preserving the first $n$. This works because
[`LiftModel.discrepancy`](EnergyStepCore.lean#L207-L236) accepts only
those first $n$ names. The new connecting box cannot affect this argument.
A [separate restriction lemma](EnergyStepCore.lean#L146-L154) proves
the corresponding fact for evaluating an actual configuration.
See `P.M09101` lines 14–55 and 131–161.

## Counting the steps

At stage $k$, [the invariant](EnergyStepCore.lean#L497-L509) gives

$$
d(u,0)^2+k\frac{\eta^2}{2}\le (\ell t/10)^2.
$$

Dropping the nonnegative first term gives $50\varepsilon^2 k\le t^4$.
This bounds the rationality parameters $\ell t^2+4k$ and
$\ell^2+k\ell^4$ by $2\ell t^2$ and $\ell^5$. Thus the next step
still meets the hypotheses of the update. The starting inequality is
part of `InitialLift`. The file also proves an independent
[initial energy estimate](EnergyStepCore.lean#L477-L489).

[Bounded iteration](EnergyStepCore.lean#L433-L450) rules out a successor
stage beyond $\lfloor t^4/(50\varepsilon^2)\rfloor$. If no successor
exists, none of the coordinate updates can have large defect. Each
residual is therefore at most

$$
\sqrt{\Psi}+2(1+5k)+5\le\eta+10k+7\le2\eta.
$$

Each coordinate uses an exceptional allowance $2(k+1)\ell^{-3}$.
Combining all $n$ coordinates costs at most $\varepsilon$.
[The conclusion](EnergyStepCore.lean#L549-L557) has two separate
`Good ε` assertions, one for the lift state and one for the simultaneous
residuals. It gives no common exceptional set of that same size.
See `P.M09101` lines 106–113 and 247–253.
