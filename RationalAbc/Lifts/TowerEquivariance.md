# Transporting an addition estimate through a tower

For a uniform pair $(A,B)$, [`AdditionBound a b d`](TowerEquivariance.lean#L623-L626)
asks how much a join moves when we add $B$ to the first argument.

$$
\operatorname{dist}\big(a(A+B)\boxplus b(B),\ a(A)\boxplus b(B)\big)\le d.
$$

The order matters. The second input stays fixed in this inequality.
This file gives two ways of obtaining such a bound. Both use the
[observation and geometry assumptions](TowerEquivariance.lean#L257-L345),
including rules for interchange, projection and displacement of a
three-point combination.

## Passing from two levels to one

In [`tower_equivariance`](TowerEquivariance.lean#L807-L822), $x,y$ take
observations modulo $p^{j+1}$, while $x',y'$ use the reduction modulo $p^j$.
Suppose the two ordered pairs $(\ell x,y)$ and $(\ell x',y')$ have
addition bound $d$. Then the output pair $(q,z)$ has bound

$$
6d+2\sqrt{20\ell t\pi}.
$$

Reversing both input pairs gives the same bound for $(z,q)$. Here $t\ge0$
and $\pi$ bounds the defect of the combination for **every** uniform pair.
The [tower hypotheses](TowerEquivariance.lean#L425-L446) give the splitting
estimate for $q$ and the projection formula for $z$. The proof also takes
equivariance of $y,y'$ as input.

The theorem retains the source assumption that $p$ is a prime at least
seven. In this abstract version the two combination laws quantify over
a prime separately from their arguments. They could be applied with
the prime seven for any tower. This proof therefore does not establish
that the lower bound on the tower prime is necessary.

### Where do the constants come from?

1. Write $L_A(s)=A_1+sA_2$ and $L_E(s)=E_1+sE_2$ for independent
   uniform pairs. [Centering at six](TowerEquivariance.lean#L390-L405)
   replaces $L_E(6)+(s-6)E_2$ by $L_E(s)$. This aligns the two
   evaluations at each of the three offsets (`P.M97183` lines 15–24).
2. [Interchange](TowerEquivariance.lean#L453-L489) uses the geometry law
   to join the two lower-level terms together and the two upper-level
   terms together. Each offset now costs at most $d+d$. Summing over
   the three offsets costs $6d$. The split estimate contributes
   $\sqrt{20\ell t\pi}$ at each endpoint
   ([displacement](TowerEquivariance.lean#L491-L557), `P.M97183` lines 35–83).
3. [Projecting](TowerEquivariance.lean#L558-L621) onto the pair of
   centered observations removes the lower-level residual and gives
   the joined outputs. Nonexpansiveness preserves the estimate.
4. The [first shear](TowerEquivariance.lean#L660-L728) replaces $A$ by
   $A+E$ with $E$ fixed. The [second](TowerEquivariance.lean#L729-L805)
   replaces $E$ by $E+A$ with $A$ fixed. These give the two orders of
   the addition bound (`P.M97183` lines 115–213).

## A separate estimate using integer representatives

In [`adjacent_level_distance`](TowerEquivariance.lean#L1264-L1282),
$q_0,M,Y$ all take observations modulo $p^j$. The auxiliary modulus
$Q$ satisfies $\log Q\le J$ and need not equal $p^{j+1}$.
The result is an addition bound for $(Y,M)$ at the fixed level $j$.

Take the [parameter bounds](TowerEquivariance.lean#L825-L832), $j\le n$
and $\rho\ge1$. The regular input $q_0(B)$ has size at most
$2\rho\ell t$ for uniform $B$, and $Y(E)$ has defect at most $\nu$
for uniform $E$. The [input and output hypotheses](TowerEquivariance.lean#L1033-L1066)
include the two projection formulas and a shift coupling. Choose $E$
uniform and independent of $Z$, then a uniform pair $(A,B)$ independent
of $(E,Z)$.

The obstacle is that ordinary integer representatives need not preserve
addition. Write $[x]$ for the least nonnegative representative modulo
$p^j$. Use the [integer correction](TowerEquivariance.lean#L928-L984)

$$
r=[A+B]+[E]-[E+A].
$$

It reduces to $B$ modulo $p^j$ and has absolute value at most $2p^j\le m$.
The assumed coupling supplies a symmetry $g$ fixing the sampled data and
translating $f(Z)$ by $r$ outside an event of probability at most $J^{-3}$.
It bounds the distance from $g a\boxplus q_0(B)$ to $a\boxplus q_0(B)$
by $d$. The [noise estimate](TowerEquivariance.lean#L853-L860) costs one
more unit. This gives the [middle distance](TowerEquivariance.lean#L1198-L1217)
of at most $d+1$.

At the two endpoints the projection estimates compare with the joins of
$M(A)$ with $Y(E+A)$ and $Y(E)$ respectively. Each costs at most
$\sqrt{6\rho\ell t\nu}$. The triangle inequality therefore gives

$$
\operatorname{dist}\big(Y(E+A)\boxplus M(A),\ Y(E)\boxplus M(A)\big)
\le d+1+2\sqrt{6\rho\ell t\nu}.
$$

This is the conditional estimate of `P.M14952` lines 11–206. Applying it
along a tower still requires those input data at each level.
