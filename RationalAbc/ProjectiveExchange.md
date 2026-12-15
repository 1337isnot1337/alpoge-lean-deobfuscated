# From projective interpolation to a single exchange

[The final theorem](ProjectiveExchange.lean#L81-L85) constructs the
residue interpolation used in [one elementary exchange](SingleExchange.md).
It proves the disjoint-set test and specializes a projective pair identity.
Both steps use the same interpolation.

## The support inequality

Let $X$ be the fibre cone and $Y$ the global cone. For data $z$ on a
finite set $N$ of projective points, write

$$
F_{N,z}(y)=\sum_{v\in N}B_v(z_v,y)-C(y).
$$

Here $B_v$ is the local pairing called `probe`, and $C$ is a nonnegative
cost. We test only points of finite cost. The [variational
laws](ProjectiveInterpolation.lean#L28-L59) give a section $h$ of finite cost
with $F_{N,z}(y)\le\langle y,h\rangle$ and $F_{N,z}(h)=\|h\|^2$.
Its value at $s$ is the interpolant. These are the roles of P.M82523
lines 18–26, P.M95702 lines 39–42 and P.M81457 lines 28–34.

* **Uniqueness.** If two data sets agree on $N$, each section can test
  the other. Adding the inequalities gives
  $\|h\|^2+\|h'\|^2\le 2\langle h,h'\rangle$, so their squared distance
  vanishes. This proves [node congruence](ProjectiveInterpolation.lean#L73-L87)
  by a different argument from P.M12300 lines 43–45.
* **Pairings.** A constant section has zero cost and its local pairings
  are ordinary cone pairings. Testing with it and evaluating at $s$ gives
  the [lower bound](ProjectiveInterpolation.lean#L90-L100) on the pairing
  with any fixed value, as in P.M12300 lines 59–61.
* **Norm.** Compare each $z_v$ with zero in the local Lipschitz estimate.
  Summing gives $C(h)\le\|h\|(\sum_{v\in N}\|z_v\|-\|h\|)$.
  Nonnegative cost implies the [norm bound](ProjectiveInterpolation.lean#L105-L125),
  including when $h=0$. This uses P.M49599 lines 38–48.

## The disjoint-set test

Let $y$ be the section for data $q$ on $N'$, with $|N'|\ge3$ and
$\xi\ge |N'|-2$. For disjoint $N,N'$ and each $v\in N$, the off-node
estimate of P.M81457 lines 64–66 gives
$B_v(\xi^{-1}y(v),y)\ge\|y\|^2/\xi$. Moving the first argument to
$a_v$ costs at most $d(a_v,\xi^{-1}y(v))\|y\|$. Adding $r_v$ by the
cone operation contributes at least $\sum_{t\in N'}\langle q_t,r_v\rangle$
by the constant test and P.M77331 lines 27–29 and 36–37.

[Sum over the nodes](ProjectiveInterpolation.lean#L131-L162) and subtract
the upper bound for $C(y)$. The support inequality for the section of
$a\boxplus r$ gives the desired pairing bound after evaluation at $s$.
This is P.M49599 lines 20–62 under the stated laws. The calculation uses
no mean-zero assumption.

## Keeping the point at infinity

The [two inclusions](AffineInterpolation.lean#L28-L51) agree on residues.
A finite node can enter the algebraic closure directly or via the
projective line over the prime field. The extensions of the data agree
there, so [node congruence identifies the interpolants](AffineInterpolation.lean#L122-L131).
For a list of distinct nodes the same argument justifies
[indexed interpolation](AffineInterpolation.lean#L85-L102). See P.M46990
lines 21–24 and 30–31, P.M67832 lines 44–48 and P.M78494 lines 17–74.

[ProjectivePairIdentity](ProjectiveExchange.lean#L55-L65) keeps the
quantifiers over all projective sets and points of P.M89833 lines 71–79.
[Restricting to finite points](ProjectiveExchange.lean#L70-L77) proves the
residue version needed in P.M78494 lines 115–125. This implication only
goes from the projective identity to the affine one.

**Still required.** The proof assumes the projective laws, the projective
pair identity, the level system, the coordinate experiment identification
and the agreement of the fibre operations with the metric cone, including
box addition. It does not construct the archive's global filtration cone
or prove that the limits in P.M67832 lines 41–43 and P.M81457 lines 16–18
provide these inputs.
