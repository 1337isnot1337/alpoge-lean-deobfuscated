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

## Why two consecutive levels appear

Take a jointly uniform pair of rows $E_1,E_2$. For a finite point $s$
the [new rows](ProjectiveRows.lean#L21-L53) are $E_1+sE_2,E_2$, using
the least nonnegative representative of $s$. At infinity the rows swap.
Both maps are bijections, so the two new rows $R_1,R_2$ remain jointly
uniform. This uses the first conclusion of P.M07926 lines 320–329.

Fix a level $l$. Write $T_m(E)$ for the value of a [one-row
combination](ProjectiveRows.lean#L59-L72) whose only weight is a unit
at index $m$, with indices counted from one. Thus $T_0$ has all weights
zero. By additivity and restriction to each row, the [shifted pair
combination](ProjectiveRows.lean#L108-L119) is
$D(s)=T_{j+1}(R_1)\boxplus T_j(R_2)$. This works at $j=0$ too.
The diagonal of the [Gram form](ProjectiveRows.lean#L121-L131) gives
$\|D(s)\|^2=(2j+1)L$, where $L=\operatorname{logRatio}(\eta)$.
P.M99009 lines 57–79 and 90–97 instead use the original level operators
and their orthogonality.

The [per-level hypothesis](LevelSegments.lean#L54-L67) takes the first
two equalities from P.M26719 lines 68–77 for these $T_m$. It lets the
first row move from $T_j$ to $T_{j+1}$ along a [segment](LevelSegments.lean#L24-L36)
with parameter $0\le\alpha\le1$. The second stays at $T_j$.
The condition on the node count $d$ is $2e^L\le d\alpha$. At $\alpha=1$
we use the [definition](SizeWindow.lean#L23-L25)
$L=\log((1+\eta/2)/(1-\eta/4))$. For $0<\eta<1/4$,
[exp_logRatio_le](SizeMass.lean#L180-L182) gives $e^L\le1+\eta$.
Thus $2e^L<5/2<3\le d$.
Write $a,b$ for the lower and upper ends of the level window, and $h$
for the interpolant of $aD$ evaluated at $s$. [Substitution](LevelSegments.lean#L72-L89)
gives the two equalities of P.M89833 lines 71–79,

$$
\|h\|^2=d^2 a^2(2j+1)L-2da(b-a)+(b^2-a^2),
\qquad d_X(h,daD(s))^2=b^2-a^2.
$$

This yields [one elementary exchange](LevelSegments.lean#L91-L95).
The specialization follows P.M99009 lines 82–100. To use an external
family $G_m$ as in the archive, one must identify $T_{j+1}(E)$ with
$G_{j+1}(E)$ for uniform $E$ (P.M99009 lines 104–109), and check the
zero index separately (lines 73–76). The internal splitting by unit
spikes makes neither identification. The [profile calculation](WindowMoments.md)
derives the first two segment laws from a geometric decomposition and
transfers them from such an external family under its singleton agreement
and zero-index condition.

## Passing the off-node estimate to the limit

The [density argument](OffNodes.lean#L83-L114) can supply the
`off_nodes` field before the projective record is constructed. Let
$h_k\to h$ be the sections for the finite stages and assume the
off-node estimate at stage $k$ holds for tests realized at stage $k$.
For a prescribed test $y$, [choose](OffNodes.lean#L26-L37) a stage
$f(n)\ge n$ and a test $y_n$ there within $1/(n+1)$ of $y$.
This alignment matters because a test from another stage need not be
admissible. The choice uses only one of the two approximations in
P.M41177 lines 52–56.

Now $h_{f(n)}\to h$. Evaluation preserves norms and increases pairings,
so the distance formula makes it nonexpansive. The [two local bounds](OffNodes.lean#L39-L64)
of P.M77331 lines 26 and 36–37 give joint continuity of the probe by
squeezing from both sides, as in P.M41737 lines 16–35. Taking limits
in the finite estimate gives
$\langle h,y\rangle/\xi\le B_v(\xi^{-1}h(v),y)$ for $v\notin N$,
$|N|\ge2$, $\xi>0$ and $\xi\ge |N|-2$.
This is the passage in P.M25508 lines 92–107 to P.M81457 lines 64–66.
The finite estimate of P.M25508 lines 80–90, density and section
convergence remain hypotheses.
