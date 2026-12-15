# How to compare consecutive levels

[The Lean file](AdjacentLevelOrder.lean) separates three arguments from
project 11. Each theorem lists the data it needs from the surrounding
construction.

## Isolating a summand

In `split_independent_sum` (`P.M80285`, lines 8–13), take $i\in S$
and a tuple $x$ whose entries belong to their respective carriers on $S$.
The independence hypothesis applies to **every** subset of $S$ omitting
$i$. Use it for $S\setminus\{i\}$. The assumed insertion rule for the
total $T$ and the identity $\{i\}\cup(S\setminus\{i\})=S$ then give

$$
T(S, x) = e_i(x_i) + T(S \setminus \{i\},\, x).
$$

## Comparing two levels

Fix one label $a$ and a transition $j$ allowed by the tower. Move $G_j$
up one level and call the result $x$. Write $y=G_{j+1}$. The local
comparison in `P.M91840` (lines 13–20) has three conclusions.

1. $x\preceq_a y$.
2. The box $b=y\boxplus x$ is regular at $a$.
3. $b\preceq_a b$.

The third conclusion matters because the comparison relation need
not be reflexive on every element. `Certificate` assumes the rules
that yield these facts from a valid witness. The abstract witness
can have any type. Its construction, and the geometric proofs of the
rules from the original lift, are inputs here.

The useful next step is to compare $G_j$ and $G_{j+1}$ at **any**
common level $n>j$. In `adjacent_level_order` (`P.M91840`, lines 22–35),
the proof transports all three facts to level $n$. Coherence makes
lifting $G_j$ in two stages agree with lifting it directly. Preservation
of the box operation identifies the transported box with the box of
the transported elements, in the same order.

## Two reduction estimates

`reduction_log_bound` (`P.M52037`, lines 13–34) assumes natural
numbers $k,R$, a real $\lambda\ge2$, and
$k\le\lambda$, $R\le\lambda^2$, $0\le H\le\lambda$. Hence

$$
kR\le\lambda^3,\qquad
\log(2HkR)\le 2HkR\le\lambda^2\lambda^3=\lambda^5.
$$

For $2HkR=0$ the Lean inequality uses `Real.log 0 = 0`.

For `reduction_distance` (`P.M52037`, lines 35–43), assume
$d(s_a,r_a(q))\le\rho_5$ for **all** integer pairs $q$ satisfying
the off-locus condition. A non-excluded $Q$ makes $q=(Q,1)$ such a
pair, and the evaluation rule gives $r_a(Q,1)=m_a(Q)$. The other input
is $d(m_a(Q),w_a(x))\le B$. Since the radii decrease from $\rho_0=1$,
the triangle inequality gives

$$
d(s_a, w_a(x)) \le d(s_a, m_a(Q)) + d(m_a(Q), w_a(x)) \le \rho_5 + B \le B + 1.
$$
In `P.M52037` (lines 28–34), this pointwise bound is combined with an exceptional-prime density intersection (using $\rho_5 \le \rho_1$) and reduction over $\overline{\mathbb{F}_p}$ for primes $p \ge k$ to control the metric discrepancy outside a small exceptional set.

## 4. Structural Synthesis

Together, these three results separate combinatorial splitting, hierarchical order transport, and metric reduction error. The finite-sum decomposition of `P.M80285` isolates single-index terms without disturbing the remaining set; the tower transport of `P.M91840` lifts local order and box-regularity certificates uniformly to any common upper level; and the bounds of `P.M52037` convert polynomial degree hypotheses into a fifth-power logarithmic ceiling and an additive unit metric margin.
