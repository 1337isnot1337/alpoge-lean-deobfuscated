# The Preliminary Lift Step and Three-Point Projective Splitting

The single preliminary lift step (`P.M11478`, lines 15–152) packages the
precision-by-precision invariants needed to advance a lift sequence
$(G_j, q_j)$ over $\mathbb{Z}/p^{j+1}\mathbb{Z}$. For any precision $j < n$
within the logarithmic budget $n \log p \le t^2$, it certifies three things:
ceiling dominance of the iterates, normalization control of the rescaled
output $q_j$, and a quantitative splitting inequality for three-point
interpolation followed by cone reduction.

## Ceiling Bounds and Support-Cutoff Normalization

Since $G_0$ equals the ceiling and each step yields $G_{j+1}$ below the
ceiling, splitting the index into zero and successor cases proves
the ceiling bound for every $G_j$ (`P.M11478`, lines 15–20).

### Why the normalized output is below the next lift

Two signals come from **one operator** at this step. The next iterate
has radius $1$ and indicator profile on the open interval $I$. The
output $q_j$ has radius $u_+$ and the tent profile

$$
w(\mu)=\max(0,\min(u-\mu,2\mu-2d)),\qquad
d=l(1-\eta/4),\quad u=l(1+\eta/2),\quad I=(d,u).
$$

Here $u_+=\max(0,u)$. Scale the next iterate by $l$, giving profile
$l\,\mathbf 1_I$. Scale the output by $\rho\ge1$, then clip it at
$l$. This is allowed because $0<l\le\rho u_+$, $w\le u_+$ and $w$
vanishes outside $I$. To see the support claim, a positive minimum
forces both $\mu<u$ and $d<\mu$.

The two radii now coincide, and the profile comparison is

$$
\min(l,\rho w(\mu))\le l\,\mathbf 1_I(\mu).
$$

Inside $I$ the minimum is at most $l$. Outside $I$ both sides vanish,
including at the endpoints. This proves the comparison needed for
`normalized_output` (`P.M11478`, lines 22–34). The scaled indicator
is the case $S=I$ in `P.M49388`, lines 67–71.

The teaching theorem takes the two unscaled lifts, the scaling and
clipping rules, regularity and monotonicity as hypotheses. It proves
the conditions for clipping and compares the resulting profiles.
The geometric construction of the operator remains an input.
The underlying rules appear in `P.M09112`, `P.M41081` (lines 69–71) and `P.M52542` (lines 15–23).

## Three-Point Projective Charts and Box Additivity

The next argument assumes the chart identities in `StepData`,
including additivity on the chart, centeredness, and the reduction
formula at the single evaluation point $6$. `PrecisionBounds`
supplies the threshold estimate.

The splitting inequality (`P.M11478`, lines 55–136) examines the three
scaled samples $x_i = l \cdot \mathrm{upper}(G_j)(A_1 + s_i A_2) \boxplus_2
l \cdot G_j(A_2)$ at distinct slopes $s_0, s_1, s_2 < 7$ (`P.M11478`, lines
52–53). For $p \ge 7$, reducing $s_i$ modulo $p$ embeds these slopes
injectively as finite points in $\mathrm{OnePoint}(\mathbb{Z}/p\mathbb{Z})$
(`P.M11478`, lines 66–73). Injectivity lets an independent perturbation
$c : \mathrm{Fin}\,3 \to F$ extend by zero to a chart $c'$ preserving
$Z$-measurability on the three-point support (`P.M11478`, lines 71–82).
Matching $x$ with the affine signal chart $X$ (`P.M11478`, lines 38–43,
66–78) transfers chart additivity to three-point interpolation at $6 \in
\mathbb{Z}/p\mathbb{Z}$: $I_6(x \boxplus_2 c) = I_6(x) \boxplus_2 I_6(c)$
(`P.M11478`, lines 79–87).

## Independence, Centeredness, and the Quantitative Constant

Reducing $u = I_6(x)$ by $R_\theta$ produces $q_j(A_1 + 6 A_2) \boxplus_2
\gamma(\eta, l) \cdot G_j(A_2)$ via chart reduction and evaluation at $6 < p$
(`P.M11478`, lines 95–101). Centeredness of this reduced target follows from
uniformity of $(A_1, A_2)$: the affine coordinate $A_1 + 6 A_2$ and $A_2$ are
uniform and independent, so regularity of $q_j$ and $G_j$ yields centered,
independently measurable summands whose box sum is centered (`P.M11478`,
lines 102–107). The reduction estimate (`P.M11478`, lines 108–109) then
bounds $d(R_\theta(u \boxplus_2 z), R_\theta(u) \boxplus_2 R_\theta(z))^2$ by
$(2\|u\| + 2\theta\sqrt{H(A_1,A_2)})\|R_\theta(z)\|$. From $(j+1)\log p \le
t^2$ (`P.M11478`, lines 46–50), each sample satisfies $\|x_i\| \le 2lt$
(`P.M11478`, lines 110–121), giving $\|u\| \le 6lt$ (`P.M11478`, lines
122–124), while $\sqrt{H(A_1,A_2)} = \sqrt{2(j+1)\log p} \le \tfrac{3}{2}t$
and $\theta \le 2l$ give $\theta\sqrt{H(A_1,A_2)} \le 3lt$ (`P.M11478`, lines
125–132). Since $2(6lt) + 2(3lt) = 18lt \le 20lt$, the splitting bound and
full preliminary step follow (`P.M11478`, lines 133–152).
