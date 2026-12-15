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
ceiling, a two-case induction (`P.M11478`, lines 15–20) places every $G_j$
below the ceiling. For any $\rho \ge 1$, the normalization estimate
(`P.M11478`, lines 22–34) controls $\mathrm{normalize}_l(\rho \cdot q_j)$
by $l \cdot G_{j+1}$ via a pointwise cutoff comparison on a support set
$S \subseteq \mathbb{R}$. Inside $S$, the indicator leaves the weight $a(\mu)$
intact so $\min(a(\mu), b(\mu)) \le \mathbf{1}_S(\mu) a(\mu)$ is immediate;
outside $S$, nonnegativity and the support inclusion force $a(\mu) = 0$,
yielding $\min(0, b(\mu)) \le 0$.

## Three-Point Projective Charts and Box Additivity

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
