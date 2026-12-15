## Sample Selection and Leave-One-Out Energy Stability

Given $km$ target points $z_1, \dots, z_{km}$ on the sphere of radius $r$ in a
Hadamard metric cone $X$ (all sharing an integral radius $R$), MIT Project 11
(`P.M50694`, lines 102–166) selects $k$ distinct coordinates
$x : \mathrm{Fin}\,k \to \{1, \dots, km\}$ whose lift $F_D$ approximates the
full family in mean square after rescaling by $k^{-1}$:
$$\mathbb{E}_{s \in \{1,\dots,km\}}\!\left[d\!\left(z_s,\, k^{-1} F_D(s, 1)\right)^2\right] \le r^2 - \left\|k^{-1} F_D(0, 1)\right\|^2 + \frac{4r^2}{k}.$$
This improves on $r^2$ by the negative energy $-\|k^{-1} F_D(0,1)\|^2$ at cost $4r^2/k$.

### 1. Stratified Block Sampling and One-Slot Stability
Partition $\{1,\dots,km\}$ into $k$ disjoint blocks of size $m$ via
$\mathrm{Fin}\,k \times \mathrm{Fin}\,m \simeq \mathrm{Fin}(km)$. A
configuration $\sigma : \mathrm{Fin}\,k \to \mathrm{Fin}\,m$ picks one
coordinate $x_\sigma(a)$ per block (`P.M50694`, lines 51–57). This guarantees
injectivity—so the matrices $g_a = \bigl(\begin{smallmatrix} 1 & -x_\sigma(a) \\ 0 & 1 \end{smallmatrix}\bigr)$
(`P.M50694`, lines 69–76) have separated first-row directions—while ensuring
that updating slot $b$ leaves every other slot fixed (`P.M50694`, lines 59–65).

Replacing one slot scarcely moves any evaluation (`P.M50694`, lines 12–48): for
two families $D, D'$ agreeing outside slot $b$, zeroing the point and radius at
$b$ shifts each evaluation by at most $\|D.z_b\|$ and $\|D'.z_b\|$ by the
fixed-matrix Lipschitz estimate. Once slot $b$ carries $0$, the deletion law
identifies both zeroed evaluations with the *same* $(k-1)$-slot reduced family
regardless of $D.g_b, D'.g_b$, giving $d(F_D(p), F_{D'}(p)) \le \|D.z_b\| + \|D'.z_b\| = 2r$.

### 2. Energy Balance, Resampling Coupling, and the Constant $4$
Set $G(\sigma) = \langle F_{D_\sigma}, F_{D_\sigma} \rangle$ and
$h_\sigma(x) = F_{D_\sigma}(x, 1)$. Because the degree is nonnegative and
$(-g_a(0,1), g_a(0,0)) = (x_\sigma(a), 1)$, the energy balance bounds $G(\sigma)$
by the *in-sample* pairing sum $\sum_b f_b(\sigma)$ with
$f_b(\sigma) = \langle z_{x_\sigma(b)}, h_\sigma(x_\sigma(b)) \rangle$
(`P.M50694`, lines 78–91). Since the polar pairing is $r$-Lipschitz in its
second argument on the $r$-sphere, replacing slot $b$ by $i$ alters the pairing
at the resampled coordinate by at most $r \cdot 2r = 2r^2$ (`P.M50694`, lines 115–124).

For the *full-dataset* average $E(\sigma) = \mathbb{E}_s \langle z_s, h_\sigma(s) \rangle$,
block decomposition gives $k E(\sigma) = \sum_b \mathbb{E}_i \langle z_{x_{\sigma[b \mapsto i]}(b)}, h_\sigma(x_{\sigma[b \mapsto i]}(b)) \rangle$
(`P.M50694`, lines 125–131). Inserting $\sum_b \mathbb{E}_i f_b(\sigma[b \mapsto i])$
splits $G(\sigma) - k E(\sigma)$ into two parts (`P.M50694`, lines 132–150):
1. **Exact cancellation:** Swapping $\sigma(b)$ with an independent uniform
   $i \in \mathrm{Fin}\,m$ is an involution, so $\mathbb{E}_\sigma\bigl[\sum_b (f_b(\sigma) - \mathbb{E}_i f_b(\sigma[b \mapsto i]))\bigr] = 0$.
2. **Pointwise stability:** Each slot compares $h_{\sigma[b \mapsto i]}$ with
   $h_\sigma$ at the same coordinate, costing at most $2r^2$ ($2kr^2$ total).

Pigeonhole therefore yields $\sigma$ with $G(\sigma) - k E(\sigma) \le 2kr^2$.
Since $\|h_\sigma(x)\|^2 = G(\sigma)$ for all $x$ (including $x = 0$), expanding
the squared distance gives $\mathbb{E}_s\, d(z_s, k^{-1} h_\sigma(s))^2 = r^2 + k^{-2} G(\sigma) - 2k^{-1} E(\sigma)$
(`P.M50694`, lines 152–161). Multiplying $G(\sigma) - k E(\sigma) \le 2kr^2$ by
$2k^{-2}$ turns $+k^{-2} G(\sigma) - 2k^{-1} E(\sigma)$ into $-k^{-2} G(\sigma) + 4r^2/k$,
flipping the sign of the energy and giving the exact constant $4$ (`P.M50694`, lines 93–98, 162–166).
