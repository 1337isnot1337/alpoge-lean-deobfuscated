# Initial Box Comparison: Shear Propagation, Conjugation, and Projection

In `P.M01995`, a chain of $n$ elementary modular boxes with rapidly decaying moduli
$q_0 > q_1 > \dots > q_n$ is upgraded into two matched estimates at a single radially
normalized cone point $\tilde{u} = a \cdot u$: an approximate translation symmetry on
any coordinate $X_i$ for $p^{n-i}$-divisible shifts, and a single-coordinate cone
comparison extracted from an aggregate bound across all $n$ coordinates.

## 1. Modulus Separation and Backward Shear Propagation (lines 16–36, 39–174)

The decay law $q_{k+1} J^{45} \le q_k$ with $J > 1$ and $q_k \ge 2$ forces strict
monotonicity $q_b < q_a$ for $a < b \le n$ (lines 24–36). Because all moduli are
distinct, the $k$-th box generator—supported only on coordinates $q_k$ and $q_{k+1}$—
fixes every earlier coordinate $X_j$ for $j < k$ (lines 91–107).

Backward induction (lines 39–174) builds $\gamma_{r+1} = \gamma_r g_k$ at $k = n-r-1$.
Since $\gamma_r$ fixes $X_k$, pulling back the shear $g_k^* X_k = X_k + p\,\mathrm{rep}(X_{k+1})$
gives $\gamma_{r+1}^* X_k = X_k + p\,\mathrm{rep}(Y)$ with $Y = \gamma_r^* X_{k+1}$
(lines 108–118). For any $\tau$ fixing the observed set $I$ (hence $X_k$) and shifting
$X_n$ by $S(T)$, the induced shift on $\gamma_{r+1}^* X_k$ fails to equal $p^{r+1} S(T)$
only if $Y$ failed to shift by $p^r S(T)$ or adding $p^r S(T)$ to $\mathrm{rep}(Y)$
wrapped modulo $q_{k+1}$ (lines 153–174). Because $p \ge 1$, $|p^{r+1} S(T)| \le m$
implies $|p^r S(T)| \le m$ (lines 119–127); renaming locality (lines 16–22, 130–141)
keeps $Y$ uniform and independent of $T$, bounding the carry probability by
$m / q_{k+1} \le m / q_n \le J^{-5}$ (lines 142–152). By the union bound and isometry,
$r$ steps yield failure mass $\le r J^{-5}$ and displacement $d(\gamma_r u, u) \le re$ (lines 84–90).

## 2. Uniform Matching, Conjugation, and Radial Scaling (lines 176–271)

Given a $p^{n-i}$-divisible shift $S(T)$ with $|S(T)| \le m$, put $S' = S / p^{n-i}$ and
realize $\tau$ shifting $X_n$ by $S'(T)$ while fixing $(T, I)$ (lines 188–207). Uniform
matching replaces $\gamma$ by $\gamma_1$ agreeing with $\gamma$ on $Z = (X_n, I)$ while
fixing $T$ (lines 190–193, 208–214). The conjugate $g = \gamma_1^{-1} \tau \gamma_1$
fixes $T$ and pulls back the failure event on $\gamma_1^* X_i = \gamma^* X_i$ without
changing its mass (lines 217–233); since $n - i \le n \le J$, the error drops from
$(n - i) J^{-5} \le J^{-4} \le J^{-3}$ (lines 234–237). Support of $u$ on $I \subseteq Z$
gives $\tau \cdot u = u$ and $\gamma_1 \cdot u = \gamma \cdot u$, so isometry yields
$d(g \cdot u, u) = d(\tau \gamma u, \gamma u) \le 2 d(\gamma u, u) \le 2ne$ (lines 238–253).
With $b \ge l/2$ and $l \ge 2$, the scale factor $a = l/b$ satisfies $a \le 2$ (lines 261–271),
and cone homogeneity scales the displacement to $d(g \cdot (au), au) \le 4ne$ (lines 254–259).

## 3. Single-Coordinate Isolation by Projection (lines 273–291)

To pass from an aggregate bound $\delta$ at weight $b$ to coordinate $i$, draw a fresh
uniform product sample $E$ independent of $Z$ and scale each coordinate model by $b$
(lines 279–289). Each model is centered and supported on $E_k$, while $u$ is fixed by
projection onto $Z$ (lines 286–290). Projecting onto $(E_i, Z)$ kills all independent
centered components $k \ne i$, preserves the $i$-th model and $u$, and uses the same
nonexpansive projection after any $Z$-measurable shift of $E$. This transfers $\delta$
to coordinate $i$; rescaling by $a = l/b \le 2$ restores weight $l$ on $a \cdot u$ with bound $2\delta$.
