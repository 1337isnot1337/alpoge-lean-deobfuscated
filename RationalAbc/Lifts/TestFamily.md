# Normalized Test Families in a Hadamard Metric Cone

Given a reference family $q : \mathbb{Z} \to X$ of constant radial norm $\nu \ge 2$ in a Hadamard metric cone $X$ with vanishing zero-coordinate, the construction of `P.M46390` (lines 75–167; parameters and conclusion in `P.M54950`, lines 21, 24, 29–34, 39–41, 50–53) produces a normalized test family $\gamma : \mathbb{Z} \to X$ of constant norm $\mu$ that stays within distance $3/t$ of $q$ while satisfying a quantitative polar-pairing lower bound against any finite combination supported on $h + 2 = \lceil t^7 \rceil + 2$ disjoint slots.

## 1. Separation of Shifts and Slots in Characteristic $p$

Finite combinations are formed by assigning values to integer points embedded in the one-point compactification $K \cup \{\infty\}$ of a field $K$ of characteristic $p$ and extending by zero (`P.M46390`, lines 12–49). Two integer index sets are used:
- **Positive shifts**: $c'_i = i + 1$ for $0 \le i < k$, where $k = \lceil l \rceil$;
- **Nonpositive slots**: $s_j = -j$ for $0 \le j < h + 2$, where $h = \lceil t^7 \rceil$ (`P.M46390`, lines 62–73, 88–99).

From $t \ge 10^6$ and $l \ge t^{20}$, the elementary power comparison $t^7 + 3 \le t^7 \cdot t \le t^7 \cdot t^{13} = t^{20} \le l$ yields $k \ge 3$ and, together with $h < t^7 + 1$, $k < l + 1$, and $2l \le p$, the strict characteristic margin
$$h + 1 + k < (t^7 + 1) + 1 + (l + 1) = (t^7 + 3) + l \le 2l \le p$$
(`P.M46390`, lines 76–95). Whenever two integers satisfy $a < b$ and $b - a < p$, their difference cannot be a multiple of $p$, so their images in $K$ are distinct (`P.M46390`, lines 51–60). Because the total span across both sets is at most $k - (-(h + 1)) = h + 1 + k < p$, the shifts and slots are each injective in $K$ and mutually disjoint (`P.M46390`, lines 62–73, 136–142). Injectivity ensures that extension by zero recovers prescribed values and that the shift support has exact cardinality $k \ge 3$ (`P.M46390`, lines 33–48).

## 2. Normalization and Distance Control

Let $g(\sigma)$ denote the combination of the shifted values $z_i = q(i + 1)$ evaluated at $\sigma \in \mathbb{Z}$, and set
$$\gamma(\sigma) := k^{-1} \cdot g(\sigma), \qquad \mu := k^{-1} \|g(0)\|$$
(`P.M46390`, lines 98–105). Because the combination norm is independent of the evaluation point, $G := \|g(\sigma)\| = \|g(0)\|$ is constant in $\sigma$, and radial homogeneity of the cone norm gives $\|\gamma(\sigma)\| = k^{-1} G = \mu$ (`P.M46390`, lines 102–108).

Radial homogeneity of the metric scales distances by $k^{-1}$. Rewriting $q(\sigma) = k^{-1} \cdot (k \cdot q(\sigma))$ and applying the approximation bound $d(g(\sigma), k \cdot q(\sigma)) \le 3l/t$ (`P.M54950`, lines 39–41) yields
$$d(\gamma(\sigma), q(\sigma)) = k^{-1} d(g(\sigma), k \cdot q(\sigma)) \le \frac{3}{t} \cdot \frac{l}{k} \le \frac{3}{t},$$
where the final step uses $l \le \lceil l \rceil = k$ (`P.M46390`, lines 109–116).

## 3. Linearizing the Quadratic Norm Defect

Let $\Delta$ denote the arithmetic scale defect from `P.M54950` (line 24), equal to the product of the lower scale and the gap between the upper and lower scales. Subadditivity of the combination norm on the $k$-point shift support gives $G \le \sum_{i=0}^{k-1} \|q(i+1)\| = k\nu$, so the norm defect $k\nu - G$ is nonnegative (`P.M46390`, lines 101, 122).

The quadratic approximation hypothesis supplies $(k\nu)^2 - 2k\Delta \le G^2$ (`P.M54950`, lines 39–41). To convert this squared bound into a linear estimate on $k\nu - G$, observe that the radial norm is $1$-Lipschitz by the triangle inequality, so
$$\nu - k^{-1}G \le \bigl|\|q(\sigma)\| - \|\gamma(\sigma)\|\bigr| \le d(\gamma(\sigma), q(\sigma)) \le \frac{3}{t} \le 2$$
(`P.M46390`, lines 123–127). Multiplying by $k$ gives $G \ge k(\nu - 2)$, which implies $k\nu + G \ge 2k(\nu - 1) > 0$ since $\nu \ge 2$. Factoring the difference of squares then gives
$$2k(\nu - 1)(k\nu - G) \le (k\nu + G)(k\nu - G) = (k\nu)^2 - G^2 \le 2k\Delta,$$
and cancelling $2k(\nu - 1) > 0$ yields the linear defect bound
$$k\nu - G \le \frac{\Delta}{\nu - 1}$$
(`P.M46390`, lines 121–135).

## 4. Disjoint-Support Polar Pairing

For any zero-coordinate slot values $a_0, \dots, a_{h+1} \in X$, the slot and shift supports are disjoint and the shift support has cardinality $k \ge 3$. Applying the disjoint-support polar-pairing inequality with scaling parameter $r = k$ and zero auxiliary assignment (`P.M46390`, lines 143–151) gives
$$\sum_{j=0}^{h+1}\left(\frac{G^2}{k} - d(a_j, \gamma(s_j))\,G\right) - G(k\nu - G) \le \langle C(a)(\sigma), g(\sigma) \rangle,$$
where $C(a)(\sigma)$ is the combination of $(a_j)$ on the slots $(s_j)$ evaluated at $\sigma$ (`P.M46390`, lines 147–154).

Factoring $G \ge 0$ out of the left-hand side and replacing $k\nu - G$ by the upper bound $\Delta / (\nu - 1)$ gives
$$G \left(\sum_{j=0}^{h+1}\bigl(k^{-1}G - d(a_j, \gamma(s_j))\bigr) - \frac{\Delta}{\nu - 1}\right) \le \langle C(a)(\sigma), g(\sigma) \rangle$$
(`P.M46390`, lines 156–163). Finally, multiplying both sides by $k^{-1} > 0$ and using symmetry and radial homogeneity of the cone inner product, $k^{-1}\langle C(a)(\sigma), g(\sigma) \rangle = \langle C(a)(\sigma), k^{-1} \cdot g(\sigma) \rangle = \langle C(a)(\sigma), \gamma(\sigma) \rangle$, yields the normalized test-family inequality
$$\mu \left(\sum_{j=0}^{h+1}\bigl(\mu - d(a_j, \gamma(s_j))\bigr) - \frac{\Delta}{\nu - 1}\right) \le \langle C(a)(\sigma), \gamma(\sigma) \rangle$$
(`P.M46390`, lines 154–155, 164–166; `P.M54950`, lines 50–53).
