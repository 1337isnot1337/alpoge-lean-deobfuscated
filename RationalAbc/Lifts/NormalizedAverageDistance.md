# Normalized Average Distance in Hadamard Metric Cones

The average-distance estimate (`P.M32704`, lines 14–285; `P.M54950`, lines 21–81, 152) shows that a weighted combination of $K + 2$ points in a Hadamard metric cone $X$—two exceptional points at full weight $1$ and $K = \lceil t^7 \rceil$ regular points at weight $1/2$—concentrates tightly around its reference point $q(\sigma)$ once normalized by the total weight $W + 2 = K/2 + 2$. For $t \ge 10^6$, $u = t^{-1}$, and radial level $\nu = \mathrm{lower}\cdot\sqrt{(2j+1)\,\mathrm{gap}}$, the normalized average lies within $3\,\mathrm{lower}\,(u^5/\sqrt{t} + u^8)$ of $q(\sigma)$.

## Splitting the Error Along a Single Ray

Write $h$ for the combined point and $V = q(0) \boxplus_2 q(-1)$ for the box sum (doubled geodesic midpoint) of the two full-weight slots. Along any single ray the box operation agrees with scalar addition, so $(W + 2)\cdot q(\sigma) = (W\cdot q(\sigma)) \boxplus_2 (2\cdot q(\sigma))$. Inserting $W\cdot q(\sigma) \boxplus_2 V$ via the triangle inequality and using the fact that adding a common box summand does not increase distance (`P.M32704`, lines 270–280) separates the normalized distance into a shifted term $A$ and an exceptional term $B$:
$$\frac{1}{W+2}\, d\bigl(h,\, (W+2)\cdot q(\sigma)\bigr) \le \frac{1}{W+2}\Bigl(\underbrace{d\bigl(h,\, W\cdot q(\sigma) \boxplus_2 V\bigr)}_{A} + \underbrace{d\bigl(V,\, 2\cdot q(\sigma)\bigr)}_{B}\Bigr).$$

The exceptional term $B$ is controlled directly by the two-slot metric identity (`P.M54950`, lines 73–76; `P.M32704`, lines 267–269): $B^2 = 2\,\mathrm{lower}^2\,\mathrm{gap} \le 2\,\mathrm{lower}^2 u^2$. Dividing $B = O(\mathrm{lower}\cdot u)$ by $W + 2 \gtrsim t^7/2$ immediately pushes this contribution down to $3\,\mathrm{lower}\,u^8$.

## Exact Cancellation of the Leading Quadratic Terms

Bounding $A$ is subtler because a direct triangle inequality gives only $A = O(K\nu)$. Instead, concavity of the polar pairing $\langle z, \cdot\rangle$ along geodesics yields superadditivity in the second variable and the quadratic upper bound (`P.M32704`, lines 20–27):
$$A^2 \le d(h, V)^2 - 2W\langle h, q(\sigma)\rangle + W^2 \nu^2 + 2W\langle q(\sigma), V\rangle.$$

Three matching inputs force every $O(K^2\nu^2)$ and $O(K\nu^2)$ term to cancel:

1. **Two-slot perturbation bound** (`P.M54950`, lines 60–61; `P.M32704`, lines 235–239): Because each of the $K$ half-weighted points has norm $\nu/2$, removing them moves $h$ to $V$ by at most $K(\nu/2) = W\nu$, giving $d(h, V)^2 \le W^2\nu^2$.
2. **Exceptional polar identity** (`P.M54950`, lines 73–76; `P.M32704`, line 260): $\langle q(\sigma), V\rangle = 2\nu^2 - \mathrm{lower}^2\,\mathrm{gap}$.
3. **Test-family lower pairing bound** (`P.M32704`, lines 60–97, 204–255): A nearby test family $\gamma$ with uniform norm $\mu \ge \nu - 3u$ and $d(\gamma(\tau), q(\tau)) \le 3u$ (`P.M54950`, lines 50–53) controls $\langle h, \gamma(\sigma)\rangle$. Full-weight slots lose at most $6u$ by the triangle inequality, while half-weight slots lose at most $(3u)^2/\nu \le 6u$ by the quadratic half-scale estimate (`P.M54950`, lines 47–48; `P.M32704`, lines 212–234), summing to $S \ge (2 + W)\nu - 6(K+2)u$.

With scale penalty $D = \mathrm{lower}(\mathrm{upper} - \mathrm{lower})$ and $\delta = D/(\nu - 1)$, the exact identity $\nu\delta = D + \delta$ isolates $D$ from a remainder $\delta \le 8\,\mathrm{lower}\cdot u$ using the radial bounds $\mathrm{lower}\cdot u/2 \le \nu \le \mathrm{lower}$ (`P.M32704`, lines 65–75, 151–165). Shifting the pairing from $\gamma(\sigma)$ back to $q(\sigma)$ via Lipschitz continuity of $\langle h, \cdot\rangle$ (`P.M32704`, lines 251–252) and $\|h\| \le (2 + W)\nu$ (`P.M32704`, lines 14–16, 29–33, 248–250) adds losses bounded by $44K\,\mathrm{lower}\cdot u$. Since $\mathrm{lower} \ge t^{20}/2$ vastly dominates $K \le t^7 + 1$, the ratio $44K \le \mathrm{lower}\cdot u^3$ (`P.M32704`, lines 40–58) absorbs all lower-order errors into $\mathrm{lower}^2 u^4$:
$$\langle h, q(\sigma)\rangle \ge (2 + W)\nu^2 - D - \mathrm{lower}^2 u^4.$$

## Emergence of the $u^5/\sqrt{t}$ Decay Rate

Substituting all three bounds into the expansion of $A^2$ (`P.M32704`, lines 259–266), the quadratic radial terms vanish identically:
$$W^2\nu^2 - 2W(2+W)\nu^2 + W^2\nu^2 + 4W\nu^2 = 0.$$
Moreover, the arithmetic scale width bound (`P.M54950`, lines 29–34; `P.M32704`, lines 169–177) gives $D \le \mathrm{lower}^2\,\mathrm{gap} + \mathrm{lower}^2 u^4$, so the $\mathrm{lower}^2\,\mathrm{gap}$ terms from $2WD$ and $-2W\,\mathrm{lower}^2\,\mathrm{gap}$ also cancel, leaving only the fourth-order residual
$$A^2 \le 2W\bigl(2\,\mathrm{lower}^2 u^4\bigr).$$

Taking square roots and normalizing by $W + 2 > W$ (`P.M32704`, lines 99–128) yields $A/(W+2) \le 2\,\mathrm{lower}\,u^2/\sqrt{W}$. Because $W = K/2 \ge u^{-7}/2$, the factor $1/\sqrt{W}$ supplies $\sqrt{2}\,u^{7/2} = \sqrt{2}\,u^3/\sqrt{t}$, producing the final bound
$$\frac{A + B}{W + 2} \le 3\,\mathrm{lower}\left(\frac{u^5}{\sqrt{t}} + u^8\right).$$

## Balance of the Parameter Hierarchy

The choice $K = \lceil t^7 \rceil$ threads two competing requirements (`P.M32704`, lines 40–58, 130–188):

- **$K$ large enough ($K \ge t^7$):** Provides $1/\sqrt{W} = O(u^3/\sqrt{t})$ averaging decay on the $O(\mathrm{lower}^2 u^4)$ residual and $1/W = O(u^7)$ suppression on the $O(\mathrm{lower}\cdot u)$ exceptional-slot error.
- **$K$ small enough ($44K \le \mathrm{lower}\cdot u^3$):** Keeps the $O(K\,\mathrm{lower}\cdot u)$ slot-discretization and test-family shift losses strictly inside the $\mathrm{lower}^2 u^4$ error budget, preserving exact cancellation through the end of the reduction (`P.M32704`, lines 192–285; `P.M54950`, lines 78–81, 152).
