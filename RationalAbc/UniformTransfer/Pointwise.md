# How four coordinates replace one polynomial factor

The [preliminary problem](../UniformTransfer.lean#L36-L52) knows how to handle factors that are individual variables. The [prime selection problem](../PrimeSelection.lean#L42-L53) allows a polynomial $u_{jf}$ as a factor at stage $j$. How can we turn the polynomial into a variable and still recover the original vanishing test?

Start with data meeting the [ordinary selection conditions](ExtendedSystem.lean#L53-L61), $M\ne 0$ and $\log\max(1,|M|)\le kJ$. Follow one active factor through [the transfer](Pointwise.lean#L120-L145), project 11, P.M00169 lines 23–49. Assume $0<n\le k$, $s\le k$, and that each original finite index set has cardinality at most $k$. For preliminary thresholds $J_0,Q$ on the enlarged system with size parameter $1000k^8$, the [result](../UniformTransfer.lean#L65-L71) uses

$$
J\ge\max\{J_0,(10^4k^8(Q+1))^2\}, \qquad
\text{coefficient parameter } Q+1 .
$$

The resulting implication is [proved without additional hypotheses](Assembly.lean#L20-L29). It still takes the preliminary estimate as its premise.

## Before choosing the auxiliary prime

Write $v=u_{jf}(z)>0$. Make the first of four extra coordinates carry the integer $v$. Its position and value must be fixed before choosing $q$. Use the [enlarged modulus](ExtendedSystem.lean#L109-L117)

$$
M'= M \prod_{j<s}\prod_f u_{jf}(z).
$$

Each value divides $M'$. The [input bounds](InputBounds.lean#L106-L201) justify applying the preliminary estimate at height $4kJ$. It supplies a prime $q\le 2(4kJ)^{10}$ avoiding $M'$. This order matters because the *other three* coordinates depend on $q$.

## After choosing the auxiliary prime

Set $D=4(n+1)k^2$, $a_l=\lceil D\tau_l\rceil$, and let $W$ be the maximum monomial weight of $u_{jf}$ for these integer weights. Put

$$
I=\left\lceil \frac{J}{D\log q}\right\rceil,\qquad
d=\lfloor\log_q v\rfloor,\qquad
q^{I+d+1}=t v+r,\quad 0\le r<v .
$$

The [integer coordinates and denominator exponents](ExtendedSystem.lean#L119-L150) specify a rational point. P.M44798 lines 54–76 give the same data.

| Coordinate | Numerator $y$ | Exponent $e$ | Rational coordinate $y/q^e$ |
| --- | --- | --- | --- |
| Old variable $l$ | $z_l$ | $I a_l$ | $z_l/q^{I a_l}$ |
| Homogenizing variable $H$ | $1$ | $I$ | $1/q^I$ |
| $X_0$ | $v$ | $d$ | $v/q^d$ |
| $X_1$ | $q^d$ | $I W$ | $q^d/q^{I W}$ |
| $X_2$ | $r$ | $d+1$ | $r/q^{d+1}$ |
| $X_3$ | $t$ | $I+1$ | $t/q^{I+1}$ |

Two [relations](ExtendedSystem.lean#L152-L164) explain these choices.

* **Recover the polynomial.** Multiply each monomial of weight $b$ by $H^{W-b}$. Its denominator becomes $q^{IW}$, so the homogenized factor evaluates to $v/q^{IW}=X_0X_1$. The same homogenization preserves the zeros of the original relations.
* **Record the division.** The equation $X_2H+X_3X_0=1$ holds because its left side is $(r+tv)/q^{I+d+1}$. For example, the division alone with $q=3$, $I=2$ and $v=5$ has $d=1$, $t=16$ and $r=1$. The two summands are $1/81$ and $80/81$.

The [coordinate estimates](PointAdmissible.lean#L327-L346) and [relation estimates](Relations.lean#L298-L305) now permit the second choice of prime. We get $p>1000k^8>k$ with $p\nmid qM'$. In particular $p$ avoids $q$, $M$ and every active $v$. The divisibility of $M'$ by each $v$ gives this last fact.

## Why the vanishing test descends

The preliminary conclusion works for **every** integer representative $z'$ with $q^{e_l}z'_l\equiv y_l\pmod{p^n}$. The [descent](Descent.lean#L197-L233) chooses one such representative using $p\nmid q$, then inducts on the stage. Stage zero is the zero submodule. At stage $i+1$, the previous stage already vanishes by induction. Only the [new summand](../TerminalReduction.lean#L53-L61) remains.

For a polynomial $P$ in that summand, the [stage lift](StageLift.lean#L82-L95) gives two conclusions. The substituted polynomial has weight at most $E_i=\lceil D\gamma_i\rceil+nk$. Homogenizing it to weighted degree $p^{n-1}E_i$ gives an element of the enlarged filtration at stage $i+1$. Since $i+1\le s$, this element vanishes at $z'$ by monotonicity and the preliminary conclusion.

To see how [substitution descent](SubstitutionDescent.lean#L273-L324) returns to $z$, put $h=z'_H$. Compatibility gives

$$
q^I h\equiv1,\qquad q^{I a_l} z'_l\equiv z_l,
\qquad z'_l\equiv z_l h^{a_l}\pmod {p^n}.
$$

Thus $h$ has nonzero residue modulo $p$. Scale the Witt coordinates so that the homogenizing vector has first coefficient $1$. The [finite inverse series](Descent.lean#L72-L88) removes the remaining power of that vector through depth $n$. The old slots now agree with the integer Witt point of $z$ through the required truncation, and the homogenized vanishing gives $P(z)=0$ in the original Witt test. See P.M39741 lines 60–213, P.M69435 lines 158–218 and P.M20350 lines 27–52.

The [uniform step](../UniformTransfer.lean#L109-L124) raises both thresholds to one common value. Its [remaining inputs](../LocalAssembly.lean#L20-L26) after this transfer are the two grid extensions and the two estimates on a single local length model. The [outer square](../UniformTransfer.md) explains how their bounds combine.
