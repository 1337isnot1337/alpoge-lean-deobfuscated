# Rational Approximation, Equivariant Lifting, and Diagonal Assembly

The argument in Project 11 (`P.M01936` and `P.M90697`) bridges local prime-power residue data and global rational
approximations across a hierarchy of levels. It rests on four mechanisms: loss-free residue descent, a two-stage
equivariant lift driven by nonexpansive shifts, conjugacy-based uniformity from one representative, and a triangular
induction converting logarithmic size hypotheses into diagonal rational approximations.

## 1. Loss-Free Residue Descent (`P.M01936`, lines 12–17)

At each prime $p$, an integer model $V : \Omega \to \mathbb{Z}$ is tested against a regular map $E : \Omega \to \mathbb{Z}/p^n\mathbb{Z}$
agreeing with $V \bmod p^n$ outside an exceptional sample set of measure at most $J^{-4}$. Because the canonical
reduction $\mathbb{Z}/p^n\mathbb{Z} \to \mathbb{Z}/p^j\mathbb{Z}$ ($j \le n$) commutes with reducing integers, any sample failing modulo $p^j$
must already fail modulo $p^n$. Monotonicity of the sample measure therefore preserves regularity and retains the
exact exceptional bound $J^{-4}$ at every lower level $j$ with zero measure loss.

## 2. Two-Stage Rational Lifting and Equivariant Transport (`P.M01936`, lines 33–89)

Given a rational point $u$ of radius $R$ and height $B$ within distance $e$ of a local base outside a prime set of
cost $\sigma$, the core step lifts every admissible bounded model $V$. When no primes are active, monotonicity returns
$u$ immediately (lines 43–45). Otherwise, the construction proceeds in four stages:

1. **Independence via rearrangement (lines 46–59).** A permutation $g$ of $\Omega$ replaces $V$ by $V' = V \circ g^{-1}$
   so that $V'$ is independent of the ambient coordinate $Z$, preserving locality and the sup-norm bound on $|V|$
   while establishing the logarithmic scale condition on $Q$.
2. **Two rational increments (lines 33–38, 60–64).** One first approximates the shifted point $u$ to error $1$ (cost
   $\tau_1$) at radius $R + \lambda t^2 + 1$ and height $B + \lambda^{17}$, then corrects relative to the shifted local base
   within an additive error of $1$ (cost $\tau_3 \le \tau_1$) at radius $R + \lambda t^2 + 2 \le \lambda^3$ and height
   $B + \lambda^{17} + \lambda^{137}$. Since $\lambda \ge 2$, $\lambda^{17} + \lambda^{137} \le 2\lambda^{137} \le \lambda^{138}$ absorbs both height steps.
3. **Nonexpansive metric assembly (lines 65–85).** Common translation is nonexpansive, so the base discrepancy $\le e$
   survives shifting unchanged. Descending any level-$n$ test $E$ to level $j$ supplies a target comparison error
   $\le \delta + 2$; two triangle inequalities yield total error $e + \delta + 4$ outside a prime set of cost $\le \sigma + 2\tau_1$.
4. **Equivariant return (lines 86–89).** Applying $g^{-1}$ preserves rationality bounds and, by target equivariance,
   transports the lift from $V'$ back to the original model $V$.

## 3. Uniform Control from One Representative (`P.M01936`, lines 91–105)

Instantiating the lift on the canonical representative $V_0(\omega) \in [0, m)$ of a modulo-$m$ seed automatically
satisfies $|V_0| \le m$ (lines 91–96). Choosing one level-$n$ test $E_0$ per prime gives a rational lift within
$e + \delta + 4$ of the reduced target and within $c$ of the reference point outside an extra cost $\tau_3 \le \tau_1$ (lines 97–99).
Because any two regular level-$j$ tests are conjugate and the target distance is equivariantly invariant (lines 100–105),
the triangle inequality transfers the bound uniformly to all regular $E$ with error $e + \delta + 4 + c$ and cost $\sigma + 3\tau_1$.

## 4. Triangular Induction and Exponential Size Assembly (`P.M90697`, lines 16–56)

Compatible lower-level families and numerical data are chosen once across all primes before induction (lines 21–26).
A two-index induction then fills $0 \le k \le j \le n$ (lines 27–34): from row $0$, each step deduces $P(k+1, j+1)$
from $P(k, j+1)$ and $P(k, j)$, reaching the diagonal $P(j, j)$ where small-model estimates give a rational point $y$
of radius $t + 1$ and height $\lambda^{256}$ with lift tolerances $(\varepsilon_6, \varepsilon_6)$. When $\text{base} \ge 1$, $z \le 30\log(\text{base})$,
and $\text{exponent}(j) \ge 30$ (lines 45–54), $e^z \le \text{base}^{30} \le \text{base}^{\text{exponent}(j)} + 2$ feeds exponential-size
models $|V| \le e^z$ into the diagonal lift. Comparing against an external target within $(\varepsilon_6, \varepsilon_6)$ for $\varepsilon_6 \le \varepsilon_1$
via subadditivity and the triangle inequality (lines 38–56) gives global error and prime cost at most $2\varepsilon_1$.
