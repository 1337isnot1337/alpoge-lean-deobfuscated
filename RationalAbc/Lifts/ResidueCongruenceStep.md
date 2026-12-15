# Residue Congruence and the Transfer of Lift Estimates

The theorem in `P.M43721` upgrades an approximation of a metric-cone element $a$ by an equivariant
$p^j$-residue functional $y$ (evaluated on $p^n$-approximants to a uniform sample $X \in \mathbb{Z}/Q\mathbb{Z}$)
into three stability bounds for $\rho \cdot a$: near-invariance under bounded shifts divisible by $p^j$,
transfer of binary box-operation bounds across bounded shifts, and transfer of box-operation bounds
under addition of $X \bmod p^j$. The engine is scale separation: since $p^n \le m$, $m J^5 \le Q$, and
$J \ge 16$, modular addition in $\mathbb{Z}/Q\mathbb{Z}$ agrees with integer addition outside a wraparound
event of probability at most $m/Q \le J^{-5}$ (`P.M43721`, lines 12–15).

## 1. Simultaneous Approximation Across Bounded Shifts

Fix an auxiliary variable $T$ independent of $X$ and a shift $S(T) \in \mathbb{Z}$ with $|S(T)| \le m$.
The symmetry group provides a measure-preserving map $g$ fixing $T$ and sending $X \mapsto X + S(T) \pmod Q$.
Coupling $X$ to a uniform $E_0 \in \mathbb{Z}/p^n\mathbb{Z}$ independent of $T$ incurs error probability at
most $p^n/Q \le J^{-5}$ (`P.M43721`, lines 23–35). Pulling $E_0$ back along $g$ and subtracting $S(T)$ yields
a uniform residue $E = g^* E_0 - S(T)$ still independent of $T$ (`P.M43721`, lines 52–54).

This single variable $E$ tracks both $X$ and its translate. Outside two rare events—pullback mismatch of
$E_0$ (probability $\le J^{-5}$) and modular wraparound of $X + S(T)$ in $\mathbb{Z}/Q\mathbb{Z}$ (probability
$\le m/Q \le J^{-5}$)—non-wrapping integer arithmetic forces $E \equiv X \pmod{p^n}$ (`P.M43721`, lines 58–72).
Because $J \ge 16$, the union bound satisfies $2 J^{-5} \le J^{-4}/2$ (`P.M43721`, lines 17–21), placing $E$
within the approximation threshold so that $d(a, y(\bar{E})) \le e$, where $\bar{E} = E \bmod p^j$. Meanwhile,
reducing $E + S(T) = g^* E_0$ modulo $p^j$ cancels $S(T)$ algebraically; equivariance and isometry of the
action then give $d(g \cdot a, y(\bar{E} + S(T))) = d(a, y(\bar{E}_0)) \le e$ (`P.M43721`, lines 73–78).

Two consequences follow by scaling homogeneity and the triangle inequality:
- **Divisible shifts (`P.M43721`, lines 80–95):** If $p^j \mid S(T)$, then $S(T) \equiv 0 \pmod{p^j}$, so
  $y(\bar{E} + S(T)) = y(\bar{E})$, giving $d(g \cdot a, a) \le 2e$ and $d(g \cdot (\rho \cdot a), \rho \cdot a) \le 2\rho e$.
- **Bounded shift box transfer (`P.M43721`, lines 97–119):** If $B = S(T) \bmod p^j$ is uniform, then
  $(\bar{E}, B)$ is jointly uniform. A four-point triangle inequality and $1$-Lipschitzness of $\boxplus$
  in its first slot transfer a box comparison $b$ between $y(\bar{E}+B)$ and $y(\bar{E})$ to
  $d((g \cdot (\rho \cdot a)) \boxplus \rho \cdot q(B), (\rho \cdot a) \boxplus \rho \cdot q(B)) \le \rho(b + 2e)$.

## 2. Entropy Continuity and Congruence Transfer

To bound $d(r(E + (X \bmod p^j)) \boxplus \rho \cdot a, r(E) \boxplus \rho \cdot a)$ for a uniform
$E \in \mathbb{Z}/p^j\mathbb{Z}$ independent of $X$, one replaces the slightly non-uniform residue $X \bmod p^j$
by a uniform surrogate $D$ without losing independence from $E$. Applying independent extension to a coupled
$p^n$-residue $E_1$ produces $E_0 = h^* E_1$ such that $E$ is independent of $(E_0, X)$ while
$\mathbb{P}(E_0 \neq X \bmod p^n) \le J^{-5}$ (`P.M43721`, lines 127–137). With $D = E_0 \bmod p^j$, both
$E + (X \bmod p^j)$ and $E + D$ are uniform, $(E, D)$ is jointly uniform, and any disagreement between
$E + (X \bmod p^j)$ and $E + D$ implies $E_0 \neq X \bmod p^n$ (`P.M43721`, lines 142–172).

For $J \ge 16$, the mismatch probability obeys $J^{-5} \le \tau := 2 J^{-3} \le 1/2$ (`P.M43721`, lines 151–154,
173–177), while the alphabet satisfies $\log |\mathbb{Z}/p^j\mathbb{Z}| = j \log p \le n \log p \le J$
(`P.M43721`, lines 155–160). Equivariant entropy continuity for the $l$-dominated functional $r$ therefore
converts this rare mismatch into the metric bound $d(r(E + (X \bmod p^j)), r(E + D)) \le 4l\sqrt{H_2(\tau) + \tau J} \le 1$
(`P.M43721`, lines 161–182). Combining this unit cost with the two endpoint errors $d(\rho \cdot a, \rho \cdot y(D)) \le \rho e$
and the independent comparison $c$ for $(E, D)$ via a five-point triangle inequality yields the final
congruence estimate $c + 2\rho e + 1$ (`P.M43721`, lines 183–203), completing the triple transfer (lines 205–212).
