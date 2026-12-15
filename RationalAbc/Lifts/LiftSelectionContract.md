# Lift Selection and Compatible Local Lift Towers

This note summarizes the eventual lift-estimate monotonicity, the simultaneous prime-selection contract
(Project 11, P.M40786, lines 23–64), and the assembly of tower-compatible local lift families with comparison
certificates (Project 11, P.M62188, lines 12–121) in Alpöge–Anonymous–Claude, Project 11.

## 1. Monotonicity of Eventual Lift Estimates

Along a directed family of scales $s$ with eventually antitone radii $a \mapsto r_s(a)$ and scale parameter
$\lambda_s \ge 1$, relaxing the indices to $a' \le a$ and $c \le c'$ yields $r_s(a) \le r_s(a')$ and
$\lambda_s^c \le \lambda_s^{c'}$ on a common eventual set (Project 11, P.M40786, lines 23–26).
- For the unrestricted lift estimate (Project 11, P.M40786, lines 28–32), reusing the same response of size
  at most $\lambda_s^c$ and approximation radii $r_s(a)$ preserves the estimate whenever $a' \le a$ and $c \le c'$.
- For the prescribed lift estimate (Project 11, P.M40786, lines 34–38), keeping the radius index $a$ and
  approximation condition fixed while increasing $c \le c'$ likewise preserves the estimate with the same response.

## 2. The Simultaneous Prime-Selection Contract

Fix $n, C_0, b, C \in \mathbb{N}$, $C_1, J, t \in \mathbb{R}$, and a property $Q$ of local lift families
(Project 11, P.M40786, lines 44–64). For every finite set $\Lambda \subset [t^b/2, t^b]$ whose open scale bands
$(\operatorname{lo}(t^{-2}, \ell), \operatorname{hi}(t^{-2}, \ell))$ are separated ($\operatorname{hi}(t^{-2}, \ell) \le \operatorname{lo}(t^{-2}, \ell')$ for $\ell < \ell'$),
one must select a regular local family $\mathcal{J}_p$ satisfying $Q$ at every prime $p \in [J^{C_0}, 2J^{C_0}]$
with modulus $p^n$ and width $\eta = t^{-2}$. For every $\ell \in \Lambda$, $j \in \{0, \dots, n-1\}$, $z \in [Ct, C_1 J]$,
and integer-admissible map $L$, there must exist a global object $y$ and an exceptional prime set $X$ such that:
1. $y$ is integral of degree $0$, with filtration step trivial above $t+2$ and full below $-(t+2)$;
2. its global cost obeys $D(y) \le (1 + 3/\sqrt{t})(j+1)\,\operatorname{lo}(t^{-2}, \ell)\,\mathrm{inf}(t^{-2})\,z + t^C$;
3. $|X| \le t^{-5} \cdot \lvert\{p \text{ prime} : \lceil J^{C_0}\rceil \le p \le \lfloor 2J^{C_0}\rfloor\}\rvert$;
4. for every prime $p \in [J^{C_0}, 2J^{C_0}] \setminus X$, admissible map $E \bmod p^n$, and test set $I$
   respected by the kernels of $E$ and $L$ with discrepancy at most $J^{-4}$ between $E$ and $L \bmod p^n$,
   the realization of $y$ at $p$ lies within distance $2t^{-5}$ of the $(\ell, j)$-coordinate of $\mathcal{J}_p$ at $E$.

## 3. Local Lift Towers and Comparison Certificates

Fix a prime $p \ge 7$, width $0 < \eta < 1/4$, and a separated finite set $\Lambda$ with $2 \le \ell \le p/2$ for all $\ell \in \Lambda$.
Under these bounds, a strongly constructed finite lift restricts to a finite lift without changing its coordinate maps
(Project 11, P.M62188, lines 12–43). An isometrically realized finite lift is tower-compatible when all of its
coordinate maps at modulus $p^n$ arise by projecting one infinite lift tower over common data (Project 11, P.M62188, lines 46–48).

The band union $U = \bigcup_{\ell \in \Lambda} (\operatorname{lo}(\eta, \ell), \operatorname{hi}(\eta, \ell))$ is open and supported in any region
containing each band (Project 11, P.M62188, lines 50–55). For nonempty $\Lambda$, each band satisfies $0 < \operatorname{lo}(\eta, \ell) < \operatorname{hi}(\eta, \ell)$
and has positive mass, so the total mass is positive (Project 11, P.M62188, lines 57–63); if $\operatorname{hi}(\eta, \ell) \le \lambda$ for all $\ell \in \Lambda$,
the nonnegative identity profile on $U$ is bounded by $\lambda$ and is admissible (Project 11, P.M62188, lines 65–73).
When the $(\ell, j)$-coordinates of a local family match level $j+1$ of the towers, linking to a reference construction
yields a calibrated, exact comparison center $\zeta$ satisfying the squared-distance bound (Project 11, P.M62188, lines 75–94).

## 4. Isometric Transport and Compatible Family Assembly

Transporting a local family along an isometry preserving regularity, calibration, and exactness maps each center $\zeta$
to its image and preserves the squared-distance comparison bound identically (Project 11, P.M62188, lines 96–104).
Selecting a shared auxiliary isometric core, common arithmetic data, a reference comparison structure, and an infinite
tower $L_\ell$ for each $\ell \in \Lambda$, one truncates each $L_\ell$ to modulus $p^n$, assembles a regular auxiliary family,
certifies its local comparison, and transports it to $W$, producing a regular local lift family $\mathcal{J}$ on $W$ with
a comparison certificate and tower-compatible realized lifts matching every $(\ell, j)$-coordinate (Project 11, P.M62188, lines 106–121).
