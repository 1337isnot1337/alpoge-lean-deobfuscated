# Lift Selection and Compatible Local Lift Towers

Choosing all the local families before choosing a global representative
is the key point of the contract in `P.M40786`. The
[Lean file](LiftSelectionContract.lean) defines that contract and proves
a local assembly theorem under the construction hypotheses in
`LiftConstruction`. The simultaneous arithmetic selection remains an input.

## 1. Monotonicity of Eventual Lift Estimates

The data include monotonicity of the size and approximation predicates.
Along a filter of scales $s$ with eventually antitone radii $a \mapsto r_s(a)$ and scale parameter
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
and integer-admissible map $L$, there must exist a global object $y$ and a finite set
$X\subseteq\mathbb N$. Both may depend on $\Lambda,\ell,j,z,L$. The local families
were chosen earlier, so they have to work for every such choice. Only primes
are tested against $X$, although its size counts every element.

1. $y$ is integral of degree $0$. Its filtration has value $\bot$ **at**
   $t+2$ and $\top$ **at** $-(t+2)$. Extending these identities to rays
   would require a monotonicity law.
2. its global cost obeys $D(y) \le (1 + 3/\sqrt{t})(j+1)\,\operatorname{lo}(t^{-2}, \ell)\,\operatorname{inflation}(t^{-2})\,z + t^C$;
3. $|X| \le t^{-5} \cdot \lvert\{p \text{ prime} : \lceil J^{C_0}\rceil \le p \le \lfloor 2J^{C_0}\rfloor\}\rvert$;
4. for every prime $p \in [J^{C_0}, 2J^{C_0}] \setminus X$, admissible map $E \bmod p^n$, and test set $I$
   respected by the kernels of $E$ and $L$ with discrepancy at most $J^{-4}$ between $E$ and $L \bmod p^n$,
   the realization of $y$ at $p$ lies within distance $2t^{-5}$ of the $(\ell, j)$-coordinate of $\mathcal{J}_p$ at $E$.

## 3. Local Lift Towers and Comparison Certificates

For the application, take a prime $p\ge7$. The abstract assembly argument
uses a nonzero modulus parameter and $7\le p$. Take $0<\eta<1/4$ and a
separated finite set $\Lambda$ with $2\le\ell\le p/2$ for every $\ell\in\Lambda$.
The restriction rule in `LiftTowerTheory` lets a strongly constructed lift
restrict to a finite lift with unchanged coordinate maps
(Project 11, P.M62188, lines 12–43). An isometrically realized finite lift is tower-compatible when all of its
coordinate maps at modulus $p^n$ arise by projecting one infinite lift tower over common data (Project 11, P.M62188, lines 46–48).

The band union $U = \bigcup_{\ell \in \Lambda} (\operatorname{lo}(\eta, \ell), \operatorname{hi}(\eta, \ell))$ is open and supported in any region
containing each band (Project 11, P.M62188, lines 50–55). The endpoint and mass
assumptions in `LiftBandTheory` give each band positive mass. For
nonempty $\Lambda$ the sum is positive (lines 57–63). If each band
lies in the specified region and every upper endpoint is at most
$\lambda$, the nonnegative identity profile on $U$ is admissible
and bounded by $\lambda$ (lines 65–73).

The comparison lemma takes one tower $L_\ell$ per scale, over common
data. For each admissible map $E$, coordinate $(\ell,j)$ must agree
with the projection of level $j+1$ of $L_\ell$. The assumed reference
comparison then yields a calibrated, exact center $\zeta$ satisfying
the squared-distance bound (lines 75–94).

## 4. Isometric Transport and Compatible Family Assembly

Transporting a local family along an isometry preserving regularity, calibration, and exactness maps each center $\zeta$
to its image and preserves the squared-distance comparison bound identically (Project 11, P.M62188, lines 96–104).
The proof of `exists_compatible_lift_family` (lines 106–121) chooses
one auxiliary isometric core and one set of arithmetic data. For each
scale it chooses a tower and truncates it to modulus $p^n$. The
assembly and transport rules then give a regular local family on $W$ with
a comparison certificate.

The conclusion gives a compatible realized lift **for each scale**.
Its level $j+1$ agrees with coordinate $(\ell,j)$ of the family on
every admissible $E$. Although the proof uses the same auxiliary
space in every case, the statement quantifies the lift inside the
choice of $\ell$, so callers cannot infer that shared space from
the conclusion alone.
