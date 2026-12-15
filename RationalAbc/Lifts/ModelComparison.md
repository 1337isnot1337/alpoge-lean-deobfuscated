# Independent Evaluation and Comparison of Lift Models

The three comparison theorems establish additive distance bounds of the form $d + 1$ between conditioned lift models, scaled reference maps, and simple equivariant approximations in a metric cone. Each argument decouples a *geometric* cost $d$ (from a base-point perturbation or an independent translation bound) from a universal *entropic* cost $1$ caused by rare modular discrepancies.

## The Shared Engine: Symmetry, Entropy Control, and Contraction

Three structural principles recur across all three proofs:

1. **Coordinate transport.** Equivariance under measure-preserving reindexings reduces any uniform input pair $(A, E)$ to a fresh pair independent of the base observation $Z$ without changing cone distances.
2. **Entropy–distance control.** If two uniform draws $U, V$ on a finite alphabet $\mathcal{A}$ with $\log|\mathcal{A}| \le J$ disagree with probability at most $\varepsilon \le 2J^{-3}$, then an equivariant $\ell$-controlled map $f$ satisfies
   $$
   d(f(U), f(V)) \le 4\ell \sqrt{H_2(\varepsilon) + \varepsilon \log|\mathcal{A}|} \le 1
   $$
   whenever $J \ge 16$ (`P.M70643`, lines 12–27; `P.M12213`, lines 35–61).
3. **Contractivity of conditioning.** Conditioning on an observation is $1$-Lipschitz and absorbs any symmetry fixing that observation, allowing pre-conditioned estimates to pass directly to conditioned models.

## 1. Independent Evaluation (`P.M70643`, lines 31–98)

Given $V \in \mathbb{Z}$ independent of $Z$ with $|V| \le m/2$ and a uniform draw $E \in \mathbb{Z}/p^j\mathbb{Z}$ satisfying $\mathbb{P}(E \neq V \bmod p^j) \le J^{-4}$, the goal is $d(\mathrm{eval}(V), Y(E)) \le d + 1$.

- **Decoupling (`P.M70643`, lines 33–45).** Choose a reindexing $g$ fixing $V$ so that $(B, V) := (g^*E, V)$ is independent of $Z$. Since $\mathrm{eval}(V)$ is $g$-invariant and $Y$ is equivariant, $d(\mathrm{eval}(V), Y(E)) = d(\mathrm{eval}(V), Y(B))$, and independence identifies $Y(B)$ with the conditioned reference at $\operatorname{val}(B)$.
- **Integer correction (`P.M70643`, lines 46–64).** Define $S(B, V) = V - \operatorname{val}(B)$ when $B \equiv V \pmod{p^j}$ and $0$ otherwise. Always $p^j \mid S(B, V)$, and $2p^j \le m$ implies $|S(B, V)| \le m/2 + p^j \le m$. The correction property supplies a symmetry $h$ fixing $(B, V)$ that moves the base point $a$ by at most $d$ and shifts $x(Z)$ by $S(B, V)$ in $\mathbb{Z}/Q\mathbb{Z}$ outside probability $J^{-3}$.
- **Union bound and contraction (`P.M70643`, lines 65–98).** When both $B \equiv V \pmod{p^j}$ and the correction hold, $h^*(x(Z)) + \operatorname{val}(B) = x(Z) + V$ in $\mathbb{Z}/Q\mathbb{Z}$. A union bound caps the failure probability by $J^{-3} + J^{-4} \le 2J^{-3}$, so entropy control on $\mathbb{Z}/Q\mathbb{Z}$ ($\log Q \le J$) gives reference error at most $1$ and unconditioned error at most $d + 1$. Upgrading both conditionings from $B$ and $V$ to $(B, V)$ and absorbing $h$ yields $d(\mathrm{eval}(V), Y(E)) \le d + 1$.

## 2. Comparing the Model to the Reference (`P.M12213`, lines 13–139)

To bound $d(Y(A+E) \boxplus_2 \ell R(E), Y(A) \boxplus_2 \ell R(E)) \le d + 1$ for every uniform pair $(A, E)$, transport reduces the claim to fresh independent uniform draws $D, E \in \mathbb{Z}/p^j\mathbb{Z}$ independent of $Z$, with $B := E + D$ (`P.M12213`, lines 68–81).

- **Fusing the companion reference (`P.M12213`, lines 13–33).** Because $D \perp (Z, E)$ and $\ell R(D)$ is simple, $\ell R(D)$ pulls inside the conditioning of $Y(E)$ and merges with $\ell R(x(Z) + \operatorname{val}(E))$ into the joint reference $\ell R(D, x(Z) + \operatorname{val}(E))$. The same holds for $B$, and conditioning on $(D, B)$ agrees with conditioning on $(D, E)$ because $(D, E+D)$ determines $(D, E)$.
- **Eliminating the modular carry (`P.M12213`, lines 82–135).** The difference between $\operatorname{val}(E+D)$ and $\operatorname{val}(E) + \operatorname{val}(D)$ is the integer carry
  $$
  S(D, E) = \operatorname{val}(D) + \operatorname{val}(E) - \operatorname{val}(E + D),
  $$
  which satisfies $p^j \mid S(D, E)$ and $|S(D, E)| \le 2p^j \le m$. A correction symmetry $g$ fixing $(D, E)$ adds $S(D, E)$ to $x(Z)$ outside probability $J^{-3}$ at base cost $d$, matching $g^*(D, x(Z) + \operatorname{val}(B))$ with $(D, x(Z) + \operatorname{val}(E) + \operatorname{val}(D))$. Because $D$ determines $\operatorname{val}(D)$, translating the second coordinate by $\operatorname{val}(D)$ is bijective and leaves the joint reference unchanged.
- **Product entropy bound (`P.M12213`, lines 35–61, 136–139).** On $\mathbb{Z}/p^j\mathbb{Z} \times \mathbb{Z}/Q\mathbb{Z}$, $\log(p^j Q) \le n\log p + \log Q \le 2J$. Monotonicity of $H_2$ on $[0, 1/2]$ bounds the entropy error at $J^{-3}$ by the same parameter bound at $2J^{-3}$, giving reference cost $1$ and conditioned distance $d + 1$.

## 3. Comparing an Approximation to the Model (`P.M94300`, lines 8–106)

Let $r$ be a simple, $\ell$-controlled equivariant approximation obeying $d(r(D + \kappa(x(Z))) \boxplus_2 a, r(D) \boxplus_2 a) \le d$ for uniform $D \perp Z$, where $\kappa : \mathbb{Z}/Q\mathbb{Z} \to \mathbb{Z}/p^j\mathbb{Z}$ reduces canonical representatives modulo $p^j$.

- **Conditioned decomposition (`P.M94300`, lines 10–37).** For a fresh uniform pair $(A, E) \perp Z$, set $B = x(Z) + \operatorname{val}(E) \in \mathbb{Z}/Q\mathbb{Z}$ and $F = \ell R(B)$. Independence pulls $r(A+E)$ and $r(A)$ inside the $(A, E)$-conditioning defining $Y(E)$, leaving the conditioned distance between $r(A+E) \boxplus_2 (a \boxplus_2 F)$ and $r(A) \boxplus_2 (a \boxplus_2 F)$.
- **Wraparound control (`P.M94300`, lines 38–83).** Put $D = A - \kappa(x(Z))$ and compare $A + E$ with $D + \kappa(B)$. Whenever $\operatorname{val}(x(Z)) + \operatorname{val}(E) < Q$ does not wrap modulo $Q$, reducing modulo $p^j$ gives $\kappa(B) = \kappa(x(Z)) + E$ and thus $D + \kappa(B) = A + E$. Since $\operatorname{val}(E) \le m$ and $m J^5 \le Q$ with $J \ge 16$, wraparound occurs with probability at most $2m/Q \le 2J^{-5} \le 2J^{-3}$; since $\log(p^j) \le J$, entropy control yields $d(r(A+E), r(D+\kappa(B))) \le 1$.
- **Shift absorption and transfer (`P.M94300`, lines 84–106).** Because $D \perp (E, Z)$, independent associativity pairs $r(D + \kappa(B))$ with $F = \ell R(B)$, where shift absorption cancels $+\kappa(B)$:
  $$
  r(D + \kappa(B)) \boxplus_2 (a \boxplus_2 F) = (r(D) \boxplus_2 a) \boxplus_2 F.
  $$
  Dropping the common summand $F$ reduces the remaining distance against $(r(A) \boxplus_2 a) \boxplus_2 F$ to the translation bound $d$ (using $A = D + \kappa(x(Z))$), and $1$-Lipschitz conditioning combines both estimates into $d(r(A+E) \boxplus_2 Y(E), r(A) \boxplus_2 Y(E)) \le d + 1$.
