# Radial Scaling, Radix Commutation, and Diagonal Iteration

This argument builds an inductive lifting mechanism across the $p$-adic residue tower $\mathbb{Z}/p^j\mathbb{Z}$. Its core engine is a commutation law showing that conditional averaging at scale $l$ passes through the radially scaled extension operator $\operatorname{pre}_R$ whenever $l \le \rho R$, followed by a diagonal induction that locks the lifted witness to the unscaled target tower.

## 1. Radix Decomposition and Carry Cancellation on Fibers

Each residue $x \in \mathbb{Z}/p^{j+1}\mathbb{Z}$ splits bijectively into its least significant digit $N = \operatorname{digit}(x) \in \mathbb{Z}/p\mathbb{Z}$ and its upper tail $L = \operatorname{tail}(x) \in \mathbb{Z}/p^j\mathbb{Z}$ (`P.M40101`, lines 22–27). Applying this bijection to a jointly uniform pair $(E, E')$ yields a jointly uniform quadruple $(N, N', L, L')$. Because bijections preserve uniformity, additive shears such as $(L, L') \mapsto (L', L + L')$ produce jointly uniform tuples mixing digits with the tail sum $S = L + L'$ (`P.M40101`, lines 11–18, 33–38).

A naive attempt to split $E + E'$ into digits and tails fails because addition in $\mathbb{Z}/p^{j+1}\mathbb{Z}$ creates a carry from $\operatorname{digit}(E) + \operatorname{digit}(E')$ into the upper coordinates. The decisive arithmetic observation (`P.M40101`, lines 47–60) is that conditioning on one low digit neutralizes the carry. Embedding the unreduced digits directly into $\mathbb{Z}/p^{j+1}\mathbb{Z}$ gives

$$x + y = \operatorname{digit}(x)^{\mathrm{val}} + \operatorname{digit}(y)^{\mathrm{val}} + p \cdot \bigl(\operatorname{tail}(x) + \operatorname{tail}(y)\bigr).$$

From $(N', E + E')$, the additive homomorphism $\operatorname{digit}$ recovers $N = \operatorname{digit}(E + E') - N'$; knowing both $N$ and $N'$ fixes the unreduced digit sum (and hence the carry), so cancellation and injectivity of multiplication by $p$ recover $S = L + L'$. Conversely, $(N', N, S)$ uniquely determines $(N', E + E')$. Since the reference point depends only on fibers and factorizes over independent coordinates, this equivalence yields the reference-splitting identity (`P.M40101`, lines 88–93):

$$\operatorname{box}\!\bigl(l \cdot r(N'),\, l \cdot r(E + E')\bigr) = \operatorname{box}\!\bigl(l \cdot r(N'),\, \operatorname{box}(l \cdot r(N),\, l \cdot r(S))\bigr).$$

## 2. Commutation of Averaging with Scaling and Pre-Extension

For a family $q$ at level $j$, the pre-operator adjoins a scaled low-digit reference via $\operatorname{pre}_R(q)(E) = \operatorname{box}(R \cdot r(N),\, q(L))$. Equivariance of $q$ transfers directly to $\operatorname{pre}_R(q)$ (`P.M40101`, lines 62–70), which ensures that the conditional average $\operatorname{average}_l(\rho \cdot \operatorname{pre}_R(q))(E)$ is invariant under the choice of independent copy $E'$ (`P.M40101`, lines 111–115).

Inside the projection $\operatorname{project}_E\bigl(\operatorname{box}(\rho \cdot \operatorname{pre}_R(q)(E'),\, l \cdot r(E + E'))\bigr)$, homogeneity of $\operatorname{box}$ scales the digit term to $(\rho R) \cdot r(N')$ alongside $Q = \rho \cdot q(L')$. Here the threshold $l \le \rho R$ is critical: writing $\rho R = s + l$ with $s \ge 0$ decomposes $(\rho R) \cdot r(N')$ into a surplus $s \cdot r(N')$ and an exact matching slice $l \cdot r(N')$ along the normal ray of $r(N')$. The six-step box calculation (`P.M40101`, lines 71–105) then pivots the terms:

1. **Ray additivity** splits $\operatorname{box}((s + l)\cdot r(N'),\, Q)$ into $\operatorname{box}\bigl(\operatorname{box}(Q,\, s\cdot r(N')),\, l\cdot r(N')\bigr)$, exposing $l\cdot r(N')$.
2. **Box rotation and fiber splitting** use the independence of $E + E'$ from $E'$ to pair $l\cdot r(N')$ with $l\cdot r(E + E')$, replacing the latter by $\operatorname{box}(l\cdot r(N),\, l\cdot r(S))$.
3. **Digit extraction** exploits the independence of $N$ from $(N', L', S)$ to rotate the normal factor $l\cdot r(N)$ to the outermost slot.
4. **Ray exchange** merges $l\cdot r(N')$ and $s\cdot r(N')$ back into $(\rho R)\cdot r(N')$, yielding $\operatorname{box}\bigl(l\cdot r(N),\, \operatorname{box}((\rho R)\cdot r(N'),\, \operatorname{box}(Q,\, l\cdot r(S)))\bigr)$.

Because $(N, L)$ has the same fibers as $E$ and $(N, N', L, L')$ is jointly uniform, projecting onto $(N, L)$ factors out the $N$-supported term $l\cdot r(N)$ and eliminates the independent normal middle term $(\rho R)\cdot r(N')$. What remains is $\operatorname{box}\bigl(l\cdot r(N),\, \operatorname{project}_L(\operatorname{box}(Q,\, l\cdot r(S)))\bigr) = \operatorname{pre}_l\bigl(\operatorname{average}_l(\rho\cdot q)\bigr)(E)$ (`P.M40101`, lines 20–115).

## 3. Radial Homogeneity and the Diagonal Iteration

To iterate this commutation law, we first record the congruence and scaling calculus of the cone (`P.M93595`, lines 11–26). Both regularity and the comparison order $\operatorname{Le}$ respect pointwise equality on uniform inputs, and radial scaling preserves regularity. Moreover, the unscaled extension satisfies $\operatorname{pre}_1 = \operatorname{extend}$ and interacts homogeneously with scaling:

$$\operatorname{pre}_c(c \cdot x) = c \cdot \operatorname{extend}(x).$$

Define the diagonal tower by $u_{0,j} = \mathrm{seed}_j$, $u_{i+1,0} = \mathrm{seed}_0$, and $u_{i+1,j+1} = \operatorname{extend}(u_{i,j})$ (`P.M93595`, lines 28–30). Repeatedly applying the one-step propagation hypothesis at unit scale $c = 1$ shows that every iterate $u_{i,j}$ remains regular and bounded above by the reference family (`P.M93595`, lines 32–41).

The main iteration theorem (`P.M93595`, lines 45–60) proceeds by induction on $i \le j$. At $i = 0$, the initial seed supplies a witness whose scaled average is regular and bounded by $l \cdot u_{0,j}$. For the step $(i, j) \to (i+1, j+1)$, the induction hypothesis gives a good family $q$ at level $j$ whose average $\bar{q} = \operatorname{average}_l(\rho \cdot q)$ is regular and obeys $\bar{q} \le l \cdot u_{i,j}$. Lifting to $q' = \operatorname{pre}_R(q)$ closes the step in three moves:

- **Commutation** identifies $\operatorname{average}_l(\rho \cdot q')$ with $\operatorname{pre}_l(\bar{q})$ on the uniform locus via $l \le \rho R$.
- **Propagation** at scale $l$, fed by regularity of $\bar{q}$ and its reference bound $\bar{q} \le l \cdot r$, proves regularity of $\operatorname{pre}_l(\bar{q})$ and lifts $\bar{q} \le l \cdot u_{i,j}$ (using regularity of $l \cdot u_{i,j}$) to $\operatorname{pre}_l(\bar{q}) \le \operatorname{pre}_l(l \cdot u_{i,j})$.
- **Homogeneity** rewrites the right-hand side as $l \cdot \operatorname{extend}(u_{i,j}) = l \cdot u_{i+1,j+1}$.

Transporting regularity and $\operatorname{Le}$ across the uniform-locus identity finishes the induction. In effect, $l \le \rho R$ decouples the witness-lifting scale $R$ from the comparison scale $l$: the surplus $(\rho R - l)\cdot r(N')$ is absorbed into the independent digit $N'$ and discarded by projection, allowing the $R$-lifted witness to track the $l$-scaled unscaled tower across arbitrarily many radix levels.
