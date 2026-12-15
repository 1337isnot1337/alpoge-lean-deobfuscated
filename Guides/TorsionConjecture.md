# Uniform torsion and the role of complex conjugation

The proof bounds more than the $K$-rational torsion. It first bounds a set of geometric torsion points fixed by a specified subgroup of the Galois group, then injects the rational torsion into that set. The key counting trick is to use a factorial to put all the points at one level **without** paying for all the torsion at that level.

The [entry point](../EntryPoints/project-01/TorsionConjecture.lean#L70-L88) is in project 01. This guide follows the Alpöge–Anonymous–Claude source and records a reading of the proof without a fresh Lean build or independent verification.

## Which points are counted?

Let $\Omega=\overline{\mathbb Q}$. The source takes $K$ to be a number field inside $\Omega$, and $A/K$ a group object over $\operatorname{Spec}K$ whose structure map is proper and geometrically integral. Its dimension $a$ is read from the topological Krull dimension (`Statements.TorsionConjecture 13–19` and `Statements.TorsionConjecture 27–31`).

Choose **upper bounds** $a\le g$ and $[K:\mathbb Q]\le d$. Set

$$
C_g=\operatorname{ack}(6,g+9),\qquad B(g,d)=(C_g d)^{C_g}.
$$

For fixed $g$ this is polynomial in $d$. The exponent and the factor in the base are the same integer (`Statements.TorsionConjecture 43`). For $d=0$ the field-degree hypothesis is impossible. The public statement imposes no positivity hypothesis on $a$.

Define a set of algebraic numbers
$$
U=\{x\in\Omega:\ \exists y\in\Omega,\ \forall e:\Omega\hookrightarrow\mathbb C,\ e(y)=\overline{e(x)}\}.
$$

The **same** $y$ must work for every embedding. Write $H_K$ for the automorphisms of $\Omega$ over $K$ fixing every element of $U$. The two inequalities in `TorsionCM` are

$$
\#\{P\in A(\Omega)_{\rm tors}:\ \forall s\in H_K,\ sP=P\}\le B(g,d),
\qquad
\# A(K)_{\rm tors}\le B(g,d).
$$

The source uses `Set.encard`, so a finite upper bound includes finiteness. These are cardinality bounds on the whole sets, uniform in the variety. The predicate `IsCM` in this statement applies to an algebraic **number**. There is no complex multiplication hypothesis on $A$ (`Statements.TorsionConjecture 59–72` and `Statements.TorsionConjecture 81–86`).

The separate `CMFieldProperties` conjunct supplies three kinds of witnesses (`Statements.TorsionConjecture 74–75` and `P.M49195 7–26`).

* A root of unity $\zeta$ has $y=\zeta^{-1}$ because every complex image has norm one.
* An element of a totally real number field has $y=x$.
* For a CM field one takes the field's complex conjugation applied to $x$ and uses its compatibility with each embedding.

These are inclusions in $U$. No converse characterization of $U$ is needed.

## Turning fixed points into matrix equations

Write $I=\operatorname{Fin}(a)\sqcup\operatorname{Fin}(a)$, with $2a$ indices (`P.M64548 8`). For each positive $n$ the source uses an injective homomorphism
$$
t_n:(\mathbb Z/n)^I\longrightarrow A(\Omega)
$$
whose image is exactly the points killed by $n$. The Galois action is represented by matrices $\rho_n$ in these coordinates (`P.M97374 14–17` and `P.M97374 32–36`). Lean writes the group law on points multiplicatively, so `P ^ n = 1` is $nP=0$ here.

Fix an embedding $e:\Omega\hookrightarrow\mathbb C$. The proof works with a group of automorphisms $s$ of $\mathbb C$ fixing an auxiliary field, a restriction $r$ satisfying $e(r(s)x)=s(e(x))$, and the operation $c(s)=\mathrm{conj}\circ s\circ\mathrm{conj}$ (`P.M74371 88`, `P.M74371 100` and `P.M97374 41`). If $x\in U$ has witness $y$, then
$$
e(r(c(s))x)=\overline{s(e(y))}
=\overline{e(r(s)y)}=e(r(s)x).
$$

The last equality uses the same witness at $e\circ r(s)$. Thus $r(s)^{-1}r(c(s))\in H_K$. If $P=t_n(p)$ is fixed by $H_K$, the two matrices have the same effect on $p$,
$$
\rho_n(r(c(s)))p=\rho_n(r(s))p\qquad\text{for every }s.
$$
See `P.M76827 16–38`. This implication is enough for the upper bound.

## How a trace kills the vectors

The matrix assertion `P.M74371 85–86` says that for **each** $n>0$ there is **one** $N_n$ with $0<N_n\le X$ killing **every** vector satisfying that equality. Here $X$ is independent of $n$. The proof of this implication in `P.M58824` is worth reading separately.

Suppress $r$ in the notation. Double the representation, using $\rho$ on the first copy and $\rho\circ c$ on the second. Their real complex structures are $J$ and $-J$ with $J^2=-1$ (`P.M74371 38–48` and `P.M74371 57–59`). Let $H$ be the subgroup of pairs $(p,p)$ satisfying the equality. It is stable under the doubled action. For stability of the equality after applying $s$, apply the original equality at both $s$ and $ts$ (`P.M58824 13–15` and `P.M58824 35–51`).

Let $\Lambda$ be the inverse image of $H$ in the doubled integer lattice. The substantial input is a bounded projection for the trace pairing (`P.M74371 66–70` and `P.M90018 27–32`). It gives $0<N_n\le X$ such that whenever $x\Lambda\subseteq n\Lambda$ there is an integral matrix $y$ commuting with $\operatorname{diag}(J,-J)$, with $y\Lambda\subseteq n\Lambda$, and
$$
\operatorname{tr}((N_nx-y)z)=0
$$
for every integral $z$ commuting with that complex structure. Here the subgroup parameter in `Hom` is trivial. In `P.M98369 31–65` the lattice is presented by a matrix $T$ with a companion $T'$ satisfying $TT'=T'T=nI$. The proof writes $x=Tx_1T'$, projects $x_1$ and transports the output back as $Ty_1T'$. The bound for this projection on the doubled representation enters at `P.M35410 118–123`.

Now lift $p$ to an integral vector $q$ and fix an index $k$. Define
$$
x(u,v)=(u_k-v_k)(q,q).
$$

For $(u,v)\in\Lambda$, the difference $u_k-v_k$ is divisible by $n$ and $(q,q)\in\Lambda$. Thus $x$ qualifies for the projection (`P.M58824 53–59` and `P.M58824 96–120`). Write $y$ in blocks with upper left $A_0$ and lower left $C$.

1. Taking $z$ to be projection onto the first copy yields $\operatorname{tr} A_0=N_nq_k$ (`P.M58824 61–73` and `P.M58824 121–130`).
2. Applying $y$ to $n$ times each first-copy basis vector and dividing by $n$ gives a vector of $\Lambda$. Thus the corresponding entries in the two halves agree modulo $n$, so $\operatorname{tr}A_0\equiv\operatorname{tr}C\pmod n$ (`P.M58824 131–145`).
3. Commutation with the complex structure gives $CJ=-JC$. Therefore $JCJ=C$, whereas cyclicity gives $\operatorname{tr}(JCJ)=\operatorname{tr}(CJ^2)=-\operatorname{tr}C$. Hence $\operatorname{tr}C=0$ (`P.M58824 75–91`).

This proves $N_np_k=0$ for every $k$ (`P.M58824 146–150`).

## Why the factorial disappears

At first the multiplier can depend on the order of the point. Apply the matrix assertion at $n=\operatorname{ord}(P)$. Then $N_nP=0$, so $P$ is killed by $m=X!$. Apply the assertion **again**, now at the single level $m$. The multiplier $N_m\le X$ is common to the whole set (`P.M76827 66–90`).

In $\mathbb Z/m$ there are at most $N_m$ elements killed by $N_m$. Coordinatewise counting gives at most $N_m^{2a}\le X^{2a}$ possibilities, even though the ambient group has $m^{2a}$ elements (`P.M76827 91–100`). The map on $K$-points given by base extension is injective, preserves finite order and lands in the points fixed by all of $\operatorname{Gal}(\Omega/K)$. This proves the second bound from the first (`P.M76827 40–61` and `P.M76827 101–107`).

## Where the explicit exponent enters

The matrix machinery uses $W_j(R,t)=(t+2)^{E(j,R)}$, with the recursive exponent in `P.M64480 16–19` and `P.M74371 18`. The auxiliary field and restriction constructed in `P.M84879 47–61` give $X=W_{61}(R,d)$. The estimates in `P.M90018 60–63` and `P.M84879 63–65` allow
$$
X^{2a}\le W_1(R,X)\le W_{99}(R,d)\le B(g,d).
$$

For the final inequality take $h=32(g+1)^2$ and $R=\operatorname{ack}(5,(\operatorname{ack}(5,h+99))!+999)$. The source bounds $E(99,R)$ by $C_g$ and $d+2$ by $C_gd$ for $d>0$ (`P.M63965 87–102` and `P.M63965 109–125`).

Finally `P.M84879 111–130` applies the matrix argument inside a stronger two-variety theorem. The public proof takes the second variety equal to the first and projects the fifth of six conjuncts (`P.M21270 73–78`, `P.M29306 99–116` and `Statements.TorsionConjectureProved 32–45`). The separate assertion about CM numbers is paired with that projection.

For the common-level argument, use [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 2 and the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-01 P.M76827
python3 scripts/inventory.py --read . project-01 P.M76827 | cat -n | sed -n '66,107p'
```
