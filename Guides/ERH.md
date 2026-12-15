# How the extended Riemann hypothesis reaches the critical line

The decisive question in this argument is **why a weighted upper bound for primes should give a function with no zeros**.
The proof continues a derivative, takes a primitive and exponentiates. A separate functional equation then reflects any offending zero across the critical line.

This guide follows the Alpöge–Anonymous–Claude `project-zeros` source.
The [reading edition](../EntryPoints/project-zeros/ExtendedRiemannHypothesisB.lean#L12-L21) renames two imports.
The mathematics below is in the original archive. This is a source walkthrough, without a fresh Lean build or independent verification of the estimates.

## Start with the quantifiers

`Statements.ExtendedRiemannHypothesis 8–12` asks whether every number field $K$ in `Type` admits an entire function $Z$ satisfying

$$
Z(s)=(s-1)\zeta_K(s)\quad(\Re s>1),\qquad
\Re s>0\ \text{and}\ Z(s)=0\ \Longrightarrow\ \Re s=\tfrac12.
$$

The equality with `NumberField.dedekindZeta` is required only on the right of $1$.
The zero condition applies to $Z$ at $1$ as well. It says nothing about zeros with $\Re s\le 0$, or whether any zeros exist.

| Source in `project-zeros` | Role |
| --- | --- |
| `Statements.ExtendedRiemannHypothesisProvedB 8–10` | `w118672` identifies the statement with `w920300.w740790` by `rfl`. The body of `w765667` uses `w920300.w591126.w012975` directly. |
| `P.M62342 13–16` | Definition of that internal statement. |
| `P.M80051 11–12` | Applies `w551064` to two theorems, `v648205.v879065.w797686` and `w883580.w578280`. The later Artin results in the file are separate. |
| `P.M05175 72–73` | Forwards both arguments to `w920300.w930170.w012975` in `P.M33739 66–69`. This second `w012975` is conditional on both inputs. |

To inspect the numbered originals, get `Arithmetic_part12of14.tar.gz` from [MIT’s source page](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
With that archive at the repository root, substitute any module and line range below in this [inventory command](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-zeros P.M33739 | cat -n | sed -n '66,128p'
```

## The two inputs have different jobs

1. **Completion** (`w230043`, `P.M79029 55–59`). There is an entire $\xi$ with $\xi(1-s)=\xi(s)$ everywhere. For $\Re s>1$ it equals
   $s(s-1)D^{s/2}\Gamma_{\mathbb R}(s)^{r_1}\Gamma_{\mathbb C}(s)^{r_2}\zeta_K(s)$,
   where $D$ is the absolute discriminant and $r_1,r_2$ count real and complex places.
2. **Nonvanishing** (`w697485`, `P.M87040 11–17`). On $U=\{\Re s>1/2\}$ there is a holomorphic, nowhere zero $W$ agreeing with $(s-1)\zeta_K(s)$ for $\Re s>1$.
   No extension of $W$ outside $U$ is required.

Here is how `P.M33739` uses them.

* **Remove the archimedean factors.** `P.M33739 19–60` · Define $A(s)=D^{-s/2}\Gamma_{\mathbb R}(s)^{-r_1}\Gamma_{\mathbb C}(s)^{-r_2}$ using powers of reciprocal gamma functions.
  `w989352` proves it entire. At least one place exists since $r_1+2r_2=[K:\mathbb Q]>0$, so `w180505` gives $A(0)=0$. By `w271190`, $A(s)\ne0$ throughout $\Re s>0$.
* **Remove a zero at the origin.** `P.M33739 70–92` · Set $H=\xi A$ and let $Z$ be `dslope H 0`.
  Since $H(0)=0$, this equals $H(s)/s$ for $s\ne0$ and uses the derivative at $0$. The removable singularity lemma gives an entire function.
  Cancelling factors on $\Re s>1$ recovers the prescribed values.
* **Identify the two continuations.** `P.M33739 93–106` · $Z$ and $W$ agree near $2$. The identity theorem on the convex half-plane $U$ gives $Z=W$ there, hence no zeros there.
* **Reflect a putative zero.** `P.M33739 107–128` · If $0<\Re s<1/2$ and $Z(s)=0$, nonvanishing of $A(s)$ forces $\xi(s)=0$.
  Then $\xi(1-s)=0$ and $1-s\ne0$, so $Z(1-s)=0$, contradicting $1-s\in U$.
  The symmetry belongs to $\xi$. Only the implication about zeros transfers to $Z$.

## Where the functional equation enters

Follow `P.M73338 36` and `P.M14008 9` to `w961512` in `P.M44861 54–63`.
The proof chooses fractional ideals $J_i$ representing the ideal classes, a permutation $\pi$ and pairs of entire functions $E_i,\widehat E_i$.

* `P.M45357 27–46` (`w270045`) supplies a finite decomposition of $\zeta_K$ and the reindexing rule for the dual sums.
* `P.M56506 55–76` (`w250920`) supplies the analytic transformation formula. In this application both lattices are $J_i$, the weight is $1$ and the set of sign places is empty. This forces the fourth root of unity in that formula to equal $1$.

Writing $a_i=N(J_i)$, `P.M44861 78–121` obtains

$$
E_i(s)=\frac{\widehat E_i(1-s)}{a_i\sqrt D},\qquad
\widehat E_i(s)=(a_i D a_{\pi(i)})^s E_{\pi(i)}(s).
$$

Thus under $s\mapsto1-s$ the term $D^{s/2}a_i^s E_i(s)$ becomes the corresponding term indexed by $\pi(i)$.
The algebra of positive real bases raised to complex powers is `w009331` in `P.M44861 16–33`.
`P.M44861 122–153` sum these terms, divide by the order of the torsion subgroup of units and verify the formula on $\Re s>1$.

## The input about primes

The second argument of `P.M80051` leads to `P.M26845 13–18`.
There `w257672` assembles five fields of `w568843`, and `w578280` applies `w442776` to that record.
To see what the record buys, read `P.M13249 24–37` from the inside out.

Fix a Galois number field $L/\mathbb Q$ and let $\Gamma=\operatorname{Gal}(L/\mathbb Q)$ have order $n$.
For a rational prime $p$ away from the discriminant, let $a_c(p)$ be the fraction of primes over $p$ at which $c\in\Gamma$ is arithmetic Frobenius.
Else put $a_c(p)=0$. Let $\mathcal Q$ consist of primes with $a_1(p)=1$.
These are `w761053` and `w844987` in `P.M29208 50–58`.
`P.M48539 20–34` proves nonnegativity, total weight at most one, and equality for all but finitely many primes.

Define $F(y)=\int_0^y (1-\max(1-u,0)^4)/u\,du$ as in `P.M40988 12–16`.
The estimate `w238839` in `P.M29208 27–32` takes the following form for each $0<\delta<1/2$.

$$
\sum_{p\in S} a_c(p)\log p
\left(\frac{F(x/p)}x-\frac{F(qx/p)}{qx}\right)
\le \frac4n\log q+C x^{-\delta}.
$$

There exists $A\ge1$ such that for every real $B$ there exists $C$ so the inequality holds for all sufficiently large $x$,
all $q\in\mathcal Q$ between $x^A$ and $x^B$, all $c$ and every finite set $S$ of primes.
The order matters. The error constant may depend on $B$ but must work uniformly in $q,c,S$.
A separate input `w924064` in `P.M18924 23–40` supplies `w812585` (`P.M29208 23–25`).
For any positive $A$, some $B$ makes the sum of $1/q$ in that range bounded below by a fixed positive constant for large $x$.

### How the cutoff disappears

`w528948` first gives `w536640` (`P.M29208 34–39`), a bound for all primes through some $Z_0\ge X^2$ with $X=qx$.
The second endpoint may be $x'\in[X(1-\varepsilon),X]$ where $\varepsilon=x^{-\delta}$.
`w979540` in `P.M98999 12–129` splits an arbitrary $S$ at $Z_0$.

* For $p\le Z_0$ insert $x'$ between $x$ and $X$. The terms for the first interval are nonnegative, so one can enlarge the sum to all primes up to the cutoff.
* The second interval costs at most $12\log(4)(X-x')/x'\le24\log(4)\varepsilon$ once $\varepsilon\le1/2$.
* The tail costs at most $12\log(4)X/Z_0\le12\log(4)\varepsilon$. This accounts for the replacement $C\mapsto C+36\log(4)$.

The earlier estimate is visible in `P.M62381 21–47` and `P.M62381 85–127`.
With $m=\lceil\sqrt{x}\rceil$, the proof uses $Z_0=(qm^2)^2$.
`w621260` (`P.M56340 18–26`) bounds the sum at scale $m^2$ with error $C\ell^{2c+8}/m$ for an admissible choice of parameters.
`w564197` (`P.M14558 102–106`) supplies those parameters with $\ell\le D'\log m$ in the relevant range.
Powers of $\log x$ can be absorbed by $x^{1/2-\delta}$, which explains the strict restriction $\delta<1/2$ (`P.M62381 128–178`).

## Why a prime estimate can rule out zeros

**1. Continue each weighted series.** `w510574` in `P.M64602 13–30` obtains a holomorphic continuation to $\Re s>1-\delta$ of

$$
\sum_p a_c(p)(\log p)p^{-s}-\frac{1/n}{s-1}.
$$

One important intermediate theorem is `w409637` in `P.M42408 39–44`.
For a smoothed function $T_c$ it finds $\ell$ with $\int_0^\infty |T_c(t)-\ell|e^{\sigma t}\,dt<\infty$ for every $\sigma<\delta$.
Here `P.M29208 64–71` integrates the centered sum $e^{-t}\sum_{p\le e^t}a_c(p)\log p\log(e^t/p)-1/n$ from $0$ to $t$.
`P.M30865 11–12` smooths the result by integrating its values at $t+u$ against $12e^{-u}-24e^{-2u}+12e^{-3u}$ for $u>0$.

How can a **one-sided** upper bound yield absolute integrability?
`P.M58880 13–18` controls $T_c(t+\log q)-T_c(t)$ from above by $C e^{-\delta t}$ for suitable $q$.
`P.M42408 52–150` also controls the total over $c$, allowing the proof to bound the opposite increment at a weaker rate and obtain limits $\ell_c$.
Now `P.M42408 151–170` returns to the original rate for one side, $\ell_c-T_c(t)\le D_c e^{-\delta t}$ eventually.
Write $e_c=T_c-\ell_c$. The trick in `P.M42408 183–243` is the elementary inequality

$$
e_c=\sum_b e_b+\sum_{b\ne c}(-e_b)
\le \left|\sum_b e_b\right|+\sum_{b\ne c}|D_b|e^{-\delta t}.
$$

The total error has two parts. The finitely many exceptional primes contribute an error bounded by a constant times $te^{-t}$.
The other term uses `w372340` (`P.M63332 64–72`) to pass to an unweighted estimate with some endpoint $x'\ge 2x$ (`P.M40988 18–22`), then `w583970` (`P.M97673 127–134`) to obtain weighted integrability for the corresponding smoothed function.
Multiplying the remaining exponential tail by $e^{\sigma t}$ still leaves exponential decay when $\sigma<\delta$.

`P.M85263 28–58` uses the integrability to continue the Laplace transform of $T_c-\ell$ to $\Re z>-\delta$.
The shift $z=s-1$ and recovery of the original series appear in `P.M85263 133–179`.

**2. Recover an intermediate field.** For $K\subseteq L$ put $H=\operatorname{Gal}(L/K)$, $m=|H|$.
Away from discriminant primes, `w272371` in `P.M48539 37–40` counts prime ideals of $K$ of norm $p$ by
$r_K(p)=(n/m)\sum_{c\in H}a_c(p)$. The finitely many corrections give an entire Dirichlet polynomial (`P.M18855 39–55` and `P.M18855 75–91`).
The pole coefficient becomes $(n/m)m(1/n)=1$.
Thus `P.M18855 92–124` continues $G(s)=\sum_p r_K(p)(\log p)p^{-s}-1/(s-1)$.
`P.M66954 33–68` glues the continuations by uniqueness on overlaps, so the open half-plane $U$ is covered without taking $\delta=1/2$.

**3. Build the nowhere zero function.** Put $P(s)=\sum_p r_K(p)p^{-s}$ on $\Re s>1$.
`P.M48857 15–26` gives $\zeta_K(s)=\exp(P(s)+h(s))$ there with $h$ holomorphic on $U$.
Since $P'=-G-1/(s-1)$, the derivative of $\log(s-1)+P(s)+h(s)$ is $h'-G$.
This derivative extends to $U$. `P.M53963 34–39` supplies a primitive $V$ there.
`P.M15506 14–55` shows that $V$ differs from the displayed logarithm by a constant $b$ on $\Re s>1$.
Consequently $W=\exp(V-b)$ works, even at $s=1$. The logarithm itself was needed only on $\Re s>1$.

**4. Remove the embedding.** `P.M58923 12–20` uses `P.M15433 28–49` to realize an arbitrary number field as an isomorphic intermediate field in a normal closure and transport the zeta function.
This completes the second input to the reflection argument.

## Two passages worth translating next

* **The arithmetic estimate.** Start with `P.M66326 14–30`, which turns the five fields of `w568843` into witnesses with an arbitrarily large real parameter. Trace exactly how `P.M14558 123–127` uses the threshold, then unpack the hypotheses of `P.M56340 18–26`. The estimate above remains a substantial imported result in this account.
* **From one-sided bounds to integrability.** Follow `P.M42408 52–73`. It sums the smoothed functions over all $c$ and isolates the error from primes of deficient total weight. Unpack how `w401512` enters the unweighted argument in `P.M97673 131–134` and why the chosen endpoint suffices.
