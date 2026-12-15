# Ordinary abc in the Zilber–Pink project

The proof compares two ways to measure **how much one subspace sticks out of another**. In one calculation, repeated prime factors of a hypothetical sequence of abc counterexamples force this excess to be small. In the other, multiplication by a polynomial built from $Y(X+Y)$ forces a positive excess. The argument has to compare the measurements on the **same finite list** of pairs of subspaces, to the **same scale**.

## Identify the theorem first

The original `project-zilber-pink` module `Main 1–8` imports only `P.M59412`. Its theorem `w860328` unfolds the [ordinary abc predicate](../P/Auxiliary/A/AbcConjectureStatement.lean#L16-L18) from `P.M07174 11–13`. Given any real $\varepsilon>0$, there exists a real $K$ such that for **all** positive integers $a,b$ with $a+b=c$ and $\gcd(a,b)=1$,

$$
c\le K\,\operatorname{rad}(abc)^{1+\varepsilon}.
$$

The radical here is `UniqueFactorizationMonoid.radical` on naturals. The statement gives no formula for $K$. Its quantifier precedes the triple. Even the triple $(1,1,2)$ forces $K>0$.

Compare [project 11's statement](../Statements/AbcInequalityRationals.lean#L15-L47). It takes every natural $n$, uses $\varepsilon_n=1/(n+1)$ and specifies $K_n=2^{2^{2^{12n+90}}}$. Its radical is a product over `primeFactors`. See project 11 `Statements.AbcInequalityRationals 15–18`, `Statements.AbcInequalityRationals 28–30` and `Statements.AbcInequalityRationals 40–47`. Mathematically, after identifying the radicals, taking $\varepsilon_n\le\varepsilon$ suffices since the radical is at least one. **This proof takes a different route.** The [project 11 wrapper](../Statements/AbcInequalityRationalsProved.lean#L17-L22) uses the first projection of a pair in project 11 `P.M51623 23–35`. Here `P.M59412 15–19` calls a contradiction argument directly.

In the [source inventory](../../data/source-files.tsv.gz), following local imports from this `Main` gives 2,120 modules including the root, 2,057 in `P` and 62 in `Q`. None is a `Statements` module. Neither `Statements.ZilberPinkConjectureProvedC` nor `Statements.ZilberPinkHeightsProvedC` reaches `P.M59412` through its imports. These are import counts, not counts of lemmas used. The walkthrough below cites **original** lines in `project-zilber-pink` from archive parts 12–14 of the Alpöge–Anonymous–Claude release. It is a source reading, without a fresh Lean build.

## What the short proof actually calls

Read `P.M59412 3–19` alongside `P.M96647 44–47`. The latter theorem `w319606` has three inputs. Two of them use the same concrete normalized dimension $D$. The third supplies a lattice in which inequalities involving prime factors hold.

| Input | Where supplied | What it contributes |
| --- | --- | --- |
| `hA` | `P.M45850 152–190` and `P.M45850 208–236` | Parameters for which auxiliary pairs have $D=0$ and one distinguished pair has $D\ge\lambda>0$ at suitable primes. |
| `hD` | `P.M21260 67–86` and `P.M21260 100–126` | Simultaneous comparison with $D$ for a finite list of lattice expressions, with a positive normalization. |
| `hL` | `P.M18995 16–23` | A lattice with the required estimates and reductions to characteristic $p$, for each allowed vector of seven weights. |

The tensor approximation result used in `P.M59412 17–19` enters **through the third input**. It is proved before choosing a would-be counterexample. To see why the three inputs fit together, start with the arithmetic.

## 1. Convert a failed bound into a surplus of repeated factors

Negate ordinary abc and fix the resulting $\varepsilon$. For $K=i+2$ choose a violating triple. The radical is at least one, so $c_i>i+2$. Equality $a_i=b_i$ would force $a_i=b_i=1$ by coprimality. Swap if necessary to get $0<a_i<b_i$. Set

$$
J_i=2\log c_i,\qquad \delta=\frac{\varepsilon}{1+\varepsilon}.
$$

Then $J_i\to\infty$ and $\log\operatorname{rad}(a_i b_i c_i)\le(1-\delta)\log c_i$. See `P.M56310 18–56` and the data in `P.M29132 19–24`. Take depths $d(u)=\lim_{\mathcal U}\log(u_i)/J_i$ along the chosen free ultrafilter. For $1\le u_i\le c_i$ these lie in $[0,1/2]$. Write $\alpha=d(a)$. Since $c_i/2<b_i<c_i$, both $d(b)$ and $d(c)$ equal $1/2$ (`P.M56310 58–65` and `P.M56310 124–143`).

Choose an integer $r\ge20/\delta$. For each of $a_i,b_i,c_i$, group primes by their valuation $v$. For $1\le v\le r^2$ put the prime once in group $v$ with exponent $e=v$. For $v>r^2$ put the prime to power $\lfloor v/r\rfloor$ in group zero with $e=r$. Thus, for example, $r=30$ and $v=901$ put $p^{30}$ in group zero, whose thirtieth power accounts for $p^{900}$. The last factor $p$ can stay in the quotient. See `P.M48689 12–32`.

Keep groups $f$ of positive depth $d_f=d(u_f)$. Each gives an identity $m_i=u_{f,i}^{e_f}u'_{f,i}$ for its own $m\in\{a,b,c\}$. The bases are pairwise coprime, including across different members of the triple. The bounds passed to the next step are

$$
\sum_f d_f e_f\le\tfrac32,\qquad
\sum_f d_f(e_f-1)\ge\alpha+\tfrac12+\tfrac\delta2-\tfrac3r.
$$

For one integer $m$, the recovered repeated part is at least $\log m-\log\operatorname{rad}(m)-(2/r)\log m$. Add the three inequalities, use coprimality to combine the radicals and divide by $J_i$. The three loss terms total at most $3/r$. This gives the second bound after taking limits. See `P.M48689 87–100`, `P.M56310 177–199` and `P.M56310 201–244`.

## 2. Turn the surplus into a strict inequality

Put $\rho=1/r$. Choose rational $A,B$ with $\alpha<A<\alpha+\rho$ and $1/2<B<1/2+\rho$, both below $3/5$. The seven weights are $(A,B,A,B,1,1,3/2)$ (`P.M29132 40–47`). The input `hA` first fixes $C$ and then allows the proof to demand $\Lambda\ge4(1+3|C|)/\delta$. For some $T>0$ it gives

$$
g(e)\ge T((e-1)\Lambda-Ce),\qquad
0\le\gamma_1\le T((A+B)\Lambda+C),\qquad
0\le\gamma_2<g_2.
$$

The coefficient of $\Lambda$ in $\sum d_f g(e_f)/T$ exceeds $A+B$ by at least $\delta/2-5\rho\ge\delta/4$. This absorbs the errors involving $C$ because $\sum d_fe_f\le3/2$. Hence $\gamma_1<\sum_f d_f g(e_f)$. The strict sign makes division in the next step possible. See `P.M57832 72–77`, `P.M96647 19–42`, `P.M96647 48–89` and `P.M96647 92–108`.

## 3. Propagate small errors twice

The lattice measures a directed excess $R(S,K)=\operatorname{val}(S)-\operatorname{val}(S\wedge K)$ (`P.M01175 13–25`). One key estimate has the form

$$
\left(\sum_f d_f g_f-\gamma\right)R(S,K)
\le\sum_f E(u_f,g_f,S,K).
$$

Here $E$ denotes `w899098`. Its triangle, join, meet and shift inequalities let the proof bound each term using a few simpler comparisons. The estimate requires the specified tightness, weights and incidence conditions, as well as pairwise coprimality. See `P.M57832 96–120`. The expressions are evaluated at a common scale, suppressed here.

The first point is $(a,b,0,0,0,0,0)$ and the second is $(a,b,a,b,0,0,0)$. For a positive-gain factor, attach $(u_f,u'_f,u_f)$ in the last three slots of the first point. For the second point insert $b$ or $c$ in the last slot. `P.M29132 42–70` lists three comparison pairs for each positive-gain factor and four each for $b,c$. The distinguished pair $(S_2,K_2)$ is tested separately. The targets $K_1,K_2$ are nested joins and meets built from bounded integer grids in `P.M57832 19–26` and `P.M57832 44–59`.

Suppose every auxiliary pair has excess at most $u\ge0$.

1. Set $H=\sum_f d_f\max(g(e_f),0)$. The three comparisons per active factor yield $R(S_1,K_1)\le C_1u$ with $C_1=3H/(H-\gamma_1)$. Negative gains can be replaced by zero because this only increases $H$. See `P.M54298 304–347`.
2. Reuse that estimate for the $K_1$ term in $K_2$. Now use just the coprime bases $b,c$ with equal gains $g_2$. Their depths add to one, giving $R(S_2,K_2)\le C_2u$ with $C_2=(4+C_1)g_2/(g_2-\gamma_2)$. See `P.M54298 349–388` and `P.M54298 389–407`.

## 4. Why the distinguished pair survives in characteristic $p$

Modulo $p^n$ the seven coordinates are encoded in Witt vectors over $\overline{\mathbb F}_p$. There are $n$ polynomial variables for each of the first six coordinates and one for the last. At level $j$ of a coordinate of length $d$, the base weight is $p^{j+1-d}$. The ambient space $V$ is dual to the polynomials of weighted degree strictly below $N$. The atoms in the lattice are annihilators of weighted support conditions, some after Witt translation. See `P.M13756 24–26`, `P.M36453 11–32`, `P.M36453 40–51`, `P.M36453 77–83` and `P.M36453 92–94`.

In `P.M71008 10–23` the concrete measurement is

$$
D(S,K)=\frac{\dim(S+K)-\dim K}{\dim V}.
$$

For the auxiliary pairs, the factor identities and $a+b=c$ place the relevant points on the parametrized families `sig` and `w660062`. The interpolation estimates for the bounded grids and coordinate restrictions give inclusions, hence $D=0$ (`P.M57832 61–69`, `P.M45850 208–234` and `P.M78630 111–146`).

For the distinguished pair, two polynomials play different roles.

- The nonzero homogeneous binary form in `P.M29992 11–14` supplies a degree bound and a membership condition. A power of it is used to show that all products $FQ$ with $Q$ of weight below $\theta N$ annihilate $K_2$ (`P.M45850 106–133`, `P.M36679 96–131` and `P.M28137 319–325`).
- The multiplier $F$ itself comes from $(Y(X+Y))^{G'}$ (`P.M58465 14–15` and `P.M58465 36–45`). It is nonzero at the distinguished point when $p\nmid b_i$ and $p\nmid c_i$. This explains exactly which two units appear in `P.M78630 148–158`.

Multiplication by $F$ is injective. If $FQ$ also annihilates $S_2$, nonvanishing at the point forces the translated $Q$ to have only weights above the cutoff. The upper bound on its weight then forces $Q=0$. Thus the dimension gained is at least the dimension of the entire small polynomial space (`P.M36679 134–155`). Counting monomials yields $D(S_2,K_2)\ge\lambda=(\theta/2)^{6n+1}>0$ by `P.M19582 171–174`, `P.M45850 13–24` and `P.M45850 134–150`.

## 5. Where the limiting lattice comes from

The longest detour is easy to miss in the two lines of `P.M59412` that supply `hL`. Here are the intervening claims.

1. **A tensor approximation obstruction.** On four indices of size $2^N$, let $I$ be the indicator of $x_0=x_2$ and $x_1=x_3$. A summand contracts four sign tables around a cycle, using two opposite edges of size $2^p$ and two of size $2^{N-p}$, then divides by $2^h$. The split $p$ and shift $h$ may vary by summand. For some $\beta>0$ and natural $C$, for arbitrarily large $N$, no sum of $J\le2^{\beta N}$ such terms approximates $2^{-CN}I$ uniformly modulo integers to error at most $2^{-2CN}$. This is `P.M32970 11–30`. Its negation would give both a four-site approximation and permutation approximations on binary vector spaces (`P.M95262 13–39` and `P.M37296 63–67`). Their incompatibility, `P.M22157 18–52`, is invoked in `P.M91195 9–11`.
2. **From four points to the plane.** The obstruction forces a four-point witness where $d_{02}+d_{13}$ strictly exceeds both other pair sums (`P.M84683 75–86` and `P.M64375 168–170`). `P.M16933 14–20` passes to a `Flat` with Euclidean distance. `P.M59042 82–96` selects a minimal homogeneous functional in a closed family with a Liouville inequality for prime-power approximations. See the exact hypotheses in `P.M82827 13–23` and `P.M82827 34–51` and the composition in `P.M19771 13–14`.
3. **From the plane to filtrations.** `P.M71855 17–23` and `P.M27339 16–29` supply a mass-one model with filtrations, a Gaussian law for pairwise intersections, product rules on disjoint supports and prime-indexed functionals $\Delta_\ell$. Their deficits from a common functional are controlled in finite sums weighted by $\log\ell$ (`P.M17294 43–65`, `P.M64137 173–181` and `P.M64137 198–200`). This is the existence assertion `w016441` needed by `P.M59412 15–19`.
4. **From filtrations to the lattice.** `P.M18995 16–23` uses `P.M27266 65–69` and specializes `P.M37072 36–38` at $1/2$. It supplies the eventual normality and block data described in `P.M30832 106–112`. The lattice construction uses `P.M93477 24–42` with the fixed triple $(1,1,2)$ in `P.M07370 23–24` and `P.M07370 38–42`. This auxiliary triple supplies the construction before the varying triples enter the estimates. `P.M07370 255–286` and `P.M07370 290–296` assemble `hL`, including convergence of reductions.

## 6. One list, one scale, one contradiction

Now `P.M68143 102–121` combines `hD` with convergence from `hL`. For any $\eta>0$, eventually in the filter on index–prime pairs there is a **single** $\ell>0$ with

$$
|R(q)-\ell D(q\bmod p^n)|\le\eta\ell
$$

for every pair on the augmented list. Choose $\eta=\lambda/(2(1+C_2))$. The proof selects one pair $(i,p)$ where this holds, $p\nmid b_i c_i$, and the thresholds for the finite-dimensional estimates hold, including $N^3\le p$ (`P.M96647 109–131`).

All auxiliary pairs have $D=0$, so take $u=\eta\ell$ in step 3. The distinguished pair then satisfies

$$
(\lambda-\eta)\ell\le R(S_2,K_2)\le C_2\eta\ell.
$$

Since $\ell>0$, this implies $\lambda\le(1+C_2)\eta=\lambda/2$, contradicting $\lambda>0$. This is the final `linarith` in `P.M96647 132–143`. It rules out the counterexample sequence for a fixed $\varepsilon$ and leaves the constant existential.
