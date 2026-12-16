# Sharp Szpiro bounds for curves, heights and local indices

Why can the same constant bound a discriminant **plus** an archimedean term? The number-field proof keeps track of the finite-place contribution of 1728. It cancels the cost of passing from $j/1728$ back to $j$ at infinity. Over $\mathbb Q$ the proof adds two other arguments, one integrating over a disk in the complex plane and one counting divisors of the discriminant.

`Statements.SzpiroConjectureSharp 237–251` splits into two named parts. The original statement files in the two Alpöge–Anonymous–Claude projects are byte-identical.

| Project and reading edition | Public part | Original theorem |
| --- | --- | --- |
| [project-01, part F](../EntryPoints/project-01/SzpiroConjectureSharpF.lean#L59-L72) | `OverField` | `w791800.w765667` |
| [project-10, part Q](../EntryPoints/project-10/SzpiroConjectureSharpQ.lean#L129-L143) | `OverRationals` | `w345333.w765667` |

This is a source walkthrough with original line references. It records the definitions used here, without a new build, an independent proof check or a comparison of the height and local index conventions with other normalizations. For the shared Szpiro reductions see [the companion guide](SzpiroConjecture.md).

## Part F in project-01

### Three left sides, one right side

Take a number field $F$ of degree $d$ and a Weierstrass equation with $\Delta\ne0$. Write $j=c_4^3/\Delta$, $h(x)=\operatorname{logHeight}_1(x)/d$ and $L=\log|\operatorname{disc}F|/d$. For a finite place $v$, minimize the discriminant order over models integral there, obtaining $m_v$. The tame exponent $f_v$ is 0 when $m_v=0$. Otherwise it is 1 if a minimizing model has unit $c_4$, and 2 if none does. Put $D=\sum_v m_v\log Nv/d$ and $T=\sum_v f_v\log Nv/d$, where $Nv$ is the absolute ideal norm.

`Statements.SzpiroConjectureSharp 23, 47–73, 101–102, 112–128` bounds each of

$$
D,\qquad h(j),\qquad
H_{\mathrm{naive}}=D+\frac1d\sum_{\sigma:F\to\mathbb C}\log\max(1,|\sigma(j)|)
$$

by

$$
\left(6+\frac1{m+1}\right)(T+L)
+7\cdot 2^{\,2^{((d+3)!)^{160}(36m+42)^2}}+72
$$

for every natural $m$. The last left side uses the infinite part of the height of $j$. Adding the first two inequalities would charge the right side twice. The proof takes a different route.

### Why the constant contains $36m+42$

`P.M62298 7–12, 19–27` first defines $C_0(d,t)=2^{\,2^{((d+3)!)^{160}(t+2)^2}}$. Its abc theorem comes through `P.M84814 57–61`. In `P.M29007 7–10` a relative abc estimate has an error term

$$
C_0(r,t)\left(\frac{\log|\operatorname{disc}k|}{[k:\mathbb Q]}
+(1+\log[k:\mathbb Q])^E\right),\qquad r=[F:k].
$$

`P.M01979 7–15` sets $k=\mathbb Q$. Now $r=d$, the discriminant logarithm vanishes, and the power is 1 for any $E$. This leaves exactly $C_0(d,t)$. The [number-field abc guide](AbcInequalityFields.md) discusses the same specialization in another project.

At $t=36m+40$, $\epsilon=1/(t+1)$ satisfies
$6(1+\epsilon)/(1-5\epsilon)=6+1/(m+1)$. The $t+2$ inside $C_0$ gives $36m+42$. The equation for the function $C$ in the public statement fixes this formula. It does not allow the proof to choose an unspecified constant.

### The first two estimates

`P.M18111 54–61` supplies two theorems whose types appear at `P.M22359 47–49, 55–58`. Both projections of `w664660` are used. Only the first projection of `w566074` is needed for $H_{\mathrm{naive}}$.

Suppose $c_4c_6\ne0$ and put $x=j/1728$, so $x-1=c_6^2/(1728\Delta)$. Let $a_v,b_v$ be the orders of $c_4,c_6$ adjusted to a minimal model. Define

$$
g_v=\min(3a_v,2b_v,m_v+\operatorname{ord}_v1728),\qquad
G=\frac1d\sum_v g_v\log Nv,\qquad H=h(x)+G.
$$

`P.M44073 172–210` gives the local formulas and the inequalities used in the reduction. Write $R(x)$ for the sum of $\log Nv/d$ over places where $x$ or $x-1$ is a nonunit. If $A,B$ are the normalized sums of $a_v,b_v$, then

$$
G+R(x)\le A+B+T+4\log6,\qquad 3A\le H,\qquad 2B\le H+\log2.
$$

Apply abc in the form $h(x)\le(1+\epsilon)(R(x)+L)+C_0(d,t)$ (`P.M24050 10–12` and `P.M71087 21–25`). `P.M14037 516–538` obtains

$$
\max(D,h(j)-\log1728)\le H,\qquad
\frac{1-5\epsilon}{6}H\le(1+\epsilon)(T+L+8)+C_0(d,t).
$$

`P.M14037 495–515` handles $j=0$ or $1728$ separately. `P.M20432 37–75` bounds the maximum with additive term $7C_0(d,t)+56$ and uses $\log1728<8$ to restore the full height within the common allowance $7C_0(d,t)+72$.

### How the proof pays for the archimedean sum

The extra estimate is $H_{\mathrm{naive}}\le H$ (`P.M22568 164–167`). Read `P.M73883 229–262, 263–316` in two pieces.

1. At infinity, group embeddings by their infinite place $w$, with multiplicity $n_w$. The relation $j=1728x$ gives
   $$
   \sum_\sigma\log\max(1,|\sigma(j)|)
   \le\sum_w n_w\log^+|x|_w+d\log1728.
   $$
2. At a finite place the source proves
   $$
   m_v+\operatorname{ord}_v1728\le
   \max(0,-\operatorname{ord}_v x)+g_v.
   $$
   Multiply by $\log Nv$ and sum. The extra term on the left sums to $d\log1728$. The proof establishes finite support before distributing the sums.

The $d\log1728$ terms cancel. The remaining positive logarithms combine into `logHeight₁ x`, giving the desired comparison after division by $d$.

See the line-anchored passage translation below for the archimedean grouping and bound read in full.

### Line-anchored passage translation: grouping embeddings by infinite place

<!-- passage-translation:start -->
The archimedean half is `w326737` at `P.M73883:244–262` (project-01), proved
from the grouping lemma `w247412` at `P.M73883:229–242`. Here `w420111 W` is
the `j`-invariant (`j`), `x = j / 1728` is the guide's `x`, and `posLog t` is
`log max 1 t` (`log⁺`). Every citation `P.Mxxxxx:a–b` refers to lines `a–b`
of the original obfuscated module in project-01, recoverable byte-for-byte
(SHA-256 checked against the source inventory) with
`python3 scripts/edition.py --restore project-01 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

#### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w247412` | `P.M73883:229–242` | `lemma w247412 (f : ℝ → ℝ) (y : F) : ∑ σ : F →+* ℂ, f ‖σ y‖ = ∑ w : InfinitePlace F, (w.mult : ℝ) * f (w y)` | grouping embeddings by infinite place, with multiplicity |
| `w326737` | `P.M73883:244–262` | `lemma w326737 (W : WeierstrassCurve F) : ∑ σ, log (max 1 ‖σ (w420111 W)‖) ≤ ∑ w, (w.mult : ℝ) * posLog (w (w420111 W / 1728)) + finrank ℚ F * log 1728` | the archimedean bound of item 1 |
| `posLog` | `P.M73883:250, 255` | `Real.posLog` | `log max 1 ·`, the guide's `log⁺` |

#### Grouping (`P.M73883:229–242`)

`w247412` rewrites the embedding sum by fibers of the map
`InfinitePlace.mk` sending an embedding to its infinite place, using
`Finset.univ.sum_fiberwise` (line 232). On each fiber, every term is
constant: for `φ` in the fiber, `‖φ y‖ = w y` (lines 233–238, by
`Finset.sum_congr` and the definitional identification at line 237). The
fiber cardinality is the multiplicity `w.mult`
(`InfinitePlace.card_filter_mk_eq`, line 235), and `Finset.sum_const` with
`nsmul_eq_mul` gives `(w.mult : ℝ) * f (w y)` (lines 235–236). This is the
guide's `n_w` weighting, with `w.mult` the number of embeddings above `w`.

#### Per-embedding bound (`P.M73883:244–262`)

For each embedding `σ`, write `j = 1728 * (j / 1728)` (line 251, by
`mul_div_cancel₀`). Then `log max 1 ‖σ j‖` as `posLog` of the product splits
by `Real.posLog_mul` (line 256): `posLog ‖σ j‖ ≤ posLog ‖σ (j/1728)‖ +
log 1728`, where the constant term is `posLog ‖(1728 : ℂ)‖ = log 1728`
(lines 257–259, by `Real.posLog_eq_log` and `norm_num`). Summing over `σ`
(line 260, `Finset.sum_le_sum`) and grouping the `posLog` sum by `w247412`
(line 249, applied before the bound) gives the displayed inequality. The
constant term sums to `d * log 1728` since there are `d = finrank ℚ F`
embeddings (`Embeddings.card`, lines 261–262). This `d log 1728` is the term
that cancels against the finite-place sum in item 2, as the guide states.

#### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- `InfinitePlace.card_filter_mk_eq` (fiber cardinality is the multiplicity)
  and `Embeddings.card` (number of embeddings is the degree), at
  `P.M73883:235` and `:261`.
- The `posLog` API: `Real.posLog_eq_log_max_one`, `Real.posLog_mul`,
  `Real.posLog_eq_log`, at `P.M73883:252–258`. Mathlib lemmas.
- The finite-place half (`P.M73883:263–316`, item 2 above) and the assembly
  `w472937`. Outside this passage.
<!-- passage-translation:end -->

`P.M05588 19–24, 66–68` and `P.M74488 35–38` supply this comparison to `P.M09662 321–368`. The argument gives

$$
\frac{1-5\epsilon}{6}H_{\mathrm{naive}}
\le (1+\epsilon)(T+9+L)+C_0(d,t).
$$

If $c_4c_6=0$, `P.M09662 369–396` instead uses $D\le5T+12\log6$ and bounds each archimedean summand by $\log1728$. `P.M68303 26–63, 98–115` includes the field discriminant in the abc error and clears denominators to obtain the stated bound. `Statements.SzpiroConjectureSharpProvedF 8–34` identifies the public predicates with the internal ones and transfers the triple.

## Part Q in project-10

For a globally minimal integral equation with $\Delta\ne0$, let $N$ be the product of prime powers using the infimum over Tate-form candidates $f+\operatorname{componentCount}(\kappa)=v_p(\Delta_U)+1$. See `Statements.SzpiroConjectureSharp 39–41, 136–201`. With $n\in\mathbb N$ put

$$
\epsilon=\frac1{n+6},\qquad K=\operatorname{tower}(3,12(n+5)+90),\qquad
B=6\left(K(36N)^{1+\epsilon}\right)^{1/(2(1-5\epsilon))}.
$$

The tower iterates $u\mapsto2^u$ three times. `Statements.SzpiroConjectureSharp 211–212, 242–247` fixes $B$ and requires three conclusions. `P.M04824 9–10, 15–25` supplies integer abc at index $n+5$ and invokes the argument at `P.M75345 63–97` via `P.M56423 9–11`.

The first conclusion is $\max(|c_4|^3,c_6^2,1728|\Delta|)\le B^{12}$. The [companion guide](SzpiroConjecture.md) follows the extraction of $u^4,u^6$ from the invariants and the abc estimate for the resulting cube minus square. The intermediate conductor is $T_W=\prod_{p\mid\Delta}p^{1+\mathbf1_{p\mid c_4}}$. `P.M93117 61–71` supplies $T_W\mid N$ with $N>0$, allowing monotonicity in the conductor.

### Why a disk gives the second conclusion

`Statements.SzpiroConjectureSharp 89–95` defines

$$
f(x)=4x^3+b_2x^2+2b_4x+b_6,\qquad
\mathcal A=2\int_{\mathbb C}|f(x)|^{-1}\,dx,\qquad
h_{\mathrm{int}}=-\tfrac12\log\mathcal A.
$$

This is `faltingsHeightInt` on the given equation. `P.M45237 96–116` uses three distinct roots. The integrable majorant has translated, truncated inverse distances near the roots and a tail $16(1+|x|)^{-3}$.

Let $S=\max(|c_4|^3,c_6^2)>0$ and $R=S^{1/6}$. `P.M21472 10–48, 50–96` shifts the cubic to

$$
f(u-b_2/12)=4u^3-(c_4/12)u-c_6/216.
$$

On $|u|<R$ we have $|c_4|\le R^2$ and $|c_6|\le R^3$, hence $|f|\le5R^3$. The zeros have measure zero. Integrating the lower bound for the reciprocal over this disk gives $\mathcal A\ge2\pi/(5R)\ge S^{-1/6}$. Consequently

$$
h_{\mathrm{int}}\le \frac1{12}\log S\le\log B.
$$

`P.M74234 58–60` and `P.M16585 28–77` assemble this estimate first with $T_W$. `P.M75345 21–30, 51–61, 63–69, 77–79` rewrites the logarithm and enlarges the conductor to $N$.

### Why a divisor count gives the third conclusion

`Statements.SzpiroConjectureSharp 221–232` uses an explicit set of nonsingular points. An affine point is excluded when $|x|_p\le1$ and both indicated partial derivatives have norm less than one. Let $i_p$ be the index of the additive subgroup generated by the included points. `tamagawaProduct` is the product of these indices.

The [reduction `tamagawaDivisorReduction`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L100-L102) (`w951654`, `P.M47790 94–96`) takes five inputs in this order. They are hypotheses of this step. In the last four, $p$ is a prime and $W$ an equation over $\mathbb Z_p$.

1. [`TateNormalFormExists`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L64-L66) (`w861041`, `P.M47790 58–60`). For an integral globally minimal $W$ with $\Delta\ne0$ and every prime $p$, some change of variables $C$ over $\mathbb Z_p$ with $u=1$ puts $W$ over $\mathbb Z_p$ in the [Tate form](../Edition/P/Consequences/L/LocalReductionTypesAndConductor.lean#L58-L69) of a Kodaira symbol $\kappa$.
2. [`AdditiveDiscValuationBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L68-L71) (`w696498`, `P.M47790 62–65`). If $\Delta\ne0$ and $W$ is in the Tate form of a symbol $\kappa$ different from every $\mathrm I_n$, then $p\mid c_4$ and $\operatorname{componentCount}(\kappa)+1\le v(\Delta)\le\operatorname{componentCount}(\kappa)+1+v_p(1728)$. Here $v(\Delta)$ is the valuation of $\Delta$ in $\mathbb Z_p$ and $v_p(1728)$ the $p$-adic valuation of the integer 1728.
3. [`TamagawaIndexInvariant`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L77-L79) (`w118949`, `P.M47790 71–73`). Every change of variables over $\mathbb Z_p$ leaves $i_p$ unchanged.
4. [`AdditiveTamagawaBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L88-L90) (`w910917`, `P.M47790 82–84`). Under the hypotheses of the second input, $1\le i_p\le\min(4,\operatorname{componentCount}(\kappa))$.
5. [`MultiplicativeTamagawaBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L94-L96) (`w026289`, `P.M47790 88–90`). If $W$ is in the Tate form of $\mathrm I_n$, then $1\le i_p\le\max(n,1)$. Here $n=0$ is allowed. The input does not assume $\Delta\ne0$, but the Tate form of $\mathrm I_n$ includes $p^{n+1}\nmid\Delta$, which forces it.

The conclusion is [`TamagawaDivisorBound`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L43-L47) (`w093067`, `P.M47790 37–41`). The source proves the five inputs as `w661081`, `w975168`, `w831795`, `w705368` and `w807861` (`P.M64755 56, 58–65, 79–81, 96–97, 105–106`) and [applies the reduction to them](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L114-L116) at `P.M64755 108–110` (`w174176`).

**The local bound.** [`local_index_bounds`](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L22-L45) (`w622346`, `P.M19923 17–40`) fixes an integral globally minimal $W$ with $\Delta\ne0$ and a prime $p$. Global minimality is used only to apply the first input, which gives $C$ with $u=1$ and $\kappa$. A change of variables multiplies the discriminant by $u^{-12}$, so $C\cdot W$ has the same discriminant $\Delta$ over $\mathbb Z_p$. By the third input it also has the same $i_p$. The proof then bounds $i_p$ for $C\cdot W$.

* If $\kappa=\mathrm I_n$, the fifth input gives $1\le i_p\le\max(n,1)$. The Tate form of $\mathrm I_n$ includes $p^n\mid\Delta$ in $\mathbb Z_p$. Since $\Delta\ne0$, this means $n\le v(\Delta)$. [The valuation identity](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L16-L20) (`w093479`, `P.M19923 11–15`) identifies $v(\Delta)$ in $\mathbb Z_p$ with $v_p(\Delta)$ for the integer $\Delta$. Hence $\max(n,1)\le\max(1,v_p(\Delta))$.
* Otherwise the fourth input gives $1\le i_p\le\min(4,\operatorname{componentCount}(\kappa))\le\operatorname{componentCount}(\kappa)$. The lower bound of the second input gives $\operatorname{componentCount}(\kappa)+1\le v_p(\Delta)$, again by the valuation identity. So $i_p<v_p(\Delta)$. The cap 4, the divisibility $p\mid c_4$ and the upper bound on $v(\Delta)$ are not used.

In both cases $1\le i_p\le\max(1,v_p(\Delta))$. For example, $v_p(\Delta)=1$ allows only $\mathrm I_1$. Every component count is at least 1, so the second input excludes the additive symbols. The Tate form of $\mathrm I_n$ requires $p^n\mid\Delta$ and $p^{n+1}\nmid\Delta$, which forces $n=1$ and hence $i_p=1$. With $v_p(\Delta)=5$, type $\mathrm I_5$ gives $i_p\le5$. Another symbol needs $\operatorname{componentCount}(\kappa)\le4$, which leaves only II, III and IV with counts 1, 2 and 3, so $i_p\le3$. If $p\nmid\Delta$, then $\max(1,0)=1$ forces $i_p=1$.

**The product.** The source defines the product as [`∏ᶠ` over all primes](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L38-L41) (`w283458`, `P.M47790 32–35`). In Lean `∏ᶠ` is 1 when infinitely many factors differ from 1. [`global_index_bounds`](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L57-L82) (`w740392`, `P.M19923 52–77`) proves the reduction. The local bound is the first part of the conclusion. For the second part, [`localIndexAt` and `localIndexAt_prime`](../Edition/P/Consequences/G/GlobalLocalIndexBounds.lean#L47-L55) (`w554729` and `w232135`, `P.M19923 42–50`) give a function on all natural numbers, with value $i_n$ at a prime $n$ and 1 otherwise. The product still ranges over primes, with each factor evaluated at the underlying natural number. A prime outside $\Delta$ has $i_p=1$, so every factor different from 1 comes from a prime dividing $|\Delta|$. Since $\Delta\ne0$, these primes form a finite set, and `∏ᶠ` becomes the ordinary product of `localIndexAt` over the prime factors of $|\Delta|$ as natural numbers. This is the form in which the divisor count is written. Finally $\tau(|\Delta|)=\prod_{p\mid\Delta}(v_p(\Delta)+1)$ and $\max(1,v_p(\Delta))\le v_p(\Delta)+1$, so the following comparison holds factor by factor.

$$
\prod_p i_p=\prod_{p\mid\Delta}i_p\le\prod_{p\mid\Delta}\max(1,v_p(\Delta))\le\prod_{p\mid\Delta}(v_p(\Delta)+1)=\tau(|\Delta|),
$$

where $\tau$ counts positive divisors. Take the equation $[0,-1,1,-10,-20]$, with $\Delta=-11^5$. It is globally minimal in the sense of [`ImportedIsGloballyMinimal`](../Edition/P/Consequences/A/AbcHallAndSzpiroCorollaryStatements.lean#L19-L21). Here is a direct check for this example. Write the scale of a rational change of variables as $u=a/b$ in lowest terms. The new discriminant is $-11^5 b^{12}/a^{12}$. Integrality forces $a^{12}\mid 11^5$, hence $|a|=1$, so its absolute value cannot decrease. Under the five inputs, the local bounds give $\prod_p i_p\le5$, while $\tau(11^5)=6$. The statement [`Conductor11Example`](../Edition/P/Consequences/T/TamagawaConductorStatements.lean#L104-L106) (`w546309`, `P.M47790 98–100`), a `def … : Prop`, says that the conductor is 11 and the product is 5. The source [proves it](../Edition/P/Consequences/D/DivisibilityAndJointCorollaries.lean#L118-L120) as `w054341` (`P.M64755 112–114`).

For **every** integer $k\ge1$, `P.M47223 43–70, 72–104` estimates the divisor factor $e+1$ for $p^e$. If $p\ge2^k$, then $e+1\le2^e\le p^{e/k}$. For smaller primes it uses $2k\,p^{e/k}$. There are at most $2^k$ such primes.

Thus `P.M75345 80–97` concludes

$$
\prod_p i_p\le (2k)^{2^k}|\Delta|^{1/k}\le (2k)^{2^k}B^{12/k}.
$$

`Statements.SzpiroConjectureSharpProvedQ 20–39, 41–80, 82–92` checks the height and index definitions, matches the two sets of Tate witnesses constructor by constructor and transfers all of `w066376`. The ordinary rational wrapper keeps only its first projection.

## Reading the originals

Use parts 1, 2 and 10 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) with the [inventory command](../CONTRIBUTING.md#trace-the-mathematics). These excerpts show the cancellation at 1728 and the disk estimate.

```sh
python3 scripts/inventory.py --read . project-01 P.M73883 | cat -n | sed -n '281,316p'
python3 scripts/inventory.py --read . project-10 P.M21472 | cat -n | sed -n '65,96p'
```
