# Fueter–Pólya explicit injectivity over the rationals

Let $T_0(z)=z$ and $T_{h+1}(z)=2^{T_h(z)}$.
For **every odd natural number** $n\ge T_6(421)$, the function

$$
F_n\colon\mathbb Q^2\longrightarrow\mathbb Q,\qquad F_n(x,y)=x^n+3y^n
$$

is injective. Thus $421$ is the input to six exponentiations. The cutoff is even, so the first eligible odd integer is $T_6(421)+1$.
The same cutoff works for all rational inputs, regardless of denominators.

The [entry point](../EntryPoints/project-03/FueterPolyaExplicit.lean#L12-L24) identifies the predicate by reflexivity, specializes the equality at $421$ and transports the theorem.
See [`Statements.FueterPolyaExplicit` 11–17](../Edition/Statements/FueterPolyaExplicit.lean#L11-L17) (`InjectiveFrom` and `Statement`) and [`Statements.FueterPolyaExplicitProved` 4–12](../Edition/Statements/FueterPolyaExplicitProved.lean#L8-L16) (`w223513.w685450`, `w223513.w118672` and `w223513.w765667`).
Unqualified source references here use `project-03` of the Alpöge–Anonymous–Claude archive.
Module-qualified line ranges written in prose (such as `P.M72944 10–76`) are inclusive archive lines; reading-edition links (under `Edition/`, excluding the `EntryPoints/` and `CONTRIBUTING.md` links) point to the corresponding lines in the reading edition, shifted by opening headers (where present; `Statements.FueterPolyaExplicit` has none) and wrapped lines (five in `P.M72944`, one in `P.M45540` and two in `P.M50041`).
This walkthrough follows the source without independently checking the upstream arithmetic estimates in Lean.

Oddness matters since even powers identify $(1,0)$ and $(-1,0)$.
Oddness alone is insufficient. At $n=1$ both $(3,0)$ and $(0,1)$ map to $3$.
The theorem gives a sufficient bound and leaves smaller odd exponents undecided by this statement.

## The arithmetic input

[`PrimitiveSumRadicalBound`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L97-L99) (`w487288`, `P.M89084 92–94`) and [`RadicalToPowerInjectivity`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L101) (`w349447`, `P.M89084 96`) isolate the following implication, using the strict-threshold predicate [`OddPowerInjectionAbove`](../Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean#L18) (`w061301`, `P.M89084 13`). Suppose a natural number $A$ works for both $r=3$ and $r=4$.
For every integer tuple $x=(x_i)_{i=1}^r$ with sum zero, gcd one and **no nonempty proper vanishing subsum**, require

$$
|x_i|\le \exp(A)\operatorname{rad}\left(\left|\prod_j x_j\right|\right)^4
\quad\text{for every }i.
$$

Here the radical is the product of distinct prime divisors.
Singleton subsums ensure that all $x_i$ are nonzero.
The conclusion is injectivity of $F_n$ for odd $n>24+2A$.
The proof of this implication in [`P.M15143`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean) is shared with `project-05`. Its two copies have identical SHA-256 hashes.

## From a collision to a primitive tuple

Suppose $F_n(u,v)=F_n(u',v')$.
[`rat_injective_of_radical_bound`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L345-L365) (`w462419`, `P.M15143 340–360`), via [`exists_int_mul_of_den_dvd`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L338-L343) (`w242572`, `P.M15143 333–338`), multiplies through by the $n$th power of the product $D$ of the four positive denominators.
It suffices to prove

$$
a^n+3b^n=c^n+3e^n\quad\Longrightarrow\quad (a,b)=(c,e)
$$

for integers. If the four coordinates are zero this holds immediately.
Otherwise [`int_power_pair_unique`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L307-L336) (`w372016`, `P.M15143 302–331`) calls `Finset.extract_gcd` to pull out a normalized gcd $G$ with unit-gcd quotient tuple $w$, verifies $G\ne0$ (since not all four coordinates vanish), cancels $G^n$, and turns $\gcd w=1$ into the condition that no prime divides all four coordinates.
Now no prime divides all coordinates. The proof will take a **second gcd**, this time of the weighted powers, before applying the arithmetic input.

### Why there are three or four summands

Odd powers are strictly increasing on integers. If $a=c$ or $b=e$, equality follows in the other coordinate.
Also $x^n=3y^n$ with $n\ge2$ forces $y=0$. Otherwise $y\ne0$ yields $|y|^n\ne0$, and applying `padicValNat 3` to $|x|^n=3|y|^n$ gives
$n\,v_3(|x|)=1+n\,v_3(|y|)$, impossible modulo $n$ since $1<n$ ([`eq_zero_of_pow_eq_three_mul_pow`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L21-L33), `w180286`, `P.M15143 16–28`).

See the line-anchored passage translation below for both lemmas read in full.

### Line-anchored passage translation: the valuation lemma and the small-integer lemma

<!-- passage-translation:start -->
Two short lemmas at `P.M15143:8–28` (project-03) carry the elementary steps
above. `w180286` (lines 16–28) is the valuation argument. `w697995` (lines
8–14) says odd powers fix `−1, 0, 1`, used at the end of the primitive-tuple
step. Every citation `P.Mxxxxx:a–b` refers to lines `a–b` of the original
obfuscated module in project-03, recoverable byte-for-byte (SHA-256 checked
against the source inventory) with
`python3 scripts/edition.py --restore project-03 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

#### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w180286` | `P.M15143:16–28` | `theorem w180286 {n : ℕ} (hn : 2 ≤ n) {x y : ℤ} (h : x ^ n = 3 * y ^ n) : y = 0` | reading name `eq_zero_of_pow_eq_three_mul_pow` |
| `w697995` | `P.M15143:8–14` | `theorem w697995 {n : ℕ} (hn : Odd n) {x : ℤ} (hx : |x| ≤ 1) : x ^ n = x` | reading name `odd_pow_eq_self_of_abs_le_one` |

#### The valuation lemma (`P.M15143:16–28`)

Proof by contradiction. Assume `y ≠ 0` (line 18, `by_contra hy`). Taking
`natAbs` of both sides of `x^n = 3 y^n` gives the equation in naturals
`x.natAbs^n = 3 * y.natAbs^n` (line 19, by `Int.natAbs_pow` and
`Int.natAbs_mul`). The instance `Fact (Nat.Prime 3)` is supplied (line 21),
`padicValNat 3` is applied to both sides (line 22), and the API rewrites
`padicValNat.pow`, `padicValNat.mul` (needs `3 ≠ 0` and `y.natAbs^n ≠ 0`,
line 20), and `padicValNat_self` (value at `3` is `1`) give
`n * v₃(|x|) = 1 + n * v₃(|y|)` (lines 23–24). Reducing modulo `n` (line 25),
both `n * _` terms vanish (`Nat.mul_mod_right`, `Nat.add_mul_mod_self_left`)
and `1 % n = 1` since `1 < n` (`Nat.mod_eq_of_lt`, `show 1 < n by omega`),
leaving `0 = 1` after simplification, closed by `omega` (lines 26–28). The
guide's congruence statement is this reduction, verbatim.

Note the hypothesis is only `2 ≤ n`. No parity is used. The guide applies
the lemma to odd `n`, but the proof works for every `n ≥ 2`.

#### The small-integer lemma (`P.M15143:8–14`)

`|x| ≤ 1` gives `−1 ≤ x ∧ x ≤ 1` (`abs_le.1`, line 10). Oddness gives
`n ≠ 0` (line 11, `hn.pos.ne'`). `interval_cases x` leaves three cases
(`x = −1, 0, 1`), closed by `hn.neg_one_pow`, `zero_pow`, and `one_pow`
respectively (lines 12–14). This is the step the guide cites at the end of
the primitive-tuple argument: coordinates in `{−1, 0, 1}` are fixed by the
odd power, so the weighted equation becomes linear.

#### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The `padicValNat` API at `P.M15143:23–26`: `padicValNat.pow`,
  `padicValNat.mul`, `padicValNat_self`. Mathlib lemmas, used at their
  statements only.
- `Odd.neg_one_pow`, `Int.natAbs_pow`, `Int.natAbs_mul`. Mathlib lemmas.
<!-- passage-translation:end -->

Assume a genuine collision remains ($a\ne c$ and $b\ne e$). In the zero sum $(a^n,3b^n,-c^n,-3e^n)$, a vanishing pair involving the first term would give one of the following.

* $a^n+3b^n=0$. Since $n$ is odd, $a^n=3(-b)^n$ and $c^n=3(-e)^n$; the valuation lemma gives $b=0$ and $e=0$, hence $a=0=c$ (as $n\ne0$).
* $a^n=c^n$, already excluded by injectivity of the odd power.
* $a^n=3e^n$. The valuation lemma gives $e=0$, the remaining equation $c^n=3b^n$ gives $b=0$, and then $a=0=c$.

Each possibility contradicts $a\ne c$ ([`primitive_power_pair_unique`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L216-L244), `w450191`, `P.M15143 211–239`; the full proof runs through `P.M15143 300`, [reading lines 216–305](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L216-L305)).
Every other vanishing pair would leave its complementary pair vanishing too.
Thus if all four coordinates are nonzero, no proper nonempty subsum vanishes.
If one coordinate is zero, the remaining three must be nonzero, and their sum zero rules out any zero pair.
See [`three_term_proper_sum_ne_zero`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L35-L50) (`w915860`, `P.M15143 30–45`) and [`four_term_proper_sum_ne_zero`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L52-L70) (`w372530`, `P.M15143 47–65`) for the subsum lemmas, and [the five-way split](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L245-L299) (`P.M15143 240–294`) for the four single-zero cases — routed through [`three_term_power_sum_abs_le_one`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L210-L214) (`w132494`, `P.M15143 205–209`) on $(b,c,e)$ with weights $(3,-1,-3)$, $(a,c,e)$ with $(1,-1,-3)$, $(a,b,e)$ with $(1,3,-3)$ and $(a,b,c)$ with $(1,3,-1)$ — together with the all-nonzero four-term case on $(a,b,c,e)$ with weights $(1,3,-1,-3)$.

## Where the number 24 comes from

Write the surviving terms as $s_i z_i^n$ with $s_i\in\{1,-1,3,-3\}$ and $z_i\ne0$.
The coordinates have no common prime divisor, hence $\gcd_i z_i^n=1$.
Set $g=\gcd_i(s_i z_i^n)>0$. Since each $s_i$ divides $3$, we have $g\mid3$.
The tuple $x_i=s_i z_i^n/g$ now meets all the hypotheses of the arithmetic input ([`P.M15143` 67–128](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L72-L133)).

Take $M=\max_i |z_i|$, attained at $i_0$. Suppose $M\ge2$.
Every prime dividing $\prod_i x_i$ divides $3\prod_i z_i$.
Having at most four summands gives

$$
\operatorname{rad}\left(\left|\prod_i x_i\right|\right)\le 3M^4.
$$

The bound $g\le3$ gives $M^n\le3|x_{i_0}|$.
Combining the estimates and using $\exp(A)\le4^A$ yields

$$
M^n\le3\exp(A)(3M^4)^4\le243\cdot4^A M^{16}.
$$

On the other hand $n>24+2A$ implies $n-16\ge9+2A$, whence

$$
M^n\ge2^{9+2A}M^{16}=512\cdot4^A M^{16}.
$$

This is the contradiction in [`P.M15143` 129–203](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L134-L208). It explains the chosen margin $24$ without claiming it is optimal.
Thus every original primitive coordinate lies in $\{-1,0,1\}$.
[`odd_pow_eq_self_of_abs_le_one`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L13-L19) (`w697995`, `P.M15143 8–14`) fixes these three integers, turning the equation into $a+3b=c+3e$. Unpacking only $|a|\le1$ and $|c|\le1$, the [closing step](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L300-L305) (`P.M15143 295–300`) derives $a=c$ by `omega`, contradicting $a\ne c$.

### Following the primitive-tuple step and contradiction

The entire normalization and size bound sits in [`primitive_power_sum_abs_le_one`](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L72-L208) (`w690467`, `P.M15143 67–203`).

**Hypotheses.** For natural numbers $A,n,r$ and tuples $z,s\colon\operatorname{Fin} r\to\mathbb Z$, the [statement](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L72-L76) (`P.M15143 67–71`) takes nine assumptions: `PrimitiveSumRadicalBound A`, the strict inequality $24+2A<n$, $r=3\lor r=4$, $s_i\mid 3$ and $s_i\ne0$ for all $i$ (over $\mathbb Z$ the divisors of $3$ are $\pm1,\pm3$, and $s_i\ne0$ is passed explicitly), $z_i\ne0$ for all $i$, $\sum_i s_i z_i^n=0$, $\sum_{i\in I} s_i z_i^n\ne0$ for every nonempty proper $I\subseteq\operatorname{Fin} r$, and no prime $p\in\mathbb N$ dividing $z_i$ for every $i$.
It does **not** assume $n$ is odd; inside `P.M15143`, parity is used only in `w450191` and `w697995` (and threaded down by `w372016` and `w462419`).
From $r\in\{3,4\}$, [lines 77–78](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L77-L78) (`P.M15143 72–73`) record $r\le4$ and an inhabitant $0\in\operatorname{Fin} r$.

**First and second gcds.** Put $G=\gcd_i(z_i^n)$ ([lines 79–94](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L79-L94), `P.M15143 74–89`).
In $\mathbb Z$, `Finset.gcd` equals its own normalization, so $G\ge0$.
If $G\ne1$, then $G.\mathrm{natAbs}\ne1$, so `Nat.exists_prime_and_dvd` supplies a prime $p\mid G.\mathrm{natAbs}$ (which also handles $G=0$).
Hence $(p:\mathbb Z)\mid z_i^n$ and by primality $(p:\mathbb Z)\mid z_i$ for every $i$, contradicting primitivity; thus $G=1$.
Next set $g=\gcd_i(s_i z_i^n)$ ([lines 95–112](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L95-L112), `P.M15143 90–107`).
Since $s_i\mid 3$, each $s_i z_i^n$ divides $3z_i^n$, so

$$
g\mid\gcd_i(3z_i^n)=\operatorname{normalize}(3)\cdot G=3.
$$

Again normalization gives $g\ge0$, while $g\mid s_0 z_0^n\ne0$ (using $s_0\ne0$, $z_0\ne0$ and $0\in\operatorname{Fin} r$) forces $g\ne0$, so $0<g\le3$.
Defining $x_i=(s_i z_i^n)/g$ via exact integer division gives $s_i z_i^n=g x_i$ ([lines 113–133](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L113-L133), `P.M15143 108–128`).
Factoring out and cancelling $g\ne0$ transfers $\sum_i x_i=0$ and nonvanishing of every nonempty proper subsum to $x$, and yields $\gcd x=1$ from $g=\gcd_i(g x_i)=\operatorname{normalize}(g)\cdot\gcd x=g\cdot\gcd x$.

**Bounding the radical and closing the contradiction.** `Finite.exists_max` chooses $i_0$ maximizing $|z_i|$; assuming for contradiction $1<|z_{i_0}|$ gives the integer bound $2\le|z_{i_0}|$, so $M=|(z_{i_0}:\mathbb R)|\ge2$ and $|z_j|\le M$ for all $j$, after which `PrimitiveSumRadicalBound A` is applied at $(r,x,i_0)$ ([lines 134–145](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L134-L145), `P.M15143 129–140`).
Note $3\prod_j z_j\ne0$ since every $z_j\ne0$ ([lines 146–147](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L146-L147), `P.M15143 141–142`).
For any prime $p$ in `primeFactors` of $\bigl|\prod_j x_j\bigr|$, divisibility $x_j\mid g x_j=s_j z_j^n$ gives $\prod_j x_j\mid\prod_j(s_j z_j^n)$, so $(p:\mathbb Z)$ divides some $s_j z_j^n$; hence $(p:\mathbb Z)\mid s_j\mid 3$ or $(p:\mathbb Z)\mid z_j^n$ (so $(p:\mathbb Z)\mid z_j$), giving $p\mid\bigl|3\prod_j z_j\bigr|$ ([lines 148–161](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L148-L161), `P.M15143 143–156`).
No separate proof that $\prod_j x_j\ne0$ is used here because `0.primeFactors` is empty and nonvanishing is needed only on the right.
Thus the product of the prime factors of $\bigl|\prod_j x_j\bigr|$ divides the positive natural number $\bigl|3\prod_j z_j\bigr|$, yielding

$$
\operatorname{rad}\!\left(\left|\prod_j x_j\right|\right)\le\left|3\prod_j z_j\right|=3\prod_j|z_j|\le 3M^r\le 3M^4,
$$

using $M\ge1$ and $r\le4$ at the last step ([lines 162–175](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L162-L175), `P.M15143 157–170`).
On the left-hand side, $g>0$ turns $|s_{i_0} z_{i_0}^n|=|g x_{i_0}|$ into $|s_{i_0}|M^n=g|x_{i_0}|$; combining $1\le|s_{i_0}|$ (from $s_{i_0}\ne0$), $M^n\ge0$ and $g\le3$ gives $M^n\le3|x_{i_0}|$ ([lines 176–188](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L176-L188), `P.M15143 171–183`).
Writing $\exp(A)=e^A\le 4^A$ via `Real.exp_one_lt_d9` ([lines 189–191](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L189-L191), `P.M15143 184–186`) produces $M^n\le 243\,(4^A M^{16})$ ([lines 192–199](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L192-L199), `P.M15143 187–194`).
Conversely, $24+2A<n$ in $\mathbb N$ gives $16\le n$ and $9+2A\le n-16$; with $M\ge2$, $512\cdot 4^A=2^{9+2A}\le M^{n-16}$, and multiplying by $M^{16}$ via `pow_sub_mul_pow` gives $512\,(4^A M^{16})\le M^n$ ([lines 200–206](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L200-L206), `P.M15143 195–201`).
Positivity of $4^A M^{16}$ then finishes the contradiction by `linarith` ([lines 207–208](../Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean#L207-L208), `P.M15143 202–203`).

## Supplying the bound

The rest of the proof has to provide a single $A$ for the tuple estimate. The symbol $j$ below is the number of summands minus one, distinct from the exponent $n$.

1. [`P.M15024` 15–20](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L20-L25) supplies an estimate for a system of $j+1$ linear forms, the coordinate forms together with their sum ([`P.M41196` 53–70](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L59-L76)).
   [`P.M72944` 10–76](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L15-L86) uses this to prove a height bound of the type in [`P.M41196` 91–97](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L97-L103).
   If the first estimate uses a proximity bound $S(j,d,t)$, the new function is
   $U(j,d,t)=S(j,d,(t+1)(\binom j2+1))+2j^2$ ([`P.M96122` 42–43](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L47-L48)).
2. [`P.M22364` 13–45](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L18-L50) specializes the number field to $\mathbb Q$ and exponentiates the logarithmic inequality for a primitive integer tuple.
   At $t=0$ the power of the radical is $\binom j2+1$, equal to two for three summands and four for four summands.
   Since the radical is at least one, [`P.M12871` 13–29](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L18-L34) uses power four in both cases and any common upper bound on $U(j,1,0)$ for $j\le3$.
3. [`P.M15024` 322–331](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L327-L336) bounds $U(j,d,0)$ for $20\le y$ and $j,d\le y$ by $2^{2^{T_4(y+400)}}=T_6(y+400)$.
   The extra two exponentiations are built into the bound predicate ([`P.M26213` 26](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L31)).
   Set $y=20$. We may take **$A=T_6(420)$**.
4. [`P.M12871` 31–50](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L36-L55) proves $24+2T_6(420)<T_6(421)$.
   Specifically $T_4(420)\ge2$ and $T_4(421)\ge T_4(420)+1$ by [`P.M26213` 9–24](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L14-L29).
   For $v\ge u+1$ and $u\ge2$, one has $24+2\cdot2^{2^u}<2^{2^v}$.
   This strict comparison is why the public statement can use an inclusive lower bound.

In fact [`P.M12871` 44–52](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L49-L57) proves the predicate for every starting value $z\ge421$ before specializing to $421$.

### Tracing the bound reduction

In the Lean files below, the parameter $j$ (summands minus one, with $j\ge2$) is written `n`; we keep $j$ here to separate it from the exponent $n$ of $F_n$, and write $h$ for the absolute logarithmic projective height `absoluteLogProjectiveHeight`.

**From proximity to a zero-sum radical bound (`P.M72944`).**
[`uniform_zero_sum_radical_bound_of_proximity`](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L15-L86) (`w972596`, `P.M72944 10–76`; wrapped in the reading edition at archive lines 10, 11, 38, 43 and 49) turns a function of bounds $S\colon\mathbb N\to\mathbb N\to\mathbb N\to\mathbb N$ into [`kappa40_2`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L47-L48) (`w645805`, `P.M96122 42–43`),
$U(j,d,t)=S\bigl(j,d,(t+1)(\binom j2+1)\bigr)+2j^2$.
It takes five hypotheses in order; here they are theorem hypotheses, and `P.M12871` later instantiates all five with proved lemmas. For a number field $K$ and $x=(x_0,\dots,x_j)\in K^{j+1}$, write $x'=(x_1,\dots,x_j)$, let $L$ be [`sumAndCoordinateForms`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L62-L63) (`w865166`, `P.M41196 56–57`, with row $0$ identically $1$ and row $i+1$ the $i$th standard basis vector), write $\operatorname{hh}(L)=1+\operatorname{listHeight2}(L)+\log|\operatorname{discr} K|$ ([`hhNonneg2`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L18), `w767044`, `P.M41196 12`), $\Delta_K=1+\log|\operatorname{discr} K|$, and $\Phi_T$ for [`frameProximitySum`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L20-L23) (`w032363`, `P.M41196 14–17`).

1. [`UniformZeroSumProximityBound`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L76) (`w634511`, `P.M41196 70`): for all $j,d,t\in\mathbb N$ with $j\ge2$, [`ZeroSumProximityBound`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L65-L73) (`w668280`, `P.M41196 59–67`) holds with constant $S(j,d,t)$. Whenever $[K:\mathbb Q]=d$, $\sum_i x_i=0$, $x$ satisfies [`NoVanishingSubsum`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L59-L60) (`w820413`, `P.M41196 53–54`), the **strict** threshold $S(j,d,t)\operatorname{hh}(L)<h(x')$ holds, and $(T,f_\infty,f_{\mathrm{fin}})$ satisfies [`PlacewiseLinearIndependent`](../Edition/P/Roth/S/SubspaceStatementsZilberPinkCopy.lean#L42-L44) (`v249888`, `P.M47247 36–38`, requiring the chosen $j$-tuples of forms from $L$ to be linearly independent over $K$ at every infinite place $w$ and at every finite place $v\in T$, with no condition on the total function $f_{\mathrm{fin}}$ at finite places outside $T$), we have
   $\Phi_T(x')\le\bigl(j+\tfrac1{t+1}\bigr)h(x')+\binom j2\frac{\log N(T)}{[K:\mathbb Q]}$, where $N(T)$ is the product of ideal norms over the finite set $T$ of finite places.
2. [`zeroSumFrameProximityBound`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L29-L34) (`w108576`, `P.M96122 24–29`): for every $K$, $j\ge2$, and zero-sum $x\in K^{j+1}$ without vanishing nonempty proper subsums, there exists a placewise linearly independent choice $(T,f_\infty,f_{\mathrm{fin}})$ with $R_T:=\frac{\log N(T)}{[K:\mathbb Q]}=\operatorname{logRadical2}(x)$ ([`logRadical2`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L55-L57), `w655385`, `P.M41196 49–51`, summing $\log N(v)$ over finite places $v$ where not all $v(x_i)$ agree and dividing by $[K:\mathbb Q]$) and $(j+1)h(x)-j\log j\le\Phi_T(x')$.
3. [`zeroSumTailHeightBounds`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L36-L39) (`w112082`, `P.M96122 31–34`): for $j\ge1$ and the same $K,x$, both $h(x')\le h(x)$ and $h(x)\le h(x')+\log j$.
4. [`sumCoordinateFormsDiscriminantIdentity`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L41-L42) (`w602839`, `P.M96122 36–37`): $\operatorname{hh}(L)=\Delta_K$ for every $K$ and $j$.
5. [`listHeightAndLogBounds`](../Edition/P/Roth/Z/ZeroSumProximityAndBoundDefinitions.lean#L25-L27) (`w672945`, `P.M96122 20–22`): instantiated at [line 22](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L22) (`P.M72944 15`) with an empty list of forms ($R=0$) only to read off $0\le\log|\operatorname{discr} K|$ and $0\le\log N(T)$.

The conclusion is [`UniformZeroSumRadicalBound`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L103) $U$ (`w518217`, `P.M41196 97`), giving [`ZeroSumRadicalBound`](../Edition/P/Roth/S/SubspaceAndRadicalBoundStatements.lean#L97-L100) (`w716406`, `P.M41196 91–94`) for all $j,d,t\in\mathbb N$ with $j\ge2$ — that is, for every number field $K$ with $[K:\mathbb Q]=d$ and every $x\in K^{j+1}$ with $\sum_i x_i=0$ and `NoVanishingSubsum x`,
$h(x)\le\bigl(\binom j2+\tfrac1{t+1}\bigr)\operatorname{logRadical2}(x)+U(j,d,t)\,\Delta_K$.
Put $t'=(t+1)\bigl(\binom j2+1\bigr)$ ([line 32](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L32), `P.M72944 25`).
From $[K:\mathbb Q]>0$, $0\le\log|\operatorname{discr} K|$, $0\le\log N(T)$ and $j\ge2$, [lines 23–44](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L23-L44) (`P.M72944 16–37`) rewrite the goal using $U(j,d,t)=S(j,d,t')+2j^2$ and $\operatorname{logRadical2}(x)=R_T\ge0$, and record $\Delta_K\ge1$, $j^2\le j^2\Delta_K$ and $0\le\log j\le j$ (from $\log j\le j-1$), hence $j\log j\le j^2$.
The proof splits on $S(j,d,t')\operatorname{hh}(L)<h(x')$ ([lines 45–46](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L45-L46), `P.M72944 38`):

* *Large height* ([lines 47–79](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L47-L79), `P.M72944 39–69`): apply hypothesis 1 at $t'$, use $h(x')\le h(x)$ with $j+\tfrac1{t'+1}\ge0$, and chain with hypothesis 2 to get $(j+1)h(x)-j\log j\le\bigl(j+\tfrac1{t'+1}\bigr)h(x)+\binom j2 R_T$ ([lines 49–53](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L49-L53), `P.M72944 41–44`). Multiplying by $t'+1\ge0$, cancelling $(t'+1)\cdot\tfrac1{t'+1}=1$ and collecting $h(x)$ gives

  $$
  t'\,h(x)\le(t'+1)\binom j2 R_T+(t'+1)\,j\log j
  $$

  ([lines 57–63](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L57-L63), `P.M72944 48–53`). Because $t'\cdot\tfrac1{t+1}=\binom j2+1$, we have $(t'+1)\binom j2\le t'\bigl(\binom j2+\tfrac1{t+1}\bigr)$ ([lines 64–67](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L64-L67), `P.M72944 54–57`); and because $t'\ge1$, $(t'+1)\,j\log j\le t'(2j\log j)$ ([lines 54–56](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L54-L56) and [69](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L69), `P.M72944 45–47, 59`). Dividing by $t'>0$ leaves $h(x)\le\bigl(\binom j2+\tfrac1{t+1}\bigr)R_T+2j\log j$ ([lines 73–75](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L73-L75), `P.M72944 63–65`), and $2j\log j\le 2j^2\le 2j^2\Delta_K\le\bigl(S(j,d,t')+2j^2\bigr)\Delta_K$ finishes the branch ([lines 76–79](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L76-L79), `P.M72944 66–69`).
* *Small height* ([lines 80–86](../Edition/P/Roth/E/ExplicitKappa40Constant.lean#L80-L86), `P.M72944 70–76`): rewrite $\operatorname{hh}(L)=\Delta_K$ via hypothesis 4 in $h(x')\le S(j,d,t')\operatorname{hh}(L)$, combine with $h(x)\le h(x')+\log j$, and use $\log j\le j\le j^2\le 2j^2\Delta_K$ together with $\bigl(\binom j2+\tfrac1{t+1}\bigr)R_T\ge0$. In the large-height branch, the factor $2$ in $2j^2$ comes from $(t'+1)\,j\log j\le 2t'\,j\log j$, whereas the small-height branch uses only $\log j\le j^2$.

**Specializing to $\mathbb Q$ and unifying the exponent (`P.M22364` and `P.M12871`).**
Writing $\|a\|_\infty=\sup_i|a_i|$ (`intSupNorm a`), [`radical_estimate_of_explicit_constant`](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L18-L50) (`w658676`, `P.M22364 13–45`) takes $j,t\in\mathbb N$ with $j\ge2$ and three hypotheses: `UniformZeroSumRadicalBound A`, [`PrimitiveIntegerHeightRadicalBounds`](../Edition/P/Roth/U/UnitEquationAndIntegerRadicalReductions.lean#L31-L35) (`w430728`, `P.M43861 26–30`, asserting for primitive all-nonzero $a\colon\operatorname{Fin}(j+1)\to\mathbb Z$ that $h(a)=\log\|a\|_\infty$, $\operatorname{logRadical2}(a)\le\log\operatorname{rad}\bigl(\prod_k|a_k|\bigr)$, $1\le\operatorname{rad}\bigl(\prod_k|a_k|\bigr)$ and $|a_i|\le\|a\|_\infty$), and [`PrimitivePairAndDiscriminantFacts`](../Edition/P/Roth/U/UnitEquationAndIntegerRadicalReductions.lean#L37-L39) (`w418874`, `P.M43861 32–34`, of which only the second conjunct $\log|\operatorname{discr}\mathbb Q|=0$ is used).
Its conclusion is [`ArithmeticResults.NTermAbcBound`](../Edition/P/Consequences/N/NTermAbcApplications.lean#L20-L22) (`w729694`, `P.M05909 14–16`) at parameters $\bigl(j+1,\binom j2+\tfrac1{t+1},\exp(A(j,1,t))\bigr)$.
Given a primitive zero-sum tuple $a\in\mathbb Z^{j+1}$ satisfying [`ArithmeticResults.NoVanishingSubsum`](../Edition/P/Consequences/N/NTermAbcApplications.lean#L17-L18) (`w820413`, `P.M05909 11–12`), the proof rules out $a_k=0$ by applying the subsum condition to $\{k\}$, which is proper since $1\ne j+1$ for $j\ge2$ ([lines 22–26](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L22-L26), `P.M22364 17–21`).
It casts the sum and subsum hypothesis to $\mathbb Q$, instantiates `UniformZeroSumRadicalBound A` at $(j,1,t)$ over $\mathbb Q$ with $[\mathbb Q:\mathbb Q]=1$, and rewrites $h(a)=\log\|a\|_\infty$ and $\log|\operatorname{discr}\mathbb Q|=0$ ([lines 28–35](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L28-L35), `P.M22364 23–30`).
Multiplicativity of `Int.natAbs` and `rfl` identify `abcRadical` of $\bigl|\prod_k a_k\bigr|$ with `primeRadical` of $\prod_k|a_k|$ ([lines 36–39](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L36-L39), `P.M22364 31–34`).
Positivity of the radical (from $\ge1$) and of $\|a\|_\infty$ (from $1\le|a_i|\le\|a\|_\infty$), plus nonnegativity of $\binom j2+\tfrac1{t+1}$, then allow exponentiation:
$|a_i|\le\|a\|_\infty=\exp(\log\|a\|_\infty)\le\exp(A(j,1,t))\,\operatorname{rad}\!\left(\bigl|\prod_k a_k\bigr|\right)^{\binom j2+1/(t+1)}$ ([lines 40–50](../Edition/P/Roth/R/RadicalExponentCorollary.lean#L40-L50), `P.M22364 35–45`).

Next, [`radical_bound_of_constant_le`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L18-L34) (`w634733`, `P.M12871 13–29`) assumes `UniformZeroSumRadicalBound A` and a natural number $B$ satisfying $A(j,1,0)\le B$ for every $j\le3$ (it evaluates this only at $j\in\{2,3\}$).
The bound function $A$ from the preceding estimate is now specialized to $U$. For $r\in\{3,4\}$, the proof puts $j=r-1\in\{2,3\}$ and invokes `w658676` at $t=0$ with the proved lemmas [`dependent_int_input`](../Edition/P/Roth/P/PrimitiveTupleFinitePlaces.lean#L75-L115) (`w397538`, `P.M32891 70–110`) and [`primitive_pair_input`](../Edition/P/Roth/P/PrimitiveTwoTermRelation.lean#L16-L24) (`w358349`, `P.M23531 11–19`).
It rewrites the real exponent $\binom j2+\tfrac1{0+1}$ to the natural number $\binom j2+1$, checks $\operatorname{rad}\ge1$ since every prime is positive ([lines 29–31](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L29-L31), `P.M12871 24–26`), deduces $\binom j2+1\le\binom32+1=4$ from $j\le3$ via `Nat.choose_le_choose` ([line 32](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L32), `P.M12871 27`), and applies monotonicity of $\exp$ and $k\mapsto R^k$ for fixed $R\ge1$ to obtain `PrimitiveSumRadicalBound B`.

**Tower arithmetic and the shift to $400$ (`P.M26213` and `P.M15024`).**
The tower $T_h(y)$ is defined recursively as [`expTower`](../Edition/P/AdditionalResults/E/ExplicitAbcTowerBounds.lean#L13-L15) (`w719260`, `P.M26075 8–10`).
In `P.M26213`, [`tower_add_le_tower_add_input`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L14-L22) (`w808776`, `P.M26213 9–17`) proves $T_h(y)+c\le T_h(y+c)$ by induction on $h$ (`le_rfl` at $h=0$; at $h+1$, $c<2^c$ and $0<2^{T_h(y)}$ give $2^{T_h(y)}+c\le 2^{T_h(y)}\cdot 2^c=2^{T_h(y)+c}$, closed by monotonicity of $2^{(\cdot)}$ and the induction hypothesis).
From it follow [`tower_mono10`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L24-L26) (`w834081`, `P.M26213 19–21`, $y\le y'\implies T_h(y)\le T_h(y')$) and [`le_tower`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L28-L29) (`w742445`, `P.M26213 23–24`, $y\le T_h(y)$, via `tower_add_le_tower_add_input h 0 y`).
The predicate [`ImportedBelow`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L31) (`w098372`, `P.M26213 26`) means

$$
\operatorname{ImportedBelow}\ h\ y\ c\ a \;\iff\; a \le 2^{2^{T_h(y+c)}}.
$$

Its combinators [`ImportedBelow.mul`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L48-L50) (`w098372.mul`, `P.M26213 43–45`) and [`ImportedBelow.add`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L51-L55) (`w098372.add`, `P.M26213 46–50`) take shifts $c,c'$ to $\max(c,c')+2$, while [`ImportedBelow.mono`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L35-L36) (`w098372.mono`, `P.M26213 30–31`) widens $c$.
The helpers [`ImportedBelow.absorb_shift`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L61) (`w098372.w340776`, `P.M26213 56`) and [`ImportedBelow.restore_shift`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L62-L63) (`w098372.w505967`, `P.M26213 57–58`) pass from `(h, y, c, a)` to `(h, y + c, 0, a)` and from `(h, y + c, c', a)` to `(h, y, c + c', a)`, respectively.

Given $20\le y$, $j\le y$ and $d\le y$, [`default_kappa40_zero_below`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L327-L336) (`w645837`, `P.M15024 322–331`) bounds $U(j,d,0)$ as `ImportedBelow 4 y 400`, where $S$ is the default proximity constant `importedKappa39 ...`.
It places $0$ and $1$ in `ImportedBelow 0 y 0` via [`tower_bound_of_le_two_pow_twenty`](../Edition/P/Arithmetic/E/ExplicitTowerBoundsForAbcConstants.lean#L40-L41) (`w049637`, `P.M26213 35–36`) and $\binom j2$ in `ImportedBelow 0 y 0` via [`below_of_le_two_pow`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L53) (`w790401`, `P.M15024 48`) using $\binom j2\le 2^j\le 2^y$.
Combining $(0+1)\bigl(\binom j2+1\bigr)$ with two `add`s and one `mul` gives shift $\max(2,2)+2=4$, widened by `mono` to `ImportedBelow 0 y 10` ([lines 331–333](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L331-L333), `P.M15024 326–328`).
Absorbing `10` into `y`, applying [`default_kappa39_below`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L299-L325) (`w407082`, `P.M15024 294–320`) at base $y+10$ (which returns `ImportedBelow 4 (y + 10) 380`), and restoring the shift gives `ImportedBelow 4 y (10 + 380)` ([line 334](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L334), `P.M15024 329`).
Finally, $2\cdot j\cdot j$ lies in `ImportedBelow 4 y 4` (using `2 ≤ 2^20` and [`below_of_le_base`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L55-L56), `w719995`, `P.M15024 50–51`, for $j\le y$), and adding it to the $S$-term $S\bigl(j,d,(0+1)(\binom j2+1)\bigr)$ yields shift $\max(10+380,4)+2=392$, widened to $400$ by `mono` ([lines 335–336](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L335-L336), `P.M15024 330–331`; the intermediate shift checks $4\le10$ and $392\le400$ are discharged inline by `decide` rather than named in the source).

**Strict clearance and final assembly (`P.M12871`).**
For $u,v\in\mathbb N$ with $2\le u$ and $u+1\le v$, [`double_exp_dominates_threshold`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L36-L42) (`w389733`, `P.M12871 31–37`) establishes four inequalities:
$2^2\le 2^u$, $2^{u+1}\le 2^v$, $2^4\le 2^{2^u}$, and $2^{2^u+2}\le 2^{2^v}$ (using $2^u+2\le 2^u+2^u=2^{u+1}\le 2^v$ since $2^u\ge4$).
Rewriting $2^{2^u+2}=4\cdot 2^{2^u}$ via `pow_add`, `omega` yields $24+2\cdot 2^{2^u}<2^{2^v}$ because $2^{2^u}\ge16$ implies $24<2\cdot 2^{2^u}$.
To bridge `Function.iterate` in [`OddPowerInjectionFromTower`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L15-L16) (`w920831`, `P.M12871 10–11`) with `expTower`, [`iterate_two_pow_eq_tower`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L44-L47) (`w168711`, `P.M12871 39–42`) proves $(x\mapsto 2^x)^{[h]}(z)=T_h(z)$ by induction on $h$.

[`tower_rat_injective_of_le`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L49-L55) (`w711713`, `P.M12871 44–50`) takes any $z\ge421$, writes $z=y+400+1$ with $y=z-401\ge20$, and sets $A=2^{2^{T_4(y+400)}}$ in `rat_injective_of_radical_bound` (`w462419`).
It supplies `PrimitiveSumRadicalBound A` via `radical_bound_of_constant_le` (`w634733`), feeding `uniform_zero_sum_radical_bound_of_proximity` (`w972596`) the five proved theorems [`default_kappa39_valid`](../Edition/P/Roth/E/ExplicitSubspaceTowerBound.lean#L20-L25) (`w582772`, `P.M15024 15–20`), [`zero_sum_frame_proximity_bound`](../Edition/P/Roth/Z/ZeroSumLocalFormSelection.lean#L75-L270) (`w797762`, `P.M23597 69–264`), [`zero_sum_tail_height_bounds`](../Edition/P/Roth/Z/ZeroSumTailHeightComparison.lean#L67-L152) (`w021305`, `P.M45540 62–146`), [`sum_coordinate_forms_discriminant_identity`](../Edition/P/Roth/C/CoordinateSumFormHeightFormula.lean#L46-L52) (`w650896`, `P.M02406 40–46`) and [`list_height_and_log_bounds`](../Edition/P/Roth/H/HeightsAfterPrependingOne.lean#L110-L121) (`w645750`, `P.M50041 103–114`), and discharging $U(j,1,0)\le A$ for every $j\le3$ from `default_kappa40_zero_below` using $20\le y$, $j\le3\le y$ and $1\le y$.
Given an odd $n$ with $(x\mapsto 2^x)^{[6]}(y+400+1)\le n$, it rewrites the left-hand side to $2^{2^{T_4(y+400+1)}}$ using `iterate_two_pow_eq_tower` and two unfoldings of `expTower`, then applies `double_exp_dominates_threshold` at $u=T_4(y+400)$ and $v=T_4(y+400+1)$ — with $2\le y+400\le u$ by `le_tower` and $u+1\le v$ by `tower_add_le_tower_add_input` at $c=1$ — to conclude the strict inequality $24+2A<n$.
Finally, [`injectiveFromProof`](../Edition/P/Arithmetic/S/SixfoldTowerRationalInjection.lean#L57) (`w884596`, `P.M12871 52`) specializes $z=421$ (so $y=20$ and $A=T_6(420)$) with `le_rfl`.

## Compare the other rational statement

The [rational part of the conjecture](../EntryPoints/project-05/FueterPolyaConjectureB.lean#L272-L297) uses a different choice, $A=U(2,1,0)+U(3,1,0)$ with its own choice of the function $U$, and states $n>24+2A$.
The explicit theorem bounds the individual constants directly and uses a common majorant.
Its conclusion concerns injectivity alone. The impossibility of a polynomial bijection $\mathbb Q^2\to\mathbb Q$ is a separate assertion in the other project.

To inspect the numerical contradiction, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-03 P.M15143
python3 scripts/inventory.py --read . project-03 P.M15143 | cat -n | sed -n '171,203p'
```
