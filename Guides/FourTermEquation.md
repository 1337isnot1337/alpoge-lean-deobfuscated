# A four-term height bound, including one zero coordinate

The [entry point](../EntryPoints/project-12/FourTermEquationA.lean#L20-L26) proves `FourTermEquation.Bound`.
Its most instructive step is a change of variables. A bound for **four nonzero terms**
can control a solution with just **three nonzero terms**. It costs one increment in
an argument of the Ackermann function.

## What is bounded

Take any number field $F$ of degree $d$ and discriminant $\Delta$.
Take a natural number $N\ge 7$ with $N\ne 8$, and two tuples $c,x\in F^4$.
Set $s_i=c_i x_i^N$. The hypotheses are

* every $c_i$ is nonzero,
* $\sum_i s_i=0$,
* $s_i+s_j\ne 0$ for every pair of distinct indices.

Let $S$ be the finite primes where **some** coefficient has multiplicative
valuation different from $1$. A zero or a pole of any coefficient contributes.
Write $W(S)=\sum_{v\in S}\log \mathrm{N}\mathfrak p_v$. Each prime contributes
once, regardless of order or how many coefficients it affects.
With $h$ the source's projective tuple `logHeight` and $A(m)=\mathrm{ack}(13,m)$,
the conclusion is

$$
N h(x)\le h(c^{-1})+A(28)W(S)+A(d+29)(1+\log|\Delta|).
$$

The reciprocal is coordinatewise. There is no division by $d$ in this statement.
See [`Statements.FourTermEquation 14–15`](../Edition/Statements/FourTermEquation.lean#L14-L15), [`Statements.FourTermEquation 22–27`](../Edition/Statements/FourTermEquation.lean#L22-L27) and
[`Statements.FourTermEquation 31–35`](../Edition/Statements/FourTermEquation.lean#L31-L35). The wrapper [`Statements.FourTermEquationProvedA 10–16`](../Edition/Statements/FourTermEquationProvedA.lean#L15-L21)
uses definitional equality for the count, bound and hypotheses. The call
[`P.M20912 35`](../Edition/P/Arithmetic/P/PlaneOcticMainAssembly.lean#L41) (`w646867`, `offLinesProof`) applies `w502001` to `v211985`. Their types in [`P.M85440 11–12`](../Edition/P/Arithmetic/P/PlaneOcticReductionStatements.lean#L16-L17)
(`v810778`, `FourNonzeroTermsHeightBound`) and [`P.M85440 38`](../Edition/P/Arithmetic/P/PlaneOcticReductionStatements.lean#L43) (`w863832`, `OffLinesFromFourNonzeroTerms`) expose the stronger hypothesis and the change from $28$ to $29$.

Throughout this guide, inline `P.Mxxxxx a–b` citations record inclusive line numbers in the original `project-12` archive, while clickable links jump to the corresponding lines in the reading edition (shifted downward by each module's opening comment header (when present), plus wrapped continuation lines in a few files).

## The nonzero case and the missing exponent

First suppose every $s_i$ is nonzero (`v774258`, [`NondegenerateZeroSum`](../Edition/P/Arithmetic/F/FourTermPowerFinitenessConjectures.lean#L27-L28), `P.M68112 21–22`).
At a prime $v$ choose $k$ maximizing the multiplicative valuation of $s_k$.
In ordinary additive notation define

$$
m_j=\mathrm{ord}_v(s_j/s_k)\ge 0.
$$

For $v\notin S$ we have $m_j=N\,\mathrm{ord}_v(x_j/x_k)$.
So every $m_j$ is either zero or at least seven, and $m_j=8$ would force $N=8$.
This is `v455516` ([`ratio_const_of_sq_eq`](../Edition/P/Arithmetic/T/TwistedPowerFinitenessReduction.lean#L19-L29), `P.M06116 13–23`, delegating to `w413764`, [`discrete_power_gap_and_exp_neg_eight`](../Edition/P/Arithmetic/N/NumberFieldPowerValuationReduction.lean#L17-L39), `P.M70134 12–34`). Lean writes the value at order eight as `WithZero.exp (-8 : ℤ)`.

Why are **both** tests useful? The proved dichotomy `w230105` ([`height_bound_number_field`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L78-L81), `P.M84640 72–75`, wrapping `w964264`, [`ack_bound_holds`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L72-L74), `P.M84640 66–68`) — stated as `w487288` ([`PrimitiveSumRadicalBound`](../Edition/P/Arithmetic/P/PlaneOcticReductionStatements.lean#L12-L14), `P.M85440 7–9`) and re-exported at [`P.M71664 7`](../Edition/P/Arithmetic/B/BranchConfigurationInputs.lean#L13) (`w982453`) — gives two branches.

1. The ordinary bound for $h(s)$ charges primes with some $1\le m_j\le 6$, i.e.
   `WithZero.exp (-7 : ℤ) < v(s_j / s_k) < 1` (`w611714`,
   [`smallOrderCount`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L39-L41), `P.M03121 34–36`).
   They are all in $S$, so their weight is at most $W(S)$.
2. On the exceptional locus the four terms, after permutation and passage to
   an algebraic closure, satisfy `w619517`
   ([`OctavicParametrization`](../Edition/P/Arithmetic/L/LocalRealizabilityConditions.lean#L103-L105), `P.M19956 97–99`):
   write $u=\iota\circ s$ for the embedded tuple. There are $\sigma\in S_4$ and $\alpha,a,b,c_0,e$ with $\alpha^4=2$,
   $a^8=u(\sigma(0))$, $b^8=u(\sigma(1))$, $c_0^8=-u(\sigma(2))$, $e^8=-u(\sigma(3))$,
   $a^2+b^2=\alpha c_0e$ and $c_0^2+e^2=\alpha ab$ (so the permuted tuple is
   $(a^8,b^8,-c_0^8,-e^8)$; `w545194`,
   [`sum_eq_zero_of_special_form`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L39-L48), `P.M84640 33–42`,
   checks that every such tuple automatically sums to zero). The estimate `w443447`
   ([`logHeight_le_of_avoiding_eighth_power`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L187-L191), `P.M02276 181–185`)
   needs one fixed index $i$ such that $m_i\ne8$ at every prime outside $S$.
   The calculation above works for every index, so the proof takes $i=0$.

The next four subsections trace `P.M02276` together with the helpers it calls in `P.M38354` and `P.M03121`. Write $h_1(z)$ for `logHeight₁ z` (and $h_1^M$ when working over a number field $M$ of degree $d_M=[M:\mathbb Q]$), $\mathrm{ht}(z)=h_1(z)/d$ ([`ht`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L21), `P.M03121 16`), and $W(P)$ for `primeLogNormSum P` (`v655071`, [`P.M03121 17–18`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L22-L23)). In Lean's `WithZero (Multiplicative ℤ)` convention, write $v(z)$ for `v.valuation F z`; for $z\ne0$, $v(z)=\exp(-\mathrm{ord}_v(z))$, so $v(z)<1$ marks a zero and $1<v(z)$ marks a pole.

### Parametrizing the exceptional eighth-power locus

For any commutative ring $R$ and $X,Y\in R$, `P.M38354` defines the quartic-type tuple (`w582710`, [`exceptionalTuple`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L18-L19), `P.M38354 12–13`), curve relation (`w915440`, [`product_le_sections`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L21), `P.M38354 15` — an equality, despite its current reading-edition name) and exceptional polynomial ([`Lw`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L23), `P.M38354 17`):

$$
\begin{aligned}
T(X,Y)&=\bigl(2X^4Y^2,\;2Y^2,\;-Y^4(X+1)^4,\;-(X+1)^4\bigr),\\
(X+1)^2(Y+1)^2&=2XY,\\
\mathrm{Lw}(W)&=(W^2+2)(W^2-4W+8)(2W^2-2W+1).
\end{aligned}
$$

It also defines `w888211` ([`AvoidsOrderEight`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L25-L26), `P.M38354 19–20`) for a prime set $S$ and $t\in F^4$ by requiring $v(t_0)\ne\exp(-8)\sup_j v(t_j)$ for every $v\notin S$.

Given a characteristic-zero field $K$ and a tuple $u\in K^4$ with $u_j\ne0$ for all $j$ satisfying `OctavicParametrization u`, `w589633` ([`exists_exceptional_parametrization`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L39-L78), `P.M38354 33–72`) notes that $a,b,c_0,e$ are all nonzero and sets

$$
X=(a/b)^2,\qquad Y=(c_0/e)^2,\qquad \lambda=\frac{b^8}{2Y^2},
$$

all nonzero (using $2\ne0$ in characteristic zero). Multiplying the two quadratic relations and squaring gives $(a^2+b^2)^2(c_0^2+e^2)^2=2a^2b^2c_0^2e^2$ (`w953553`, [`P.M38354 27–31`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L33-L37)), which implies $(X+1)^2(Y+1)^2=2XY$. Together with $(a^2+b^2)^4=2c_0^4e^4$ (`w614532`, [`P.M38354 22–25`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L28-L31)), this yields $u(\sigma(j))=\lambda\,T(X,Y)_j$ for all $j\in\{0,1,2,3\}$.

The opening section of `P.M02276` records elementary `logHeight₁` bounds over an arbitrary number field $M$ (replacing $\log 2$ by $1$ via `Real.log_two_lt_d9` and `totalWeight M = d_M`):

* `v473267` ([`logHeight_add_le_finrank`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L17-L20), `P.M02276 11–14`): $h_1(x+y)\le h_1(x)+h_1(y)+d_M$.
* `w495199` / `w353605` ([`logHeight_natCast_le3`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L22-L25), `P.M02276 16–19`, and [`logHeight_ofNat_le`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L27), `P.M02276 21`): $h_1(n)\le n\,d_M$ for $n\in\mathbb N$ by induction.
* `w072318` ([`logHeight_le_of_quadratic`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L29-L33), `P.M02276 23–27`): if $x^2=\alpha_1 x-\beta_1$ in $M$, then $h_1(x)\le h_1(\alpha_1)+h_1(\beta_1)+d_M$, from $2h_1(x)=h_1(x^2)\le h_1(\alpha_1)+h_1(x)+h_1(\beta_1)+d_M$.
* `w019388` ([`logHeight_le_sum_coords`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L35-L41), `P.M02276 29–35`): $h(t)\le\sum_{j=0}^3 h_1(t_j)$, factoring $t$ as the coordinatewise product of the four tuples placing $t_j$ at slot $j$ and $1$ elsewhere.
* `w918537` ([`logHeight_quartic_family_le`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L43-L55), `P.M02276 37–49`): for every $j\in\{0,1,2,3\}$, $h_1(T(x,y)_j)\le 4(h_1(x)+h_1(y))+4d_M$ (using $h_1(2)\le 2d_M$ and $h_1(x)\ge0$, $h_1(y)\ge0$; the third entry $-y^4(x+1)^4$ attains the full coefficient).
* `w438168` ([`logHeight_pair_bounds`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L57-L72), `P.M02276 51–66`): assuming $x\ne0$, $y\ne0$ and $(x+1)^2(y+1)^2=2xy$, note $x+1\ne0$ (else $2xy=0$) and put $w=2x/(x+1)^2$. Then $y^2=(w-2)y-1$ and $x^2=(2w^{-1}-2)x-1$; applying `w072318` gives $h_1(y)\le h_1(w)+4d_M$ and $h_1(x)\le h_1(w)+6d_M$, while $h_1(w)\le h_1(2)+h_1(x)+2h_1(x+1)\le 3h_1(x)+4d_M$. Hence

$$
h_1(y)\le 3h_1(x)+8d_M,\qquad h_1(x)+h_1(y)\le 2h_1(w)+10d_M.
$$

### Degenerate parameters and descent to $F$

Theorem `w443447` ([`logHeight_le_of_avoiding_eighth_power`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L187-L247), `P.M02276 181–241`) takes a finite prime set $S$, a function $\mathcal A:\mathbb N^4\to\mathbb N$ (named `A` in Lean, distinct from the one-variable shorthand $A(m)=\mathrm{ack}(13,m)$ above) satisfying `w295008` (`LinearDiscriminantPolynomialBound`, stated in the next subsection), a tuple $s\in F^4$ with $s_j\ne0$ for all $j$, an index $i\in\{0,1,2,3\}$, the hypothesis that `OctavicParametrization` holds for $\iota\circ s$ (where $\iota:F\to\overline F$ embeds $F$ into `AlgebraicClosure F`), and $v(s_i)\ne\exp(-8)\sup_j v(s_j)$ for all $v\notin S$. It proves

$$
h(s)\le 512\,W(S)+d\bigl(84^2\,\mathcal A(3,3,d,8)+84^3\bigr)\bigl(1+\log|\Delta|\bigr).
$$

At `P.M02276 192` ([line 198](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L198)), `w589633` produces $\sigma,X,Y,\lambda$ over $\overline F$ with $X,Y,\lambda\ne0$, $(X+1)^2(Y+1)^2=2XY$ and $\iota(s(\sigma(j)))=\lambda\,T(X,Y)_j$. Set $W=2X/(X+1)^2$.

**Degenerate branch (`P.M02276 193–215`, [lines 199–221](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L199-L221)).** Suppose $\mathrm{Lw}(W)=0$, $X^8=1$ or $Y^8=1$. Since $X$ and $Y$ are integral over $F$, the intermediate field $M=F(X,Y)\subseteq\overline F$ is finite over $F$, hence a number field. Lemma `w020287` ([`logHeight_sum_bounded_of_degenerate`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L74-L90), `P.M02276 68–84`) bounds $h_1^M(X)+h_1^M(Y)\le 36d_M$ across all five cases:

| Case | Equation or zero height | Bound on $h_1^M(W)$ | Resulting bound on $h_1^M(X)+h_1^M(Y)$ |
| --- | --- | --- | --- |
| $W^2+2=0$ | $W^2=0\cdot W-2$ | $\le 3d_M$ | $\le 16d_M$ |
| $W^2-4W+8=0$ | $W^2=4W-8$ | $\le(4+8+1)d_M=13d_M$ | $\le 36d_M$ |
| $2W^2-2W+1=0$ | $W^2=1\cdot W-2^{-1}$ | $\le 3d_M$ | $\le 16d_M$ |
| $X^8=1$ | $h_1^M(X)=0$ | — | $\le 8d_M$ (via `w438168`) |
| $Y^8=1$ | $h_1^M(Y)=0$ | — | $\le 8d_M$ (swap via `w745372`, [`P.M38354 309–311`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L315-L317)) |

Applying `w918537` gives $h_1^M(T(X,Y)_j)\le 4\cdot 36d_M+4d_M=148d_M$ for each $j$. For $u_j=s(\sigma(0))^{-1}s(\sigma(j))\in F$, cancel the nonzero scalar $\lambda$ in the algebraic closure. Injectivity then identifies the image of $u_j$ in $M$ with $T(X,Y)_0^{-1}T(X,Y)_j$, so $h_1^M(T(X,Y)_0^{-1}T(X,Y)_j)\le 296d_M$ (using inversion invariance of $h_1^M$). By `w422680` ([`height_invariant_under_embedding`](../Edition/P/Arithmetic/N/NumberFieldHeightAndCurveTransfers.lean#L19), `P.M57434 13`, proving `w583472` of [`P.M03121 27–28`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L32-L33)), $\mathrm{ht}$ is preserved under $F\hookrightarrow M$, so $h_1^F(u_j)\le 296d$. Scaling and permutation invariance of $h$ together with `w019388` give $h(s)=h(u)\le 4\cdot 296d=1184d$ (as arithmetic, $1184\le 84^3=592704$, and $W(S),\,\mathcal A(3,3,d,8),\,\log|\Delta|\ge0$).

See the line-anchored passage translation below for the five-case proof read in full.

### Line-anchored passage translation: the five degenerate cases

<!-- passage-translation:start -->
Lemma `w020287` at `P.M02276:68–84` (project-12) is the five-case bound
tabulated above: if `Lw W = 0` or `X^8 = 1` or `Y^8 = 1` (with `W = 2X/(X+1)^2`),
then `h₁ X + h₁ Y ≤ 36 d_M`. The proof is short enough to read completely.
The setup (`a0`, `u`, `a1`, `a2` at lines 69–72) defines the two inputs every
case consumes. Lemma `w438168` applied to `(hx, hy, g)` returns `a1, a2`: a
bound involving `h₁ W` and a bound `h₁ X + h₁ Y ≤ 2 * h₁ W + 8 d_M + const`-shaped
inequality in the guide's table (used here only through its two components,
named `a1, a2`, with `w438168` itself a black box). Lemma `u` (line 69) says
`z^8 = 1 → h₁ z = 0` by `congrArg logHeight₁` and `logHeight₁_pow`. Every
citation `P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated
module in project-12, recoverable byte-for-byte (SHA-256 checked against the
source inventory) with `python3 scripts/edition.py --restore project-12
P.Mxxxxx`. No Lean build is claimed here. The verification is source-level.
Renamed counterparts live in the reading edition and are cited as
`Edition/...lean:a–b`.

#### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w020287` | `P.M02276:68–84` | `theorem w020287 (hx : x ≠ 0) (hy : y ≠ 0) (g : w915440 x y) (h : Lw (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) : logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M` | reading name `logHeight_sum_bounded_of_degenerate` |
| `w438168` | `P.M02276:72` | `obtain ⟨a1, a2⟩ := w438168 hx hy g` | the two height bounds for `X, Y` in terms of `h₁ W`, consumed as `a1, a2` |
| `w072318` | `P.M02276:77, 79, 81` | `w072318 (x := w) (a b) (proof that w satisfies the quadratic)` | quadratic height bound: `h₁ w ≤ ra h₁` shaped lemma, black box here |
| `w915440` | `P.M02276:68` | hypothesis `(g : w915440 x y)` | the curve relation `(x+1)^2 (y+1)^2 = 2xy` package |

#### The three `W` cases (`P.M02276:74–82`)

The first disjunct is destructured by generalizing `W` to a fresh variable
`w` (line 74) and unfolding `Lw` with `mul_eq_zero` (line 75) into three
factors. Case one: `w = 0` after the factor split, feed
`w072318 (a := 0) (b := 2)` with the equation proved by `linear_combination h`
(line 77). `logHeight₁_zero` rewrites the resulting bound to `h₁ w ≤ 3 d_M`,
and `linarith` closes against `a1, a2` giving `≤ 16 d_M` in the guide's
table. Case two: `w^2 = 4w − 8` in the guide's normalization. `w072318` with
`(a := 4) (b := 8)` (line 79) gives `h₁ w ≤ (4 + 8 + 1) d_M = 13 d_M`, using
also `w353605` at `4` and `8` for the constant heights. `linarith` against
`a1, a2` gives the table's worst case `36 d_M`. Case three: `w^2 = w − 2⁻¹`.
`w072318` with `(a := 1) (b := 2⁻¹)` (line 81), `logHeight₁_one` and
`logHeight₁_inv` for the constant `2⁻¹`, again `linarith` to `16 d_M`.

#### The two eighth-power cases (`P.M02276:83–84`)

`x^8 = 1`: `u x h` gives `h₁ x = 0` (line 83), and `linarith [u x h]` against
`a1, a2` closes at `8 d_M` per the guide's table (via `w438168`'s component).
`y^8 = 1`: line 84 applies `u y h` for `h₁ y = 0` and, for the symmetric
bound, `w438168` with arguments swapped through `w745372 x y g`, the symmetry
lemma for the curve relation. The `.1` component is then the needed bound.
This is the guide's `swap via w745372` row.

#### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- `w438168` (the two component bounds `a1, a2`) and its symmetric form via
  `w745372`. Only the destructuring at `P.M02276:72` and `:84` is read.
- `w072318` (quadratic height bound) and `w353605` (constant height bounds),
  at `P.M02276:77–81`.
- The predicate `Lw` and package `w915440`. The unfolding at line 75
  (`simp only [Lw, mul_eq_zero]`) shows three factors, read here only through
  the three cases it produces.
<!-- passage-translation:end -->

**Descent and reindexing (`P.M02276 216–225`, [lines 222–231](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L222-L231)).** Otherwise $\mathrm{Lw}(W)\ne0$, $X^8\ne1$ and $Y^8\ne1$. Every $t_j=\lambda\,T(X,Y)_j=\iota(s(\sigma(j)))$ lies in $\mathrm{range}\,\iota$.

1. **Descending $W$.** Lemma `w855911` ([`parameter_in_range_or_lw_zero`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L121-L143), `P.M38354 115–137`) notes $X+1\ne0$ and uses the two identities `w176884` ([`P.M38354 84–91`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L90-L97)) and `w204399` ([`P.M38354 93–102`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L99-L108)) to show that both $r=W^4=4t_0t_1/(t_2t_3)$ and $q=2W^3-5W^2+4W=\bigl(r+4-(t_0+t_1)^2/(t_2t_3)\bigr)/4$ (called `c` in Lean) lie in $\mathrm{range}\,\iota$. Then `w204871` ([`recover_parameter_from_powers`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L110-L119), `P.M38354 104–113`) writes

   $$
   W=-\frac{5q^2-4qr-16q-45r}{2q^2-40q+34r+64},
   $$

   whose denominator equals $4\,\mathrm{Lw}(W)\ne0$ in characteristic zero. Since $\mathrm{Lw}(W)\ne0$, $W=\iota(w_0)$ for some $w_0\in F$.
2. **Descending $X$ and $Y$.** Lemma `w941812` ([`parameters_descend_or_eighth_roots`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L166-L202), `P.M38354 160–196`) observes $X+X^{-1}=\iota(2/w_0-2)$ and $X^4=t_0/t_1$, as well as $Y+Y^{-1}=\iota(w_0-2)$ (from $(X+1)^2(Y+1)^2=2XY$) and $Y^4=t_2/t_3$. Its helper `w759405` ([`mem_range_or_pow_eight_eq_one`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L145-L164), `P.M38354 139–158`) uses the identity $Z^4=\bigl(\iota(a_0)^3-2\iota(a_0)\bigr)Z-\iota(a_0)^2+1$ for $Z\ne0$ with $Z+Z^{-1}=\iota(a_0)$ and $Z^4=\iota(b_0)$: if $\iota(a_0)^3-2\iota(a_0)\ne0$, solving gives $Z=\iota\bigl((b_0+a_0^2-1)/(a_0^3-2a_0)\bigr)$; otherwise $Z^8=1$. Because $X^8\ne1$ and $Y^8\ne1$, both lift to elements of $F$.
3. **Recovering the scalar and moving $i$ to slot $0$.** Lemma `w438109` ([`descend_and_reindex_tuple`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L346-L386), `P.M38354 340–380`) uses injectivity of $\iota$ to pull back the curve equation and the nonzero scalar $\mu_0=s(\sigma(3))/T(x,y)_3\in F$ (since $T(x,y)_3=-(x+1)^4\ne0$). It then invokes `w844718` ([`reparametrize_with_first_index`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L319-L344), `P.M38354 313–338`), branching on $\sigma^{-1}(i)\in\{0,1,2,3\}$: keeping $(\sigma,\mu_0,x,y)$ at $0$, applying $(0\;1)$ — sending $(x,y)\mapsto(x^{-1},y)$ with scalar factor $x^4$ (`w421788`, [`P.M38354 288–291`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L294-L297); `w297564`, [`P.M38354 293–298`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L299-L304)) — at $1$, applying $(0\;2)(1\;3)$ — sending $(x,y)\mapsto(y,x)$ with scalar factor $-(x+1)^4/(2x^2)$ (`w728400`, [`P.M38354 300–307`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L306-L313)) — at $2$, and composing $(0\;2)(1\;3)(0\;1)$ at $3$. This returns $\pi\in S_4$ with $\pi(0)=i$ and nonzero $\mu,x,y\in F$ (reusing the names `c, x, y` in Lean) satisfying $(x+1)^2(y+1)^2=2xy$ and $s(\pi(j))=\mu\,T(x,y)_j$. Scaling and permutation invariance plus `w019388` give $h(s)=h(T(x,y))\le\sum_{j=0}^3 h_1(T(x,y)_j)$.

### Prime count and the degree-3 separable estimate

For $x\in F$ define the weighted prime set

$$
W_f(x)=W\bigl(\{v : 1<v(x)\;\lor\;v\bigl(x(2x^2+3x+2)\bigr)<1\}\bigr).
$$

Lemma `w046142` ([`place_count_le_of_aux_bound`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L96-L185), `P.M02276 90–179`) assumes $S$ is finite, $x,y\in F$ are nonzero with $(x+1)^2(y+1)^2=2xy$, $2x^2+3x+2\ne0$, and `AvoidsOrderEight S (T(x, y))`, and proves

$$
W_f(x)\le \frac{7}{4}h_1(x)+W(S)+18d.
$$

First (`P.M02276 93–99`, [lines 99–105](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L99-L105)), completing the square $2x^2+3x+2=\bigl((4x+3)^2+7\bigr)\cdot 8^{-1}$ yields

$$
h_1(2x^2+3x+2)\le 2(4d+h_1(x)+3d+d)+d+7d+8d=2h_1(x)+32d.
$$

Next, every prime counted in $W_f(x)$ falls into $S_2\cup Z\cup P_\infty\cup Z_g$, where $S_2=\{v : v\in S\lor v(2)\ne 1\}$ (`A` in Lean), and off $S_2$ (so $v\notin S$ and $v(2)=1$) the three sets are $Z$ ($v(x)<1$), $P_\infty$ ($1<v(x)$, Lean's `Pl`) and $Z_g$ ($v(2x^2+3x+2)<1$, Lean's `w985113` / `zeroSet`), at `P.M02276 109–119` ([lines 115–125](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L115-L125)). For primes with $v(2)=1$ (hence $v(3)=v(1+2)\le 1$), `w372073` ([`curve_valuation_parity_and_order`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L422-L532), `P.M38354 416–526`) rests on the curve identity `w119191` ([`neg_cubic_eq_square`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L410-L416), `P.M38354 404–410`):

$$
-x(2x^2+3x+2)=\left(\frac{(x+1)^2(y^2-1)}{2y}\right)^2.
$$

Writing $k_x,k_g,k_s\in\mathbb Z$ for the exponents in $v(x)=\exp(k_x)$, $v(2x^2+3x+2)=\exp(k_g)$ and the right-hand base (all nonzero), this forces $k_x+k_g=2k_s$:

* If $k_x<0$ ($Z$), then $v(2x^2+3x)<1=v(2)$, so $k_g=0$ and $k_x=2k_s=-2m$ for some integer $m>0$. Moreover $v(x+1)=1$, and $(x+1)^2(y+1)^2=2xy$ forces $v(y)=1$ (a negative exponent $k_y$ would compare $0$ with $k_x+k_y<0$; a positive $k_y$ would compare $2k_y$ with $k_x+k_y<k_y$). Thus $T(x,y)$ has exponents $4k_x=-8m,0,0,0$, so $\sup_j v(T(x,y)_j)=1$ and $v(T(x,y)_0)=\exp(-8m)\sup_j v(T(x,y)_j)$. Because $v\notin S$, `AvoidsOrderEight` rules out $m=1$ (`P.M02276 125–128`, [lines 131–134](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L131-L134)), giving $m\ge 2$ and $v(x)\le\exp(-4)$.
* If $k_x>0$ ($P_\infty$), then $v(3x+2)<v(2x^2)=\exp(2k_x)$, so $k_g=2k_x$ and $3k_x=2k_s$; thus $k_x=2m$ for some $m>0$, giving $v(x^{-1})\le\exp(-2)$.
* If $k_g<0$ ($Z_g$), the two preceding clauses rule out $k_x<0$ and $k_x>0$, leaving $k_x=0$ and $k_g=2k_s=-2m$ for some $m>0$, giving $v(2x^2+3x+2)\le\exp(-2)$.

Helper `w518561` ([`mul_count_le_log_height`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L568-L620), `P.M38354 562–614`) shows that if $z\ne0$ and $v(z)\le\exp(-k)$ ($k\in\mathbb N$) for all $v$ satisfying $P(v)$, then $k\,W(P)\le h_1(z^{-1})=h_1(z)$. Applying it to $\{v : v(2)\ne 1\}$ (since $v(2)\le 1$ and $v(2)\ne 1$ give $v(2)\le\exp(-1)$ by discreteness) and to $Z,P_\infty,Z_g$ (`P.M02276 102–106, 145–179`, [lines 108–112](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L108-L112) and [151–185](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L151-L185)), and checking finiteness, yields:

| Set | Bound fed to `w518561` | Resulting weight bound |
| --- | --- | --- |
| $S_2=S\cup\{v(2)\ne1\}$ | $v(2)\le\exp(-1)$ on $v(2)\ne1$ | $W(S_2)\le W(S)+h_1(2)\le W(S)+2d$ |
| $Z$ ($v\notin S_2$, $v(x)<1$) | $v(x)\le\exp(-4)$ | $W(Z)\le\tfrac{1}{4}h_1(x)$ |
| $P_\infty$ ($v\notin S_2$, $1<v(x)$) | $v(x^{-1})\le\exp(-2)$ | $W(P_\infty)\le\tfrac{1}{2}h_1(x^{-1})=\tfrac{1}{2}h_1(x)$ |
| $Z_g$ ($v\notin S_2$, $v(2x^2+3x+2)<1$) | $v(2x^2+3x+2)\le\exp(-2)$ | $W(Z_g)\le\tfrac{1}{2}h_1(2x^2+3x+2)\le h_1(x)+16d$ |

Adding the four rows gives $\bigl(\tfrac{1}{4}+\tfrac{1}{2}+1\bigr)h_1(x)+W(S)+(2+16)d=\tfrac{7}{4}h_1(x)+W(S)+18d$ (by monotonicity `w011796`, [`P.M38354 628–643`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L634-L649), and union subadditivity `w204121`, [`P.M38354 645–655`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L651-L661)).

Returning to `w443447` (`P.M02276 226–240`, [lines 232–246](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L232-L246)), write $K_F=\mathcal A(3,3,d,8)\bigl(1+\log|\Delta|\bigr)$. Lean proves

$$
h_1(x)\le 8\bigl(W(S)+18d+d\,K_F\bigr)
$$

by splitting on whether $2x^2+3x+2=0$:

* **If $2x^2+3x+2=0$** (`P.M02276 228–233`, [lines 234–239](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L234-L239)): rewrite as $x^2=-(3\cdot 2^{-1})x-1$. Lemma `w072318` gives $h_1(x)\le h_1(3)+h_1(2)+d\le 6d\le 144d=8\cdot 18d$ (with $W(S),d\,K_F\ge0$).
* **If $2x^2+3x+2\ne0$** (`P.M02276 234–240`, [lines 240–246](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L240-L246)): lemma `w216033` ([`avoids_order_eight_of_scaled_perm`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L388-L408), `P.M38354 382–402`) transfers the order-eight avoidance from $s_i$ to $T(x,y)_0$ using $\pi(0)=i$ and $\mu\ne0$, so `w046142` gives $W_f(x)\le\tfrac{7}{4}h_1(x)+W(S)+18d$. In the opposite direction, `w295008` ([`LinearDiscriminantPolynomialBound`](../Edition/P/Arithmetic/U/UniformQuadrupleHeightReduction.lean#L24-L31), `P.M03121 19–26`) states that for every $f\in\mathbb Z[X]$ whose image $f_{\mathbb Q}\in\mathbb Q[X]$ is separable, all $H,d,n\in\mathbb N$ with $|f_k|\le H$ for every coefficient $f_k$, every number field $F$ with $[F:\mathbb Q]=d$, and every $x\in F$ with $f_{\mathbb Q}(x)\ne0$,

  $$
  \left(\deg f_{\mathbb Q}-1-\frac{1}{n+1}\right)\mathrm{ht}(x)\le\frac{W\bigl(\{v : 1<v(x)\lor v(f_{\mathbb Q}(x))<1\}\bigr)}{d}+\mathcal A(\deg f,H,d,n)\bigl(1+\log|\Delta|\bigr).
  $$

  Lean applies this to `w379523` ([`curveCubic`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L759-L761), `P.M38354 753–755`), $f(X)=2X^3+3X^2+2X$, with $H=3$, $d=[F:\mathbb Q]$ and $n=8$, supplying four proved facts from `P.M38354`: `w335489` ([`762–764`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L768-L770), $\deg f_{\mathbb Q}=3$, matching $\deg f$ by injectivity of $\mathbb Z\to\mathbb Q$); `w012630` ([`766–774`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L772-L780), separability of $f_{\mathbb Q}$ via the Bézout identity $\bigl(-\tfrac{9}{7}X-\tfrac{18}{7}\bigr)f_{\mathbb Q}(X)+\bigl(\tfrac{3}{7}X^2+\tfrac{15}{14}X+\tfrac{1}{2}\bigr)f'_{\mathbb Q}(X)=1$); `w475141` ([`776–780`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L782-L786), $|f_k|\le 3$); and `w218187` ([`782–786`](../Edition/P/Arithmetic/E/ExceptionalQuadrupleFiniteness.lean#L788-L792), $f_{\mathbb Q}(x)=x(2x^2+3x+2)$, nonzero since $x\ne0$ and $2x^2+3x+2\ne0$). Multiplying by $d>0$ clears the denominators in $\mathrm{ht}(x)$ and $W_f(x)/d$, and `norm_num` simplifies $3-1-\tfrac{1}{8+1}=\tfrac{17}{9}$, giving $\tfrac{17}{9}h_1(x)\le W_f(x)+d\,K_F$. `linarith` at `P.M02276 240` ([line 246](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L246)) combines this with `w046142`; as arithmetic, $\tfrac{17}{9}-\tfrac{7}{4}=\tfrac{5}{36}>0$ and $\tfrac{36}{5}<8$ (without forbidding $m=1$ on $Z$, the upper-bound slope would have been $\tfrac{1}{2}+\tfrac{1}{2}+1=2>\tfrac{17}{9}$).

Finally, `P.M02276 241` ([line 247](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L247)) combines $h(s)\le\sum_{j=0}^3 h_1(T(x,y)_j)$ with four copies of `w918537`, the bound $h_1(y)\le 3h_1(x)+8d$ from `w438168`, and the bound on $h_1(x)$ via `linarith`. As arithmetic, $h(s)\le 16(4h_1(x)+8d)+16d=64h_1(x)+144d\le 512\,W(S)+512\,d\,K_F+9360\,d$, and $512\le 84^2=7056$ while $9360\le 84^3=592704$.

### Combining the two branches and closing the nonzero case

Theorem `w920736` ([`logHeight_le_ack_of_local_conditions`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L250-L282), `P.M02276 244–276`) assumes $S$ is finite, `NondegenerateZeroSum s`, an index $i\in\{0,1,2,3\}$, and that for every $v\notin S$ and every $k$ maximizing $v(s_j)$ over $j$, both $v(s_i/s_k)\ne\exp(-8)$ and, for every $j$, $v(s_j/s_k)=1$ or $v(s_j/s_k)\le\exp(-7)$. It concludes

$$
h(s)\le\mathrm{ack}(13,28)\,W(S)+\mathrm{ack}(13,d+28)\bigl(1+\log|\Delta|\bigr).
$$

Lines `248–254` ([254–260](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L254-L260)) deduce `smallOrderCount s ≤ W(S)` from the second clause (using `w011796`) and convert the first clause into $v(s_i)\ne\exp(-8)\sup_j v(s_j)$ for $v\notin S$ by picking $k$ attaining the maximum on `Fin 4` and multiplying by $v(s_k)\ne0$. The proof then splits on `height_bound_number_field F s p` (`w230105`, [`P.M84640 72–75`](../Edition/P/Arithmetic/E/ExplicitFourTermPowerSumBounds.lean#L78-L81)):

* On the ordinary branch (`P.M02276 260`, [line 266](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L266)), substituting `smallOrderCount s ≤ W(S)` finishes immediately.
* On the exceptional branch (`P.M02276 255–259, 261–276`, [lines 261–265](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L261-L265) and [267–282](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L267-L282)), Lean calls `w443447` at index $i$ with $\mathcal A$ given by `w949699` ([`composedConstUniform`](../Edition/P/Consequences/C/ComposedComputableHeightConstants.lean#L35), `P.M89681 29`), applied to `w365714 w602439 E.w160042`. The proof obtains its `LinearDiscriminantPolynomialBound` witness by composing `w701237` ([`explicit_height_conductor_bound`](../Edition/P/Arithmetic/E/EffectiveAbcFromExplicitVanishingBounds.lean#L37-L39), `P.M37779 25–26`), `w110834` ([`linear_disc_poly_bound_of_abc`](../Edition/P/Consequences/C/ComputableAbcConstantsForPolynomials.lean#L21-L23), `P.M52863 15–17`) and `w786419` ([`linear_discriminant_bound_of_corollary`](../Edition/P/Arithmetic/N/NumberFieldHeightAndCurveTransfers.lean#L17), `P.M57434 11`).
  * For the coefficient of $W(S)$, `P.M02276 256–257` ([lines 262–263](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L262-L263)) chains $512\le 8^8\le\mathrm{ack}(13,8)\le\mathrm{ack}(13,28)$ via `w710386` ([`add_mul_pow_le_ack_add_seven`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L38-L40), `P.M46665 33–35`) at $m=6$ and right-monotonicity of `ack`.
  * For the coefficient of $1+\log|\Delta|$, `P.M02276 261–276` ([lines 267–282](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L267-L282)) puts $x_0=\mathrm{ack}(12,d+8)$ (verifying $84\le 8^8\le\mathrm{ack}(12,8)\le x_0$ via `w710386` at $m=5$ and $d\le d+8\le x_0$). In `P.M46665`, [`Le m j x_0 a`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L48-L49) (`P.M46665 43–44`) means $a\le\mathrm{ack}(m+7)^{[j]}(x_0)$, so `Le 5 j x_0` records at most $j$ iterates of $\mathrm{ack}(12)$. Proving a helper for all $e<x_0$ and $n\le x_0$ (`P.M02276 264–270`, then instantiated at $e=3$ and $n=8$ on line `271`), `w205574` ([`graded_map_le_of_low_weight`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L83-L94), `P.M46665 78–89`) together with `w080053` and `Le.of_le_ack` (`v350253`) puts both polynomial-transfer terms at $(e,e,n)$ inside `Le 5 5 x_0` (`265–267`); the `E.explicitTotalBound` (`E.w160042`) term is bounded through its nine-fold tower estimate `E.w397164` and `tower_le_ack_four` (`w956406`) into `Le 5 10 x_0` (`268–269`), so the sum `E.w160042 d (w365714 e e n) + w602439 e e n` lies in `Le 5 11 x_0` (`270`), hence giving `Le 5 11 x_0` for $z=\mathcal A(3,3,d,8)$ (`271–272`). The tactic `w842031` ([`bound_by_arithmetic_rules`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L66-L68), `P.M46665 61–63`) then places $d(84^2 z+84^3)$ in `Le 5 19 x_0` (`273`), and line `274` finishes by $\mathrm{ack}(12)^{[19]}(\mathrm{ack}(12,d+8))=\mathrm{ack}(12)^{[20]}(d+8)\le\mathrm{ack}(13,d+28)$ via `w080053` ([`iterate_ack_le_ack_succ2`](../Edition/P/Arithmetic/A/AckermannBoundsForExplicitInequalities.lean#L18-L21), `P.M46665 13–16`).

After a mixed-exponent theorem `w785177` ([`logHeight_powers_le_ack`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L284-L297), `P.M02276 278–291`) — which assumes a finite prime set $S$, tuples $c,x\in F^4$ and $n\in\mathbb N^4$ with $n_j\ge 7$ for all $j$, $n_i\ne 8$ for at least one $i$, `NondegenerateZeroSum (j ↦ c_j x_j^{n_j})`, and for every $v\notin S$ that $v(c_j)=1$ and $v(x_j)\le 1$ for all $j$ with $v(x_l)=1$ for some $l$, passing that index $i$ to `w920736` to prove $h(j\mapsto c_j x_j^{n_j})\le\mathrm{ack}(13,28)\,W(S)+\mathrm{ack}(13,d+28)(1+\log|\Delta|)$ — the uniform-exponent theorem `w973136` ([`exponent_mul_logHeight_le_ack`](../Edition/P/Arithmetic/F/FourTermHeightBoundsOverNumberFields.lean#L300-L311), `P.M02276 294–305`) takes $N\in\mathbb N$ with $N\ge 7$ and $N\ne 8$, tuples $c,x\in F^4$, and `NondegenerateZeroSum (j ↦ c_j x_j^N)`. It extracts $c_j\ne0$, writes $x^N=c^{-1}s$ coordinatewise so $N h(x)\le h(c^{-1})+h(s)$, and calls `w920736` with $i=0$, $S=\{v : \exists j,\,v(c_j)\ne 1\}$ (finite by `w900915`, [`finite_setOf_valuation_ne_one`](../Edition/P/Arithmetic/T/TwistedPowerFinitenessReduction.lean#L14-L17), `P.M06116 8–11`), and `v455516` at $t=1$. This yields the desired estimate with $A(d+28)$, exported as `FourNonzeroTermsHeightBound` at [`P.M71664 9`](../Edition/P/Arithmetic/B/BranchConfigurationInputs.lean#L15) (`v211985`, `four_nonzero_terms_height_bound`). At $N=8$ the order test breaks down. This explains the exclusion in this argument without deciding the bound at that exponent.

## Recovering a solution with a zero

Two zero coordinates would violate the pair condition. If there is exactly one,
write the other terms as $t,u,v$ with $t+u+v=0$. Choose $t$ different from
both $u$ and $v$. Such a choice is possible because three equal nonzero
terms cannot sum to zero in characteristic zero ([`P.M08018 213–228`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L219-L234)).
Replace the four terms by

$$
(2t,-t,u,v).
$$

The sum remains zero. Pair sums are $\pm t$, $\pm(t-u)$ and $\pm(t-v)$,
all nonzero ([`P.M08018 122–136`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L128-L142)). For instance, over $\mathbb Q$ take
$c=(1,1,-2,1)$ and $x=(1,1,1,0)$. Choosing $t=-2$ gives $(-4,2,1,1)$.

For indices $a,b,e$ carrying $t,u,v$, use
$x'=(x_a,x_a,x_b,x_e)$ and $c'=(2c_a,-c_a,c_b,c_e)$.
Every nonzero coordinate survives, giving $h(x)\le h(x')$ ([`P.M08018 150–172`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L156-L178)).
Two costs remain.

* Multiply $(c')^{-1}$ by the common scalar $2$. The result is the corresponding
  selection of $c^{-1}$ times $(1,-2,2,2)$. Thus $h((c')^{-1})\le h(c^{-1})+d\log2$
  ([`P.M08018 138–148`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L144-L154)).
* New bad primes lie over $2$. Their total weight is at most $d\log2$
  ([`P.M08018 74–109`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L80-L115) and [`P.M08018 174–211`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L180-L217)).

The inequality $d+A(28)d+A(d+28)\le A(d+29)$ in [`P.M08018 29–37`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L35-L43) pays for both.
[`P.M08018 232–270`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L238-L276) joins the nonzero case to the four possible positions of a zero.

### How Lean decides which term to split

Write $P=c_px_p^N$, $Q=c_qx_q^N$ and $R=c_rx_r^N$. In
[`P.M08018 213–217`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L219-L223), the indices $p,q,r$ cover every nonzero
coordinate, the three terms are nonzero and $P+Q+R=0$. The proof
of `v918387` calls `v537254` with the term to split in the first
position. Its hypotheses `hab` and `hae` say that this term differs
from each of the other two ([`P.M08018 150–156`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L156-L162)).

| Test in order | Indices passed to `v537254` | Term split | Source |
| --- | --- | --- | --- |
| $P=Q$ | $r,p,q$ | $R$ | [`P.M08018 218–222`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L224-L228) |
| $P\ne Q$ and $P=R$ | $q,p,r$ | $Q$ | [`P.M08018 223–227`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L229-L233) |
| $P\ne Q$ and $P\ne R$ | $p,q,r$ | $P$ | [`P.M08018 228`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L234) |

In the first row, either $R=P$ or $R=Q$ would force $3P=0$.
The field has characteristic zero, so this contradicts `hp` ($P\ne0$).
To read the two `linear_combination` calls, treat an equality as its
left side minus its right side. The two expressions below are identically
$3P$, and the corresponding hypotheses make every parenthesis zero.

$$
\begin{aligned}
(P+Q+R)+(P-Q)-(R-P)&=3P,\\
(P+Q+R)+2(P-Q)-(R-Q)&=3P.
\end{aligned}
$$

Lean divides by three in each case. The second row exchanges $Q$ and
$R$ in these calculations. In the last row $Q$ and $R$ may be equal.

With the selected order $t,u,v$, `w814917` proves the conditions for
$(2t,-t,u,v)$ ([`P.M08018 122–136`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L128-L142)). Its sum is $t+u+v=0$.
Each entry is nonzero, including $2t$ since the field has characteristic
zero. The six pair sums fall into three opposite pairs.

$$
\begin{aligned}
2t+(-t)&=t,         & u+v&=-t,\\
2t+u&=t-v,          & -t+v&=-(t-v),\\
2t+v&=t-u,          & -t+u&=-(t-u).
\end{aligned}
$$

Thus $t\ne0$, $t\ne u$ and $t\ne v$ suffice. In [`P.M08018 159–164`](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L165-L170),
`v537254` rewrites the terms from $c'$ and $x'$ in precisely this order
and applies `w814917`.

## Reading the source

References give module names and inclusive lines in the Alpöge–Anonymous–Claude
archive `project-12`, while links point to the corresponding lines in the
reading edition. Without downloading the tarball, recover archive lines or
locate a module with `scripts/edition.py`:

```sh
python3 scripts/edition.py --find project-12 P.M02276
python3 scripts/edition.py --line project-12 P.M02276 181
python3 scripts/edition.py --restore project-12 P.M02276 | nl -ba | sed -n '181,241p'
```

With the tarball available, use the
[inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-12 P.M08018
python3 scripts/inventory.py --read . project-12 P.M08018 | cat -n | sed -n '122,165p'
```

For different uses of a zero coordinate compare the finite sets in
[Erdős–Szemerédi](ErdosSzemeredi.md). The count of polynomial outputs in
[Polynomial values](PolynomialValues.md) concerns a different meaning of “value”
from the prime valuations here. This is a source reading without a Lean rebuild
or independent verification of the proved estimates it calls.
