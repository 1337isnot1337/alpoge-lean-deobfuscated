# Fueter–Pólya over three domains

The public statement combines five assertions. Changing the domain changes the problem.

| Domain | Coefficients | Assertion |
| --- | --- | --- |
| $\mathbb N^2$ | Real | Any polynomial giving a bijection onto $\mathbb N$ is one of two specified quadratics |
| $\mathbb Z^2$ | Rational | No polynomial has image exactly $\mathbb N$ |
| $\mathbb Z^2$ | Rational | No polynomial is a bijection onto $\mathbb Z$ |
| $\mathbb Q^2$ | Rational | No polynomial is a bijection onto $\mathbb Q$ |
| $\mathbb Q^2$ | Rational | For every odd $n$ above a specified bound, $x^n+3y^n$ is injective |

Here $\mathbb N$ includes zero. The second assertion concerns **equality of ranges** inside $\mathbb Q$.
For example $f(x,y)=x$ hits every natural number on $\mathbb Z^2$ and also hits $-1$.
The third assertion requires the map to take only integer values, to be injective and to hit every integer.

This guide reads two projects of the Alpöge–Anonymous–Claude archive.
A reference such as `07/P.M03983 6–12` means lines 6–12 in the named module of `project-07`.
The public statement files in the two projects have identical SHA-256 hashes.
See `07/Statements.FueterPolyaConjecture 15–40` for the predicates and `05/Statements.FueterPolyaConjecture 257–280` for the quantifiers and conjunctions.

* The [integer entry point](../EntryPoints/project-07/FueterPolyaConjectureA.lean#L27-L49) supplies `IntegerStatement` from `07/Statements.FueterPolyaConjectureProvedA 13–22`.
* The [rational entry point](../EntryPoints/project-05/FueterPolyaConjectureB.lean#L287-L302) supplies `RationalCase`. Its final theorem takes `IntegerStatement` **as an argument** (`05/Statements.FueterPolyaConjectureProvedB 184–202`).

This is a source walkthrough. It does not independently check the imported estimates or compile the two projects together.

## The counting argument behind the integer results

`07/P.M03983 6–12` projects four results from one proof in `07/P.M88718 400–421`.
The extra result bounds the number of distinct values of a rational polynomial whose range on the integer lattice is bounded below.
For each such $f$ there exists $C$ such that every finite subset of its values in $[-N,N]$, for real $N\ge2$, has size at most

$$
C\,N/\sqrt{\log N}.
$$

This is `07/P.M88718 19–22`. It counts **values**. Multiple lattice points representing the same rational contribute only once.
If the image were exactly $\mathbb N$, it would be bounded below by zero.
Taking the $N+1$ distinct values $0,\ldots,N$ for sufficiently large integral $N$ contradicts the estimate (`07/P.M32211 8–17` and `07/P.M41385 29–47`).

Two inputs to the joint proof are supplied in `07/P.M05948 8–10`.
Their types in `07/P.M88718 30–37` explain why exceptional curves appear.

* For two rational polynomials $g_1,g_2$ and each $\varepsilon>0$, the absolute Jacobian determinant on the integer lattice is bounded by $C(1+|x|+|y|)^\varepsilon |g_1g_2|$ away from the zero set of a nonzero polynomial $H$.
* For a fixed nonzero $H$, the number of integer points of size $1+|x|+|y|\le Y$ on $H=0$ **through which no nonconstant rational polynomial parametrization passes** is bounded by $C_\varepsilon Y^\varepsilon$. The constant may depend on $H$.

One major case of the classification gives a bound $C N^{1-\delta}$, $\delta>0$, on lattice points with $|f|\le N$ off an exceptional curve.
The other cases in `07/P.M88718 39–57` include changes of variables making one degree at most one, univariate compositions of degree at least two, and translated and scaled forms $u^2-\Delta v^2$ for nonsquare $\Delta$.
The classification applies on the quadrant for degree at least three and on the whole lattice without that restriction (`07/P.M88718 262–268`).
`07/P.M45988 164–175` combines the cases for the bounded-below estimate.

## A finite family cannot cover the quadrant

The case with an exceptional curve also supplies an argument against bijectivity.
On the curve, `07/P.M88718 277–280` produces a finite list of pairs of rational polynomials $(p,q)$ with $f(p(t),q(t))=t$.
Values represented on the curve at a point missed by every such pair at that value contribute at most $C'\sqrt N$ distinct values of absolute size at most $N$.

For the bounded-below case this estimate already controls the entire contribution of the curve.
If even one pair gave integral coordinates at some rational $r$, then clearing denominators would keep both coordinates integral along an arithmetic progression of parameters tending to $-\infty$.
Since $f(p(t),q(t))=t$, this would violate the lower bound (`07/P.M45988 58–87` and `07/P.M45988 89–159`).

Assume every natural number is attained in the chosen domain, either the quadrant or the whole lattice.
`07/P.M22772 14–23` bounds the number of integers from zero through $N$ with no valid representative on the list by

$$
C N^{1-\delta}+C'\sqrt N.
$$

There is a subtle step between this sublinear count and coverage of **every sufficiently large** integer.
Clearing the polynomial denominators gives a common period for the integrality conditions.
Signs determining membership in the quadrant eventually stabilize (`07/P.M06544 106–123`).
An uncovered sufficiently large integer would therefore give an entire uncovered arithmetic progression, contradicting the count (`07/P.M22772 79–122`).

Under injectivity each of these representatives is the unique preimage.
Add constant pairs for the finitely many remaining values.
The resulting finite list still misses a point of $\mathbb N^2$ by `07/P.M62816 20–30`.

1. Choose a natural $x$ different from all $p(0)$.
2. Each $p(t)-x$ is a nonzero polynomial, so only finitely many rational $t$ can give that $x$.
3. Choose a natural $y$ outside the finite set of corresponding $q(t)$.

For a pairing on $\mathbb N^2$, `07/P.M85500 24–63` applies this argument in the degree-at-least-three case with an exceptional curve.
The remaining cases contradict injectivity, coverage or nonnegativity. Hence the degree is at most two.
For a hypothetical pairing on $\mathbb Z^2$, `07/P.M29229 22–67` uses the argument for **both $f$ and $-f$**, treating the positive and negative tails, then adds the preimages of the finite middle interval.
An upper bound for values of a bounded-below polynomial alone could not exclude an image equal to $\mathbb Z$.

### How the sublinear count rules out even one late gap

<!-- passage-translation:start -->
For project 07, let $L$ be a finite set of polynomial sections
$\ell=(p,q)$ satisfying $f(p(X),q(X))=X$. Let $S$ be the first quadrant
or the whole rational plane. Call a natural number **covered** if a section
evaluated there gives an integer point of $S$ mapping to that number.

#### Why a missed value repeats

[The predicate and its reformulation](../Edition/P/Arithmetic/E/EventualPeriodicityOfSectionValues.lean#L92-L110)
(`P.M06544:86–104`, `w886152` and `w497408`) reduce coverage of $n$ to
two tests for some $\ell\in L$. Both coordinates must be integral and
the pair must lie in $S$. The equation for $f$ then follows by evaluating
the section identity at $n$.

- **Integrality has a period from the start.** For each coordinate
  polynomial, multiply the positive denominators of its coefficients
  from degree zero through its natural degree. Take $D$ to be the product
  of these products over both coordinates of every section. Then $D>0$.
  Since each coefficient denominator divides $D$, the difference
  $p(n+D)-p(n)$ is integral, and likewise for $q$ (lines 38–56 and 109–114).
- **Signs stabilize eventually.** In the whole plane there is no sign
  test. In the first quadrant each coordinate polynomial is eventually
  nonnegative or eventually negative. Finiteness lets us choose one
  threshold $n_1$ for all of them (lines 58–84 and 115–124).

[The periodicity proof](../Edition/P/Arithmetic/E/EventualPeriodicityOfSectionValues.lean#L112-L140)
(`w573707`, lines 106–134) combines these facts and inducts on $j$.
For every $n\ge n_1$ and $j\ge0$, coverage of $n$ is equivalent to
coverage of $n+jD$.

#### Counting the missed values

Let $M(N)$ count the uncovered integers from $0$ through $N$, inclusive.
Surjectivity supplies a preimage $z_n$ of each missed $n$. Different
values give different points. [The counting lemma](../Edition/P/Arithmetic/S/SublinearCountOfMissedSectionValues.lean#L19-L58)
(`P.M22772:14–53`, `w171817`) splits them in two.

- When $H(z_n)\ne0$, count **points** using the sparsity hypothesis.
- When $H(z_n)=0$, count the **values** $n$ as rationals. No section
  can produce $z_n$ at $n$, since that would witness coverage. This is
  precisely the exclusion required by the square-root estimate.

Adding the two bounds gives $M(N)\le C N^{1-\delta}+C'\sqrt N$ for
$N\ge1$. [The limit argument](../Edition/P/Arithmetic/S/SublinearCountOfMissedSectionValues.lean#L60-L79)
(`w357192`, lines 55–74) divides by $N$. For $\delta>0$, both
$|C|N^{-\delta}$ and $|C'|N^{-1/2}$ tend to zero. Given any $P>0$, the
bound is therefore strictly below $N/P$ for $N\ge1$ sufficiently large.

#### The contradiction at a specific endpoint

[The last theorem](../Edition/P/Arithmetic/S/SublinearCountOfMissedSectionValues.lean#L84-L127)
(`w502141`, lines 79–122) assumes some missed $m\ge n_1+1$ and sets
$P=m+D$. Let $x_0$ be the threshold for this particular $P$, take
$k=\lceil x_0\rceil_+$ (the natural ceiling) and put $N=m+kD$.
Since $D\ge1$, we have $N\ge k\ge x_0$. The $k+1$ distinct numbers
$m,m+D,\ldots,m+kD$ are all missed, **including $N$ itself**.
But then

$$
k+1\le M(N)<\frac{N}{m+D}=\frac{m+kD}{m+D}\le k+1.
$$

The last inequality is just $m+kD\le(k+1)(m+D)$. This contradiction
gives eventual coverage. The argument has used surjectivity and the two
counting hypotheses. Injectivity is needed only in the subsequent step
that identifies a representative with the unique preimage.
<!-- passage-translation:end -->

## Finding the two quadratics

The input on the quadrant may have real coefficients. `07/P.M35860 35–60` chooses a $\mathbb Q$-linear map $\mathbb R\to\mathbb Q$ sending $1$ to $1$ and applies it coefficientwise.
It preserves the values at natural pairs because those values are natural. The projected polynomial, mapped back to $\mathbb R$, agrees with the original on a product of infinite sets, hence is identical to it.

For the rational polynomial of degree at most two write the homogeneous quadratic part of $2f$ as $ax^2+2bxy+cy^2$.
Second differences of the integer values show $a,b,c$ are integers. The proof obtains $a,c\ge1$ and excludes nonsquare $b^2-ac$ by completing the square and using the sparse value estimate for norm forms (`07/P.M97034 45–132`).
For a square discriminant it rules out $b\le0$ and $b\ge2$. The latter case uses a count along diagonals under the lower bound
$2f(x,y)\ge(x+y)^2+2xy-K(x+y)-K$ (`07/P.M68396 16–118`).
Then $b=1$ forces $a=c=1$ (`07/P.M97034 133–173`).

It remains to solve $2f=(x+y)^2+dx+ey+g$.
Equal $d,e$ identify $(1,0)$ and $(0,1)$. Swap variables if necessary to arrange $d>e$ (`07/P.M68029 110–133`).
Writing $s=x+y$, evaluations at $(0,0),(0,1),(1,0)$ give integers $G,c_0,H$ with $H\ge1$ such that

$$
f(x,y)=G+\frac{s(s-1)}2+c_0s+Hx.
$$

If $H\ge2$ or $c_0\le0$, put $t=|c_0|$ and $m=(H-1)t-c_0\ge0$.
Then $(t,m)$ and $(0,t+m+1)$ have equal values. Injectivity forces $H=1$ and $c_0\ge1$.
Surjectivity at $G+1$ forces $c_0\le1$, and surjectivity at $0$ forces $G=0$.
See `07/P.M68029 19–100`.
Thus the two possibilities are $s(s+1)/2+x$ and $s(s+1)/2+y$.
For $s=2$ the first gives $3,4,5$ as $x$ runs from zero to two. The second reverses that order.

## Why a rational polynomial cannot be bijective

`05/P.M90531 7–10` gives two separate rational results.
For nonexistence of a bijection, `05/P.M48583 18–29` supplies three substantial inputs to `05/P.M37896 37–70`.
Their types in `05/P.M89084 74–90` concern finiteness of points outside an exceptional locus under differential hypotheses, extension of a valuation condition on logarithmic derivatives, and a dichotomy for a function field finite over $k(x)$.

See the line-anchored passage translation at the end of this section for the three types in full, their proofs, and where the final argument consumes them.

The proof in `05/P.M89084 263–278` assumes bijectivity.
A shear $(x,y)\mapsto(x+cy,y)$ and a nonzero output scaling make the polynomial monic in $y$, of degree at least two (`05/P.M77587 154–179`).
Surjectivity and a specialization result imply that $\mathbb Q(f)$ is relatively algebraically closed in $\mathbb Q(x,y)$ (`05/P.M89084 58–62` and `05/P.M89084 110–119`).
The function field dichotomy then gives two routes to contradiction.

* **A second point in a fiber.** The first alternative supplies independent functions with controlled growth at infinity (`05/P.M89084 64–69`).
  `05/P.M54614 183–203` constructs a derivation with constant field $\mathbb Q(f)$ and uses its Taylor expansion.
  For degree $n+1$, an auxiliary expression has order $n$ along the formal branch, while the quotient by the two equations has dimension $n+1$ (`05/P.M54614 216–237` and `05/P.M54614 279–285`).
  The lemma specified at `05/P.M89084 148–153` produces a distinct point over the function field. Specializing away from denominators and the locus of coincidence contradicts injectivity (`05/P.M54614 101–178`).
* **A cubic equation.** The second alternative gives two functions with valuation bounds.
  All but finitely many parameters have the required fiber properties (`05/P.M89084 160–168`).
  Choose two distinct such parameters $a,b$. The proof obtains a single nonzero polynomial $H$ such that for each nonzero rational $c$ only finitely many rational points $z$ off $H=0$ satisfy
  $c s^3(f(z)-b)=f(z)-a$ for some $s\in\mathbb Q$ (`05/P.M89084 71–78` and `05/P.M89084 198–218`).

The exceptional set $H=0$ matters in the second argument.
`05/P.M54773 90–130` factors $H$. For factors with infinite image under $f$, the proof obtains auxiliary monic polynomials and chooses a prime $c$ avoiding polynomial roots after the substitution $X\mapsto cX^3$.
For each factor at most one prime is forbidden since any two such primes would have a rational cube as their ratio (`05/P.M89084 220–229`).

Specialization supplies infinitely many rational $s$ avoiding roots of the product of these polynomials and satisfying $cs^3\ne1$.
The values $(a-bcs^3)/(1-cs^3)$ are distinct and have preimages by the supposed bijection.
All but finitely many preimages lie on $H=0$, so one factor contains infinitely many.
A factor of finite image cannot do this. For the remaining factors the choice of $s$ leaves only finitely many possible points (`05/P.M54773 131–195`).
This completes the second contradiction.

### Eliminating the first coordinate

Two [inputs to the homogeneous ideal argument](../Edition/P/Arithmetic/H/HomogeneousIdealEliminationStatements.lean#L59-L66) concern the first-variable resultant of degree-$m$ forms $f,g$. They explain both its degree and what a zero of it means.

* **Degree.** Give row $r$ weight $r$. In each block of $m$ columns of the Sylvester matrix, column $j$ has weight $m+j$. Every nonzero entry is [homogeneous of column weight minus row weight](../Edition/P/Arithmetic/S/SylvesterResultantHomogeneity.lean#L45-L80). Each determinant term uses every row and column once. The [difference of the two weight sums](../Edition/P/Arithmetic/S/SylvesterResultantHomogeneity.lean#L52-L55) is $m^2$, independent of the permutation, so the [resultant is homogeneous of degree $m^2$](../Edition/P/Arithmetic/S/SylvesterResultantHomogeneity.lean#L84-L87).
* **Lifting.** Now assume $m>0$, the coefficient of $X_0^m$ in $f$ is one, and the target field is algebraically closed. After [substituting the other coordinates](../Edition/P/Arithmetic/L/LiftingResultantZerosToCommonRoots.lean#L19-L62), $f$ is still monic of degree $m$ while $g$ has degree at most $m$. The resultant therefore equals the product of the values of $g$ at the roots of $f$, counted with multiplicity. [If this product is zero](../Edition/P/Arithmetic/L/LiftingResultantZerosToCommonRoots.lean#L64-L91), some root $T$ of $f$ also kills $g$. Prepending $T$ to the chosen coordinates gives the required common zero.

## Line-anchored passage translation: the three substantial inputs

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-05 (cited below as `05/P.Mxxxxx:a–b`, as in the guide above), recoverable
byte-for-byte (SHA-256 checked against the source inventory) with
`python3 scripts/edition.py --restore project-05 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

The nonexistence proof consumes three inputs of completely different kinds.
One is a finiteness statement over number fields. One propagates a valuation
condition along a derivation to algebraic elements. One is a dichotomy for a
function field finite over a rational function field. Each is stated as a
standalone `Prop` quantified over all fields of the relevant kind, so the final
argument can instantiate them at will. This passage reads the three types in
full, the one-line assemblies that prove them, and the exact points at which
the final proof consumes them.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w902384` | `05/P.M89084:74–78` | `ℚ⟮P.x, P.y, s⟯ = ⊤ → AlgebraicIndependent ℚ ![φ 1 / φ 0, φ 2 / φ 0] → (∀ i O, w534333 O → P.w317210 O m (φ i)) → ∃ H ≠ 0, ∀ (F) [NumberField F], {p : Fin 3 → F \| relations hold ∧ H(p 0, p 1) ≠ 0}.Finite` | finiteness outside one exceptional polynomial: reading name `RegularFormsPointFiniteness` |
| `w306930` | `05/P.M89084:80–82` | `∀ (M) [CharZero M] [IsAlgClosed M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M) (D : Derivation ℚ M M), (∀ q : ℚ, (q : M) ∈ O) → (∀ g ∈ K₀, D g / g ∈ O) → ∀ z, IsAlgebraic K₀ z → D z / z ∈ O` | logarithmic-derivative integrality extends from a field to its algebraic elements: reading name `LogDerivativeIntegralityUnderAlgebraicity` |
| `v209832` | `05/P.M89084:84–90` | `Transcendental k x → FiniteDimensional k⟮x⟯ K → (IsAlgebraic k z → z ∈ k) → (∃ φ, ... integrality ...) ∨ (∃ α : Fin 2 → K, ... trace and valuation ...)` | the function-field dichotomy: reading name `FunctionFieldIntegralDichotomy` |
| `w993062` | `05/P.M48583:18–19` | `theorem w993062 : w902384 := w039471 _ (w439130.w340962.w966908.2 w439130.w340962.w966908.1).2.2` | supplies the finiteness input |
| `w963168` | `05/P.M48583:21–23` | `theorem w963168 : w306930 := w522608 (w439130.V.v651840.w873343 ... )` | supplies the derivation-valuation input |
| `w199792` | `05/P.M48583:25–29` | `theorem w199792 : v209832 := w642079 w963168 (...)` | supplies the dichotomy, using the derivation input |
| `w652370` | `05/P.M37896:37–67` | `theorem w652370 : w836271 where w381272 := w381272 ... cover := v738330, independent := v457027, ...` | the structure instance assembling all fields of the reduction |
| `w089265` | `05/P.M37896:69–70` | `theorem w089265 : w902384 → w306930 → v209832 → w906681 := w652370.top` | the implication consumed by the entry point |
| `w836271.top` | `05/P.M89084:263–278` | `theorem w836271.top (h : w836271) (L : w902384) (I : w306930) (R : v209832) : w906681` | rules out a polynomial bijection from `ℚ × ℚ` to `ℚ` |

### The three types (`05/P.M89084:74–90`)

**Finiteness (`w902384`).** Fix a field `K` of characteristic zero. The
record `P : w209440 K` specifies two algebraically independent elements
`P.x, P.y`, with `K` algebraic over `ℚ⟮P.x, P.y⟯`, and two dual derivations
(`05/P.M89084:19–26`). Fix an element `s`, a natural `m`, and three
elements `φ 0, φ 1, φ 2` of `K`. Assume `x, y, s` generate `K` over `ℚ`
(`ℚ⟮P.x, P.y, s⟯ = ⊤`), the two ratios `φ 1 / φ 0` and `φ 2 / φ 0` are
algebraically independent over `ℚ`, and every `φ i` satisfies the differential
hypotheses `P.w317210 O m (φ i)` at every valuation subring `O` of the specified
kind (`w534333 O`). Then there is a single nonzero polynomial `H` such that for
every number field `F`, only finitely many triples `p : Fin 3 → F` satisfy all
relations of `(P.x, P.y, s)` over `ℚ` and have `H(p 0, p 1) ≠ 0`. Thus the same exceptional
polynomial works for every number field. Finiteness is asserted separately for each field. This is the input
behind the cubic-equation route below, where the guide applies it with the
parameters `a, b` played by the two chosen specializations.

**Valuation extension (`w306930`).** Fix an algebraically closed char-zero
field `M`, a valuation subring `O` of `M`, an intermediate field `K₀`, and a
`ℚ`-derivation `D` of `M`. Assume `O` contains every rational, and `D g / g ∈ O`
for every `g ∈ K₀`. Then `D z / z ∈ O` for every `z` algebraic over `K₀`.
Both clauses include zero since division by zero gives zero in Lean.
At the final application this input helps construct a frame after lifting
the two derivations (`05/P.M89084:172–186, 276`).

**Dichotomy (`v209832`).** Fix fields `k ⊆ K` of characteristic zero and a
transcendental element `x ∈ K`, with `K` finite-dimensional over `k⟮x⟯` and
`k` relatively algebraically closed in `K`. Then one of two alternatives
holds. First alternative: there is a `k`-linearly independent family `φ` of
length `finrank k⟮x⟯ K`, containing `x` itself, such that every `φ i` is
integral over `k[x]` and every ratio `φ i / x` is integral over `k[x⁻¹]`. This
is the alternative that supplies the independent functions with controlled
growth in the first route. Second alternative: there are two `k`-linearly
independent elements `α 0, α 1` such that `α i` maps integrality over `k[x]`
into `k[x]` under the trace pairing `(Algebra.trace k⟮x⟯ K) (α i * g)`, and at
every valuation `O` containing `k` with `x ∉ O`, the valuation of `x * α i` is
below `1`. This is the alternative that supplies the two functions with
valuation bounds in the second route. The packaged consequence for a monic
`f` is `w948294 : v209832 → w870039` at `05/P.M89084:119`.

### Supply and assembly (`05/P.M48583:18–29`, `05/P.M37896:37–70`)

Each input is proved by a one-line assembly. `w993062` applies `w039471` to a
component extracted from `w439130.w340962.w966908`. `w963168` applies `w522608`
to a fourfold component from `w439130.V.v651840`. `w199792` applies `w642079`
(first argument the derivation input `w963168` itself) to components from
`w387988.w897473`. So the dichotomy proof is the only one of the three that
consumes another input. The components are black boxes here. Their statements
are not reproduced, by design of this passage: the value is in the types and
the consumption points.

The assembly is the structure instance `w652370 : w836271`
(`05/P.M37896:37–67`), which fills every named field of the reduction
structure, including the three consumption implications discussed next
(`w045436`, `w482464`, `w306848` among the fields). The entry-point form is
`w089265 : w902384 → w306930 → v209832 → w906681` at `05/P.M37896:69–70`,
proved by `w652370.top`. In the reading edition the three inputs are
`pairing_arithmetic_input`, `pairing_extension_input` and `pairing_curve_input`
at `Edition/P/Arithmetic/R/RationalPairingRadicalInputs.lean:23–34`, the types
are at `Edition/P/Arithmetic/R/RationalPolynomialBijectionReductions.lean:79–95`,
and the assembly is `no_rat_pairing_of_inputs` at
`Edition/P/Arithmetic/R/RationalPairingExclusionReduction.lean:74`.

### Consumption in the final proof (`05/P.M89084:263–278`)

The final theorem takes the three inputs as named hypotheses
`(L : w902384) (I : w306930) (R : v209832)`. A hypothetical bijection
first yields a monic polynomial `g` of degree at least two
(`05/P.M89084:98–99, 264–266`). Its surjectivity gives relative algebraic
closedness through `h.w172972` (`05/P.M89084:58–62, 110–114, 267–268`).
Line 269 now applies `h.w045436 R g hm hd' hc` to obtain the dichotomy
stated at `05/P.M89084:116–119`. Its two alternatives split the proof exactly as the
guide describes. In the first alternative, a family `φ` with `w287646 g φ` is
fed, together with the Taylor field `h.taylor`, to `h.w763833`, producing the
contradiction in the second-point-in-a-fiber route. In the second alternative,
the pair `A` with `hA'` (the valuation bounds `w580133`) is fed to `h.w765727`,
giving a finite exceptional set. Two parameters `a, b` outside it are chosen at
lines 273–274. Line 275 also records that they are distinct.

At lines 276–277, the other two inputs are consumed in one term. The
derivation input `I` goes through the field `w482464` (the packaged implication
`w641749 : w306930 → Lift → w970938 → Frame` at `05/P.M89084:186`) and then
`h.w009161`, producing the side conditions of the finiteness field `h.w306848`
(the packaged implication `w800096 : w902384 → w509112 → v748001 → v754733 →
w376091` at `05/P.M89084:218`). Applied to `L`, it returns `H ≠ 0` with
`w837062 : w342071 g a b H`: for each nonzero rational `c`, only finitely many
rational points off `H = 0` satisfy the cubic-twist relation. Line 278 closes
this route by contradiction from these data. So the three inputs enter at
exactly three places: `R` chooses the route, `I` builds the derivation frame,
and `L` supplies the exceptional polynomial for the cubic route.

### Upstream results used here

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The components inside the three supply proofs (`05/P.M48583:18–29`):
  `w039471`, `w522608`, `w642079`, and the extracted components from
  `w439130.w340962`, `w439130.V.v651840`, and `w387988.w897473`.
- The valuation conditions `w534333` and `P.w317210` at
  `05/P.M89084:37–40` and the exceptional-polynomial condition
  `w342071` at `05/P.M89084:71–72`.
- The remaining fields of the structure instance `w652370`
  (`05/P.M37896:37–67`) beyond the three consumption fields named above. The
  guide already traces their mathematical content in the two routes.
- The shear normalization and relative-algebraic-closedness steps at the start
  of `w836271.top`, already traced in the guide body above.
<!-- passage-translation:end -->

## Why rational injections are compatible

The remaining assertion fixes $U=$ `subspaceConstant` and $A=U(2,1,0)+U(3,1,0)$.
The binder `∀ A, A = c → …` in `05/Statements.FueterPolyaConjecture 272–277` restricts $A$ to this value.
Every odd $n>24+2A$ gives an injection. The preceding theorem then implies that its image misses a rational.

`05/P.M86231 150–158` and `05/P.M48583 31–42` supply the bound. `05/P.M32975 40–51` uses the sum to cover both three-term and four-term primitive zero sums without vanishing proper subsums.
`05/P.M15143 67–71` and `05/P.M15143 184–203` show why large exponents force the primitive coordinates of a collision to have absolute value at most one.
`05/P.M15143 295–331` and `05/P.M15143 340–360` finish the integer and rational reductions.
The [explicit theorem](../EntryPoints/project-03/FueterPolyaExplicit.lean#L16-L24) gives the same kind of injection for odd $n$ at least six iterations of $x\mapsto2^x$ starting at $421$.

The [recursive constant comparison](../EntryPoints/project-05/FueterPolyaConjectureB.lean#L178-L188) illustrates the work needed to transport these bounds into the public definitions.
For the final collision on the quadrant, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-07 P.M68029
python3 scripts/inventory.py --read . project-07 P.M68029 | cat -n | sed -n '19,87p'
```
