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

See the line-anchored passage translation below for the count, the periodicity, and the contradiction read in full.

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

### Line-anchored passage translation: from sublinear count to coverage

<!-- passage-translation:start -->
The subtle step quoted above is three lemmas in project-07. A count of missed
values, split by an auxiliary polynomial. Eventual periodicity of the
covered-by-section predicate. A threshold after which a sublinear count
cannot contain a full arithmetic progression. This passage reads all three in
full. Every citation `07/P.Mxxxxx:a–b` refers to lines `a–b` of the original
obfuscated module in project-07, recoverable byte-for-byte (SHA-256 checked
against the source inventory) with
`python3 scripts/edition.py --restore project-07 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

#### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w886152` | `07/P.M06544:86–89` | `def w886152 (f) (S) (L) (n) : Prop := ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧ (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))` | `n` is covered by a section from the list `L`: reading name `CoveredBySection` |
| `w573707` | `07/P.M06544:106–123` | `theorem w573707 (hS : S = quadrant ∨ S = univ) (hL : ∀ l ∈ L, aeval ![l.1, l.2] f = X) : ∃ D n₁, 0 < D ∧ ∀ n ≥ n₁, ∀ k, (Covered n ↔ Covered (n + k * D))` | eventual periodicity with period `D`: reading name `section_coverage_eventually_periodic2` |
| `w171817` | `07/P.M22772:14–53` | `theorem w171817 (hSp : count bound off H = 0) (w634210 : count bound on H = 0) (w264725 : every n ≥ 0 has a representative) (N) (1 ≤ N) : (missed ≤ N).card ≤ C * N^(1-δ) + C' * N^(1/2)` | the sublinear count: reading name `card_not_covered_by_sections_le2` |
| `w357192` | `07/P.M22772:55–77` | `theorem w357192 (0 < δ) (0 < P) : ∃ x₀, ∀ N ≥ x₀, 1 ≤ N → C * N^(1-δ) + C' * N^(1/2) < N / P` | the count is eventually below any linear function: reading name `eventually_power_saving_add_sqrt_lt_div2` |
| `w502141` | `07/P.M22772:79–122` | `theorem w502141 : w779797` (the coverage statement, assembled from `hSp` and `w634210`) | one uncovered value gives a whole uncovered progression: reading name `section_coverage_of_sparse_count` |

#### The predicate and its period (`07/P.M06544:86–123`)

`w886152 f S L n` (at `07/P.M06544:86–89`) says that some section `l ∈ L`
evaluated at `n` gives an integral point `z` in `S` with `f(z) = n`. The
characterization `w497408` at `07/P.M06544:92–95` rewrites it, for a section
satisfying `aeval ![l.1, l.2] f = X`, as: the two section coordinates at `n`
are integral and the section point lies in `S`. Periodicity is
`w573707`. The period is `D := ∏ l ∈ L, (denominators of l.1) * (denominators
of l.2)` (`07/P.M06544:109-110`), positive since every denominator counts a
nonzero entry (`w757548`). Every coefficient denominator divides `D`
(`w590678`, `w330795`), so translating the parameter by `D` preserves
integrality of every section coordinate (`eval_add_denominator_sub_eval_mem_int2`
plus `section_covers_iff_exists_integral_eval2` in the reading edition).
Membership in `S` is eventually periodic for the same reason: either `S` is
the whole plane, in which case there is nothing to check, or `S` is the
quadrant, where the signs of polynomial values in `n` stabilize past some
`n₁` (`eventually_eval_nonneg_or_eventually_neg2` applied coordinatewise,
`07/P.M06544:113–123`). Hence past `n₁`, covered at `n` is equivalent to
covered at `n + k * D` for every `k`, by induction on `k`.

#### The count (`07/P.M22772:14–53`)

`w171817` assumes the two sparse-count inputs of the guide: off the exceptional
polynomial `H = 0`, at most `C * N^(1−δ)` integral points have value at most
`N` (`hSp`); on `H = 0`, at most `C' * N^(1/2)` distinct rational values occur
that are not already covered by a section (`w634210`). It also assumes every
`n` has some representative (`w264725`, surjectivity onto `ℕ` from the
coverage assumption for this section of the guide). It then chooses a
representative `z n` for each `n` and splits the missed set `M` according to
whether `H (z n) = 0`. Off `H = 0`, the map `n ↦ z n` is injective on the
filtered set (equal representatives would have equal `f`-values, hence equal
`n`), so `hSp` bounds that part by `C * N^(1−δ)`. On `H = 0`, the map
`n ↦ (n : ℚ)` is injective into the value set of `w634210`, and the filter
condition in `M` says precisely that these values are not covered by any
section, so that part is at most `C' * N^(1/2)`. Adding the two parts
(`Finset.card_filter_add_card_filter_not`) gives the guide's bound
`C N^(1−δ) + C' √N` for the number of integers up to `N` with no valid
representative on the list. Note that `w886152` is used here only through its
definition: missed means no section representative at all.

#### The contradiction (`07/P.M22772:55–122`)

`w357192` is pure real analysis: `C * N^(1−δ) + C' * N^(1/2)` divided by `N`
tends to `0` (each term is a constant times a negative power of `N`), so past
some threshold `x₀` the count is below `N / P` for any prescribed `P > 0`.
The assembly `w502141` now argues by contradiction. Suppose some
`m ≥ n₁ + 1` is not covered. Take `x₀` from `w357192` with
`P := (m : ℝ) + D`, take `k = ⌈x₀⌉₊`, and put `N := m + k * D`. By
periodicity every `m + j * D` for `j ≤ k` is still uncovered, and all lie
below `N`. So the missed count up to `N` is at least `k + 1`, hence at least
`(N : ℝ) / ((m : ℝ) + D)` (the final `linarith`/`nlinarith` step,
`07/P.M22772:109–122`). But `w171817` bounds the same count by
`C * N^(1−δ) + C' * N^(1/2) < N / ((m : ℝ) + D)` past `x₀ ≤ N`. Contradiction.
Therefore every `n ≥ n₁ + 1` is covered. This is the precise content of "an
uncovered sufficiently large integer would give an entire uncovered arithmetic
progression, contradicting the count". The finitely many integers below
`n₁ + 1`, and the list completion by constant pairs, are handled after this
point in the guide body and are not repeated here.

#### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The integrality translation lemma `eval_add_denominator_sub_eval_mem_int2`
  and the characterization `section_covers_iff_exists_integral_eval2`
  (`07/P.M06544:92` and dependencies), used inside `w573707`.
- The sign stabilization input `eventually_eval_nonneg_or_eventually_neg2`
  and `w039599`, used at `07/P.M06544:113–123`.
- The two sparse-count inputs `hSp` and `w634210` of `w171817`
  (`07/P.M22772:15–24`). Their proofs (from the curve estimates of the
  preceding section of the guide) are outside this passage.
- The statements `w779797` (the coverage conclusion of `w502141`) and
  `w260135` (the binary-polynomial type). Used at their types only.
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
