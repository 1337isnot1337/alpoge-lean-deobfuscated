# Dedekind’s conjecture through two quotient representations

A difference of characters gives a formal quotient of $L$-functions.
Why should it be entire? Here the difference is the character of an actual representation on a quotient vector space.
The proof then shows that this representation has no fixed vectors. That last step removes the possible pole at $1$.

This guide follows the Alpöge–Anonymous–Claude `project-zeros` source. The reading edition renames the two entry points.
The internal theorems below are imported from the archive. This account traces their statements and proof bodies without a new Lean build.

## Two parts of the published statement

`Statements.DedekindConjecture 10–22` defines `Statement` as a conjunction.
For each row one seeks an entire $f$ satisfying the given identity for all $\Re s>1$.

| Entry | Fields | Identity |
| --- | --- | --- |
| [C, quotient](../EntryPoints/project-zeros/DedekindConjectureC.lean#L12-L24) | A number field extension $k\subseteq K$ | $f(s)\zeta_k(s)=\zeta_K(s)$ |
| [E, compositum](../EntryPoints/project-zeros/DedekindConjectureE.lean#L95-L103) | Number fields $K_1,K_2$ in a fixed algebraic closure of $\mathbb Q$ | $f(s)\zeta_{K_1}(s)\zeta_{K_2}(s)=\zeta_{K_1K_2}(s)\zeta_{K_1\cap K_2}(s)$ |

Neither row assumes that the displayed fields are Galois over $\mathbb Q$.
The product formulations avoid division at possible zeros. The equality with the original zeta functions only has to hold in the domain of convergence.

`P.M72031 6–10` names the two results `w715011` and `w353361`. Their types `w552363` and `w158968` in `P.M52719 14–23` write the identities in the opposite direction.
The second type takes intermediate fields in an arbitrary ambient **number field**. The published ambient algebraic closure is larger, so E also needs a transport step.

## The analytic input both proofs use

Both calls in `P.M72031` take `w920300.v556251.w750324` (`P.M13623 7–8`) as their argument.
This theorem supplies `w165825`, defined in `P.M58662 40–50`, for **all** finite-dimensional complex representations of a Galois group.
It allows a factor $(s-1)^{-\dim V^G}$ multiplying an entire function in the Euler product formula.
The [published Artin entry](../EntryPoints/project-zeros/ArtinHolomorphy.lean#L12-L14) handles nontrivial irreducible representations. The two results share `w619974` in `P.M20676 54–71`.
The quotient representations used here may be reducible or even zero-dimensional.

Work inside a finite Galois extension $M/\mathbb Q$ with group $G$.
Write $\mathcal L(\chi,s)$ for `w258296`, the series in `P.M82919 23–39`.
It sums over primes $v$ and positive integers $j$, averaging the character over the pairs of primes above $v$ and lifts of the $j$th power of Frobenius.
The multiplier is $(Nv)^{-js}/j$. On $\Re s>1$ it is additive and subtractive in the character by `P.M13345 60–78`.

For a representation $\rho$ with $V^G=0$, `w621281` in `P.M13345 97–108` gives an entire $f$ with

$$
f(s)=\exp\mathcal L(\chi_\rho,s)\qquad(\Re s>1).
$$

The proof chooses valid local factors using the first half of the Artin theorem.
Its second half gives a limit of the product, with $(s-1)^0=1$.
`P.M81545 41–49` identifies another limit of the same product as the exponential. `HasProd.unique` equates them.

For a subfield $E$ of $M$ let $H_E$ fix $E$ pointwise and put $\pi_H=\operatorname{Ind}_H^G\mathbf 1$.
Then `w579001` and `w903744` (`P.M13345 82–95`) give

$$
\zeta_E(s)=\exp\mathcal L(\pi_{H_E},s)\qquad(\Re s>1).
$$

Two ingredients matter. The trivial character over $E$ gives its zeta function (`P.M29016 110–119`).
Induction to $\mathbb Q$ preserves the series by grouping terms with matching powers of ideal norms (`P.M62316 82–96`).
All that remains is to construct the right characters.

## Functions on cosets

`P.M70825 15–29` uses right translation $(R_x f)(g)=f(gx)$ on functions $G\to\mathbb C$.
Write $U_H$ for the subspace of functions invariant under **left** multiplication by $H$.
These are functions on $H\backslash G$. Right translation preserves the space because $h(gx)=(hg)x$.

* `P.M29580 11–28` shows $H\le H'$ implies $U_{H'}\subseteq U_H$ and $U_{H_1}\cap U_{H_2}=U_{\langle H_1,H_2\rangle}$. For the latter identity the left translations fixing a given function form a subgroup.
* `P.M29580 30–40` proves stability and shows every vector fixed by all $R_x$ lies in every $U_H$.
* `P.M50705 40–49` identifies the trace of $R_g$ on $U_H$ with $\pi_H(g)$ using the averaging projection over $H$. The definition in `P.M41277 20–21` counts conjugating elements $x$ with $x^{-1}gx\in H$ and divides by the order of $H$.

### Why a fixed coset must vanish

`w807072` (`P.M15249 31–55`) constructs $Y/U$ for stable subspaces $U\subseteq Y$ and computes its character by subtracting traces.
Suppose every fixed vector in $Y$ lies in $U$. A fixed **class** $[y]$ need not come with a fixed representative.
`P.M15249 56–81` solves this by averaging

$$
v=\frac{1}{\#G}\sum_{g\in G} R_g y.
$$

Translation permutes the summands, so $v$ is fixed and belongs to $U$.
In the quotient every term represents the same class $[y]$, hence $[v]=[y]$. But $[v]=0$.
This explains why the invariant dimension is zero in both applications.

## C. The quotient of two zeta functions

`w778041` (`P.M13345 110–123`) uses `w070653` (`P.M19830 11–27`) to embed the tower $k\subseteq K$ in a common normal closure $M$.
By `P.M29580 42–49`, $H_K\le H_k$. Thus $U_{H_k}\subseteq U_{H_K}$.
`w224306` (`P.M13345 22–31`) takes the quotient

$$
V=U_{H_K}/U_{H_k},\qquad \chi_V=\pi_{H_K}-\pi_{H_k}.
$$

The fixed functions are constant and already lie in $U_{H_k}$. Applying the analytic input and adding $\mathcal L(\pi_{H_k},s)$ to $\mathcal L(\chi_V,s)$ gives the desired product identity after exponentiating.
`Statements.DedekindConjectureProvedC 8–32` contains several tactic alternatives. With the type of `w715011` in view, the order $k,K$ and symmetry of the equation suffice.

## E. Why the intersection factor has a plus sign

`w233032` (`P.M13345 125–142`) starts with $K_1,K_2$ in a number field $M_0$, passing to a Galois overfield $M$.
Write $H_i=H_{K_i}$, $J=\langle H_1,H_2\rangle$ and $I=H_1\cap H_2$.
`P.M86696 11–38` checks that the fixing subgroup of the compositum is $I$ and that of the intersection is $J$.
The second equality uses the Galois correspondence in $M$. The subgroup join means the subgroup generated by both subgroups, even when they do not commute.

`w237447` (`P.M13345 33–54`) takes

$$
V=U_I/(U_{H_1}+U_{H_2}).
$$

The denominator lies in $U_I$ and contains every constant function.
Trace additivity in `P.M81087 34–36` gives the character of the sum as $\pi_{H_1}+\pi_{H_2}-\pi_J$, since the intersection of the two subspaces is $U_J$.
Subtracting this from $\pi_I$ gives

$$
\chi_V=\pi_I+\pi_J-\pi_{H_1}-\pi_{H_2}.
$$

The term $\pi_J$ restores the overlap counted twice. Exponentiating the corresponding sum of series gives the four zeta factors.

**Check with a biquadratic extension.** Take $K_1=\mathbb Q(\sqrt2)$ and $K_2=\mathbb Q(\sqrt3)$ inside their compositum.
The group has order four, $I$ is trivial and $J=G$. At the identity the character equals $4+1-2-2=1$.
If instead $K_1\subseteq K_2$, the quotient space vanishes because the two spaces of coset functions are nested. In that case $f=1$ works.

### Returning to the algebraic closure

[The transport lemma](../EntryPoints/project-zeros/DedekindConjectureE.lean#L19-L36) matches ideals of each norm through a ring equivalence.
`Statements.DedekindConjectureProvedE 11–28` obtains norm preservation by comparing the finite quotient rings. This gives equality of the defining coefficients of both zeta functions.

[The normal closure argument](../EntryPoints/project-zeros/DedekindConjectureE.lean#L38-L59) takes the normal closure of $K_1K_2$ inside the given algebraic closure.
`Statements.DedekindConjectureProvedE 30–51` restricts both fields to this finite ambient field, applies the intermediate-field result and identifies both join and meet after lifting.
The first route in `Statements.DedekindConjectureProvedE 87–99` has the required types after reversing the equality.
The additional routes via subfields or complex embeddings are tactic alternatives. They impose no extra hypotheses.

## Line-anchored passage translation: the regrouping of the local series

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-zeros, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-zeros P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

The question is the analytic equality behind the first route above: the Dirichlet
series over `ℚ` of the induced class function equals the series over `K` of the
original one, for `Re s > 1`. The proof regroups one convergent sum along a map that forgets which prime of
`K` one came from, keeping only the rational prime below it and a power index.
Ramified primes are not excluded at any point. Residue degrees determine the index shift. The local Frobenius average
accounts for all lifts, including those at ramified primes.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w677200` | `P.M62316:82–84` | `theorem w677200 [Algebra K M] [IsGalois K M] (φ : Gal(M/K) → ℂ) {s : ℂ} (hs : 1 < s.re) : w258296 (K := ℚ) (w376962 (w229611 K M) (w303974 φ)) s = w258296 φ s` | the series over `ℚ` of the induced function equals the series over `K`: reading name `series_induction_eq` |
| `w258296` | `P.M82919:34–35` | `def w258296 (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ := ∑' vj, w365565 φ s vj` | the logarithmic Dirichlet series over `K`, summed over pairs (prime, index): reading name `artinLogSeries` |
| `w365565` | `P.M82919:30–32` | `def w365565 (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ := w008144 φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) / ((vj.2 : ℂ) + 1)` | one local term: Frobenius average at `(v, j+1)`, times the norm power, divided by `j+1` |
| `w008144` | `P.M82919:27–28` | `def w008144 (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ := (∑ᶠ x ∈ w856676 (L := L) v j, φ x.2) / ((w856676 (L := L) v j).ncard : ℂ)` | the average of `φ` over the Frobenius pairs at `(v, j)` |
| `w856676` | `P.M82919:23–25` | `{x \| x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧ ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}` | primes of `L` above `v` together with a Galois element acting as the `j`th Frobenius power modulo the prime |
| `w376962` | `P.M41277:20–21` | `noncomputable def w376962 (H : Subgroup G) (f : H → ℂ) (g : G) : ℂ := (Nat.card H : ℂ)⁻¹ * ∑ x : G, if h : x⁻¹ * g * x ∈ H then f ⟨x⁻¹ * g * x, h⟩ else 0` | induction of a class function from a subgroup `H` to the ambient group |
| `w229611` | `P.M82919:42–43` | `def w229611 : Subgroup Gal(L/ℚ) where carrier := {σ \| ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}` | the subgroup fixing `K` pointwise inside `Gal(M/ℚ)` |
| `w303974` | `P.M82919:74–75` | `def w303974 (φ : Gal(L/K) → ℂ) (h : w229611 K L) : ℂ := φ (w648734 h)` | `φ` read on the subgroup fixing `K`, through the identification of that subgroup with `Gal(M/K)` |
| `w979190` | `P.M62316:55–56` | `private def w979190 (vj : HeightOneSpectrum (𝓞 K) × ℕ) : HeightOneSpectrum (𝓞 ℚ) × ℕ := (v746011 vj.1, w775276 vj.1 * (vj.2 + 1) - 1)` | the regrouping map: rational prime below `v`, and power index `f_v (j+1) − 1` |
| `v746011` | `P.M62316:35–37` | `private def v746011 (v : HeightOneSpectrum (𝓞 K)) : HeightOneSpectrum (𝓞 ℚ) := ⟨v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)), ..., w716101 v⟩` | the rational prime below a prime of `K`, by contraction of ideals |
| `w924382` | `P.M62316:39–45` | `∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm v.asIdeal = Ideal.absNorm (v746011 v).asIdeal ^ f` | the norm of `v` is a positive power of the norm of the prime below it |
| `w775276` | `P.M62316:52–53` | `private def w775276 (v : HeightOneSpectrum (𝓞 K)) : ℕ := (w924382 v).choose` | the residue degree `f_v` of `v` over `ℚ`, chosen once and for all |
| `w411646` | `P.M62316:58–61` | `w979190 (v, j) = (p, m) ↔ v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ j + 1 ∧ Ideal.absNorm v.asIdeal ^ (j + 1) = Ideal.absNorm p.asIdeal ^ (m + 1)` | the fibers of the regrouping map, in norm terms |
| `w425004` | `P.M40476:16–22` | `w008144 (K := ℚ) (w376962 (w229611 K M) (w303974 φ)) p n / n = ∑ᶠ vj ∈ {vj \| vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧ Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n}, w008144 φ vj.1 vj.2 / vj.2` | the local identity over `ℚ`: induced Frobenius average equals the sum over `K`-primes in the fiber |
| `w133070` | `P.M24581:171–172` | `theorem w133070 (φ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) : Summable (w365565 φ s)` | the local series converges absolutely for `Re s > 1` |
| `w628934` | `P.M62316:21–25` | `private lemma w628934 {a b k n : ℕ} (h : a ^ k = b ^ n) (s : ℂ) : (a : ℂ) ^ (-((k : ℂ) * s)) = (b : ℂ) ^ (-((n : ℂ) * s))` | equal norm powers give equal complex powers |
| `w411799` | `P.M62316:15–19` | `private lemma w411799 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Ideal.absNorm v.asIdeal` | every nonzero prime ideal has norm at least `2` |

### The regrouping map and its fibers (`P.M62316:29–78`)

Every prime `v` of `K` contracts to a nonzero prime of `ℚ`. The contraction is
not the zero ideal because a nonzero element of the ideal is integral over `ℤ`
(`w716101`, `P.M62316:29–33`), and `v746011` (`P.M62316:35–37`) packages the
contraction as a rational prime. Its norm divides in the cleanest possible way:
`w924382` (`P.M62316:39–45`) gives `f ≥ 1` with
`absNorm v = absNorm (rational prime below v) ^ f`, by Mathlib's
`Ideal.absNorm_pow_inertiaDeg` with `f` the inertia degree. The positivity is
proved by contradiction. If `f = 0` then `absNorm v = 1`, contradicting
`w411799`. The chosen exponent is `w775276 v`, the residue degree of `v` over
`ℚ` (`P.M62316:52–53`).

The regrouping map is then

```lean
w979190 (v, j) = (v746011 v, w775276 v * (j + 1) − 1)        -- P.M62316:55–56
```

An index shift to `1`-based exponents hides inside it. Lemma `w411646`
(`P.M62316:58–78`) characterizes the fibers: `(v, j)` maps to `(p, m)` if and
only if `v` lies over `p` and
`absNorm v ^ (j + 1) = absNorm p ^ (m + 1)`. The backward direction uses
`w924382` and injectivity of positive powers (`Nat.pow_right_injective` at the
norm of the prime below, which is at least `2` by `w411799`). Since
`absNorm v = absNorm p ^ (w775276 v)` for `v` over `p`, the fiber condition
says `(m + 1) = w775276 v * (j + 1)`. Read in the other direction: the fiber
over `(p, m)` consists of the pairs `(v, j)` with `v` over `p` and
`w775276 v` dividing `m + 1`, with `j + 1` the quotient.

### The fiber identity (`P.M62316:85–171`)

The proof is organized around one identity, `key` at `P.M62316:85–88`: for
every rational pair `c = (p, m)`,

```lean
∑' b : w979190 ⁻¹' {c}, w365565 φ s b = w365565 (w376962 (w229611 K M) (w303974 φ)) s c
```

with the series on the left over `K` and the term on the right over `ℚ`. Fix
`(p, m)`. Membership in the fiber is `hmem` (`P.M62316:89–94`), which is
`w411646` restated for the preimage of the singleton.

**The fiber is finite** (`P.M62316:95–115`). The norm equation bounds both
coordinates. The prime `v` ranges over ideals of norm at most
`absNorm p ^ (m + 1)`, a finite set (`Ideal.finite_setOfPred_absNorm_le`),
pulled back along the injective identification of height-one primes with prime
ideals (`HeightOneSpectrum.ext`). The index satisfies
`j ≤ j + 1 ≤ 2 ^ (j + 1) ≤ absNorm v ^ (j + 1) = absNorm p ^ (m + 1)`, using
`absNorm v ≥ 2`. A product of two finite sets contains the fiber.

**Every term in the fiber has a common factor** (`P.M62316:116–126`). For
`b = (v, j)` in the fiber, unfolding `w365565` gives the Frobenius average
`w008144 φ v (j + 1)`, divided by `j + 1`, times
`(absNorm v : ℂ) ^ (-((j + 1) * s))`. By the fiber equation and `w628934`, that
complex power equals `(absNorm p : ℂ) ^ (-((m + 1) * s))`, which does not
depend on `b`. The cast bookkeeping between `((j + 1 : ℕ) : ℂ)` and
`(j : ℂ) + 1` is closed by `push_cast` and `ring`.

**The shift to positive exponents** (`P.M62316:127–161`). The local lemma
`w425004` is stated with the second index at least `1`, while the fiber is
indexed from `0`. The set equality `hS` (`P.M62316:127–142`) identifies the
`w425004` index set at `n = m + 1` with the image of the fiber under
`(v, j) ↦ (v, j + 1)`. The forward direction uses `j − 1` and
`Nat.sub_add_cancel` at the hypothesis `1 ≤ j`. The map is injective
(`hinj`, `P.M62316:143–148`). Then `h1` (`P.M62316:149–155`) turns the fiber
tsum into a finsum over the fiber set, using finiteness through
`tsum_eq_finsum` and `Set.support_indicator_subset`. Finally `h2`
(`P.M62316:156–161`) reindexes that finsum along the shift by
`finsum_mem_image`, applied to the injective map.

**Apply the local identity** (`P.M62316:162–171`). At line 162,
`hloc := w425004 φ p (m + 1) (by omega)` says that the induced Frobenius
average at `(p, m + 1)`, divided by `m + 1`, equals the finsum produced above.
The rewrite at line 163 uses `tsum_congr` for the common factor,
`tsum_mul_right` to factor it out, then `h1`, `h2`, and `← hS`. Rewriting
backwards with `hloc` replaces the finsum by the induced average divided by
`m + 1`. Unfolding `w365565` on the right and closing the cast arithmetic
gives exactly the right side of `key`. In the reading edition the facing lemma
is `averageFrobeniusValue_over_rational_prime`
(`Edition/P/Zeta/F/FrobeniusAverageOverRationalPrimes.lean:21`).

### Regrouping the sum (`P.M62316:172–175`) and ramified primes

Summability `w133070` (`P.M24581:171–172`) gives a `HasSum` for the series over
`K`. The Mathlib lemma `HasSum.tsum_fiberwise` regroups it along `w979190`:
the sum over `K`-pairs equals the sum over `ℚ`-pairs of fiber sums. Rewriting
the fiber function by `funext key` replaces each fiber sum by the induced
local term over `ℚ` (`P.M62316:173–174`). The tsum equality of that `HasSum`
is the theorem (`P.M62316:175`). The reading edition is
`series_induction_eq` at
`Edition/P/Zeta/I/InductionOfLocalFactorSeries.lean:87`.

Ramification never needs a separate case, for a structural reason. The
regrouping map is defined on all pairs `(v, j)`. Every prime `v` of `K` has a
rational prime below it (`v746011`, no exceptions), and every such `v` has a
residue degree `w775276 v ≥ 1` (`w924382`). A prime with residue degree above
`1` contributes to fibers at power indices divisible by that degree, with the
index `j` adjusted by the quotient. That is the fiber condition
`(m + 1) = w775276 v * (j + 1)` from `w411646`. Splitting into ramified and
unramified primes would only partition each fiber. The local side matches
this: `w425004` (`P.M40476:16–22`) assumes only `1 ≤ n`. Its statement sums
over all pairs `(v, j)` over `p` satisfying the norm equation, with no
unramified restriction, so ramified primes are already inside the average it
compares.

### Upstream results used here

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The local identity `w425004` (`P.M40476:16–22`, proof from line 23 to the end
  of that module). This is the one substantive arithmetic input: it compares
  Frobenius averages in `M` over `ℚ` with averages over `K`. Its statement is
  read and used exactly as quoted.
- Summability `w133070` (`P.M24581:171–172`), used at `P.M62316:172`. Its proof
  bounds the local terms by a summable majorant. That estimate is not traced.
- The contraction machinery inside `w924382`: Mathlib's
  `Ideal.absNorm_pow_inertiaDeg` (`P.M62316:44`) and the integrality argument
  in `w716101` (`P.M62316:32–33`) are used at their statements.
- The counting inside `w008144`: the average is over the Frobenius pairs
  `w856676` (`P.M82919:23–28`) in the extension `M/K`. How those pairs are
  counted is inside `w425004` and is not traced here.
- The induced class function algebra: `w376962` is used only at its definition
  (`P.M41277:20–21`). All manipulation of it happens inside `w425004`.
<!-- passage-translation:end -->

## Follow the sources

All numbered modules here are in `Arithmetic_part12of14.tar.gz`. With the archive in the repository root, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-zeros P.M13345 | cat -n
```

A useful next translation is `P.M15249 31–81`. Preserve the distinction between a fixed vector and a fixed class.
The regrouping in `P.M62316 82–175`, including ramified primes, is translated in the passage above.
