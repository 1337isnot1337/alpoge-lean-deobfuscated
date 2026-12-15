# Number-field abc through a relative bound and a binary cubic

The three estimates in `AbcInequalityFields` have two quite different sources. For the first two, **set the base field equal to $\mathbb Q$** in a relative inequality. For the third, **apply an estimate for squarefree binary forms to $XY(X-Y)$**. The second move explains both the radical in the statement and the shift of one in the exponent parameter.

This is a walkthrough of the Alpöge–Anonymous–Claude release. All module references are to `project-13` unless marked otherwise. The [reading edition](../EntryPoints/project-13/AbcInequalityFields.lean#L18-L57) renames the imported results. No new project build or independent verification of the underlying estimates is claimed here.

## What the three bounds say

For a number field $F$, let $d=[F:\mathbb Q]$, $D=\log|\operatorname{disc}F|/d$, and $L=1+\log d$. With $x\in F\setminus\{0,1\}$ put

$$
h=\frac{\operatorname{logHeight}_1(x)}d,\qquad
R=\frac1d\sum_{\substack{v\text{ finite}\\v(x)\ne1\ \text{or}\ v(x-1)\ne1}}\log N\mathfrak p_v.
$$

The valuations are multiplicative. The sum uses the absolute norm of each prime ideal, with each selected place counted once. These are `Statements.AbcInequalityFields 15–21`. Write $T_0(z)=z$ and $T_{j+1}(z)=2^{T_j(z)}$ as at lines 31–33. Let $\varepsilon_n=1/(n+1)$, with $n$ a natural number.

| Public definition | Lines | Bound |
| --- | --- | --- |
| `SharpInequalityAllDegrees` | 45–47, 57–58 | $h\le(1+\varepsilon_n)(R+D)+T_3(((d+3)!)^{80(d+1)}(n+2)^{d+1})$ |
| `SharpInequalityFixedDegree` | 68 | $h\le(1+\varepsilon_n)(R+D)+T_2(((d+3)!)^{160}(n+2)^2)$ |
| `InequalityFixedDegree` | 76–78 | $h\le(1+\varepsilon_t)R+C_t(D+L^{B_t})$, with $C_t=T_2(2^{16}(t+2))$ and $B_t=2^{2^{13}(t+2)}$ |

Both sharp bounds quantify over **every** $d,n$ and then every field whose degree is $d$. The name “fixed degree” does not restrict the second result to one chosen number field. In the third result $t$ and $F$ are quantified directly, and the coefficient of $D$ grows with $t$. The logarithmic dependence on the degree sits inside the error term.

The public conjunction at lines 82–85 is right-associated. In `Statements.AbcInequalityFieldsProved 7–22`, seven comparisons are by `rfl`. The `type_of%` expression identifies the statement with the conjunction of the three proof types. Lines 24–27 actually build the nested pair of proofs. The first term applies a theorem to an input. The second and third are direct references.

For project 13 use parts 11 and 12 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-13 P.M79240 | cat -n
python3 scripts/inventory.py --read . project-13 P.M11723 | cat -n | sed -n '37,69p'
```

## Why the first two constants survive specialization

In `P.M29007 6–12`, the relative bound over $F/k$ takes the form

$$
h\le(1+\varepsilon_n)(R+D)+C\left(
\frac{\log|\operatorname{disc} k|}{[k:\mathbb Q]}+
(1+\log[k:\mathbb Q])^E\right).
$$

For $k=\mathbb Q$ the bracket is $0+1^E=1$. The extension degree becomes the absolute degree of $F$. The hypothesis `hF` rewrites the denominator $[F:\mathbb Q]$ in $D$ to the explicit $d$ required by `P.M24050 9–11`. The radical and height remain those of $x$ in $F$. This operation specializes the base field while leaving the top field arbitrary. It does not invoke the [rational abc theorem](../RATIONAL_ABC.md).

* **First conjunct.** `P.M26645 22–35` supplies `w290036`, the second projection of a pair containing two relative estimates. `P.M79240 7–11` applies this input at $\mathbb Q$, rewrites the degree, and simplifies the discriminant and tower. With $Z=((d+3)!)^{80(d+1)}(n+2)^{d+1}$ the relative constants were $C=T_3(Z)$ and $E=T_2(Z)$. Only $C$ remains.
* **Second conjunct.** `P.M23062 54–56` supplies `w343941` to `w981245` in `P.M01979 7–15`. This time the relative constants are $T_2(U)$ and $2^U$, with $U=((d+3)!)^{160}(n+2)^2$. This is the relative theorem featured in [the companion guide](AbcInequalityRelative.md). The first conjunct uses a separate descent with different numerical estimates.

### Where the triple power of two comes from

Follow `P.M63413 134–145`. Its `main` first proves an estimate with recursively defined constants. The last line enlarges both constants by monotonicity. To see the source of the growth, write $a$ for the $d$ nonleading coefficients of the characteristic polynomial of multiplication by $x$ over $k$ (`P.M04379 164–166`).

1. A counterexample gives $h-R-D\ge h/(n+2)$ (`P.M65039 92–112`). The induction at lines 113–167 considers polynomial constraints through $a$ with $s$ free coordinates and a size bound $T_2(\ell)$. At $s=0$ a strict upper bound for the sum of coefficient heights plus $d$ contradicts the lower bound $h$ (`P.M04379 342–344, 365–368`).
2. At positive $s$, the relation obtained in `P.M46469 406–474` has the degree and coefficient-height bounds specified in `P.M04379 379–381`. With $W(\ell)$ denoting `w476793 d n ℓ`, its degree is at most $T_2(W(\ell))$ and its coefficient heights are at most $h/(Q+1)$. The proof chooses $Q$ using the next recursive coefficient (`P.M65039 145–156`). This lets it impose another equation, decrease $s$ by one, and update $\ell$ to $f(\ell)=W(\ell)+d+3$.
3. Start with all $d$ coordinates free and $\ell_0=d+n+2$ (`P.M65039 168–180`). Set $X=f^{\circ d}(\ell_0)$. In `P.M04379 383–389` the exponent is $T_2(X)$ and the coefficient is twice the recursive value `v075329 d n d (d+n+2)`. The induction estimates in `P.M65039 225–232, 263–269` bound that value by $T_3(X+d+13)$ and give
   $X\le(((d+3)!)^{76}(n+2))^d(d+n+2)$.
4. Lines 308–334 of `P.M65039` establish $X+d+13<Z$. The strict inequality leaves room for the factor of two in front of the recursive value. This yields the announced $T_3(Z)$ and $T_2(Z)$.

## Third conjunct · how the cubic sees the radical

`P.M30189 22–33` constructs an input `w282740`, applies `w205976` and rearranges the error term. To understand the mathematics, read the intervening implications backwards from `P.M11723 120–137`.

**Start with a general binary form.** For $G$ homogeneous of degree $q\ge3$ over $\mathcal O_F$, squarefree over $F$, define

$$
N_G(a,b)=\frac1d\sum_{v(G(a,b))<\max(v(a),v(b))^q}\log N\mathfrak p_v.
$$

The definition uses the integral valuations (`P.M57941 14–19`). The power of the maximum removes the effect of rescaling both coordinates. The estimate `w074723` in `P.M55066 28–40` takes $H\ge0$ with each coefficient's house at most $e^H$. For $b\ne0$, $G(a,b)\ne0$, and $x=a/b$, it says

$$
C(H+L^E+D)\le h\quad\Longrightarrow\quad(q-2-\delta)h\le N_G(a,b).
$$

**Choose the cubic.** In `P.M11723 37–60`, fraction-field surjectivity writes $x=a/b$ with $a,b\in\mathcal O_F$ and $b\ne0$. The exclusions on $x$ give $a\ne0$ and $a\ne b$. No coprimality assumption is needed. Take $G=XY(X-Y)$. Its nonzero coefficients are $1,-1$, so $H=0$ works (lines 16–35). Its three factors are squarefree and pairwise relatively prime over the field (`P.M42151 144–156`).

**Compare the supports.** If $v(x)=v(x-1)=1$, then $v(a)=v(b)=v(a-b)$. Thus $v(G(a,b))=\max(v(a),v(b))^3$, excluding that place from the strict test. Hence $N_G(a,b)\le R$. The proof also puts the support of $R$ inside the prime divisors of the nonzero product $ab(a-b)$, so both finite sums can be compared by inclusion (`P.M42151 69–121`).

**Recover the slope.** Below $C(L^E+D)$ the additive error alone covers $h$. At or above it, use $q=3$ and $\delta=1/(t+2)$. The parameter in `P.M11723 136–137` is deliberately $t+1$, because

$$
\left(1+\frac1{t+1}\right)\left(3-2-\frac1{t+2}\right)=1.
$$

Thus $(1-\delta)h\le N_G(a,b)\le R$ gives $h\le(1+\varepsilon_t)R$ in the large case (lines 60–69). The preliminary constants at `P.M55066 16–21` are enlarged in `P.M11723 217–219, 274–278, 288–293`. For $\ell=1488(t+2)$ the exponent is at most $2^{3\ell+83}\le B_t$, while the coefficient is bounded by $C_t$. This enlargement uses $D\ge0$ and $L\ge1$.

## Inside the binary-form estimate

The difficult implication is `w024765` at `P.M84219 72–249`. The proof assumes the large-height hypothesis and negates the lower bound for $N_G$. Here is where those assumptions enter.

* **Construct the data.** Lines 79–143 use the height threshold to control auxiliary sizes and replace $G$ by $G'(X,Y)=G(X-jY,Y)$ (`P.M09725 20–22`). Lines 151–165 use the small value of $N_G$ when establishing one of two numerical constraints on selected coordinates.
* **Keep one coordinate invertible.** Lines 172–237 check the hypotheses of a reduction result for auxiliary equations. Its content is in `P.M47063 26–44`. For a prescribed nonzero product of controlled size, it supplies a prime $p>k$ and a ring map $\sigma:\mathcal O_F\to W(\overline{\mathbb F}_p)$ under which that product is a unit. Here $k$ is a numerical cutoff. The Witt-vector type and residue field are given in `P.M47063 10` and `P.M13756 20`. In particular, the factor $\sigma(z_{\mathrm{inl}\,0})$ is a unit.
* **Force a contradiction.** At lines 238–249 the certificate supplies a transformed coordinate power belonging to the collection of polynomials guaranteed to evaluate to zero. The equality `hρ` transports that membership to the actual mapped equations. But evaluation of this transformed power at a unit is nonzero by `P.M47644 24–27` and `P.M70271 95–99`. This is where the choice of product matters.

See the line-anchored passage translation below for the statement and assumption setup and for the certificate close read line by line.

The reduction theorem and certificate are substantial inputs. One route into the former goes from `P.M30189 22–29` through `P.M23577 7–10` to `P.M74154 36–47`, where two **distinct** primes occur. The auxiliary prime there is bounded by $2J^{10}$. It has a different role from the final prime $p$ and from the degree $q$ of a binary form.

Part 4 of the same archive series offers a useful comparison with `project-02 P.M83202 77–83`. Its slope-one estimate implies the third bound simply by enlarging the coefficient of $D$ from $B_t$ to $C_t$. The public Fields wrapper uses the direct `project-13` proof described above.

## Line-anchored passage translation: statement, setup, and certificate close

<!-- passage-translation:start -->
The three phases above are traced at the level of their mathematical content.
What they omit is the exact logical skeleton: what is assumed, in what order,
with what names bound to what expressions, and how the final contradiction is
assembled term by term. This passage reads the two ends of `w024765`
(`P.M84219:72–249`, project-13): the statement and the first twenty lines of
the proof, and the last fourteen lines. The middle (construction and
invertibility checks, lines 92–235) is already traced in the bullets above and
is a black box here. Every citation `P.Mxxxxx:a–b` refers to lines `a–b` of
the original obfuscated module in project-13, recoverable byte-for-byte
(SHA-256 checked against the source inventory) with
`python3 scripts/edition.py --restore project-13 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w024765` | `P.M84219:72–78` | `theorem w024765 {e₀} (he : 1 ≤ e₀) (w184031 : w072961) (B : ℕ → ℕ) (s) (w187845 kf : ℕ → ℕ) (q n) (hq : 3 ≤ q) (w632393 : w316428 q s w187845 kf) (hB : w213642 ... B) : w074723 q (1 / (n + 1)) e₀ (w242830 B s w187845 kf q n)` | the binary-form implication: reading name `binary_form_bound_of_witt_vanishing` |
| `w072961` | `P.M84219:72–73` | hypothesis `(w184031 : w072961)` | the witness-system existence package: reading name `WitnessSystemExistence` |
| `w098952` | `P.M84219:81–83` | `obtain ⟨hgk, -, w810295, w053627, w062960, w795580, w367731, w356582, w492424⟩ := w098952 s (w187845 (w246861 s q n)) (kf (w246861 s q n)) 1 q n le_rfl hq` | supplies the nine data components the construction consumes |
| `hC` | `P.M84219:236–237` | `obtain ⟨p, hp, σ, w934598, hkp, w225853⟩ := hC z (w597723 r (w182598 q m) G' s₀ n₀ M) (w771717 r) (w752526 q s l m κ) τ γ _ w845335 w472424 w443195 w006960 w508389` | the certificate: prime `p`, map `σ`, unit product, and the vanishing-collection membership `w225853` |
| `hρ` | `P.M84219:244–247` | `have hρ : (fun i => MvPolynomial.map σ (w597723 ... i)) = w597723 ... (w328949 (σ (eval ![0,1] G')) θ) (σ s₀) (σ n₀) (σ M)` | transport of the mapped equations to the transformed data |

### The statement and setup (`P.M84219:72–90`)

The theorem is parametric in everything that the guide's phases consume.
`e₀ ≥ 1` sets the exponent scale. `w184031 : w072961` is the witness-system
existence package. `B : ℕ → ℕ` is the bound function, `s` the stage, and
`w187845, kf : ℕ → ℕ` the two parameter functions of the construction, with
profile hypothesis `w632393 : w316428 q s w187845 kf`. The degree satisfies
`hq : 3 ≤ q`. The size hypothesis `hB` is a `w213642` package at the cutoffs
`w187845 (w246861 s q n) + 1` and `max (w265872 q n ^ 2 + 11) (w187845 (w246861
s q n) + 1)`. The conclusion is `w074723 q (1 / (n + 1)) e₀ (w242830 B s
w187845 kf q n)`: the third bound with slope `1 / (n + 1)` and the assembled
constant. In the reading edition this is
`binary_form_bound_of_witt_vanishing` at
`Edition/P/NumberFields/C/ConstraintWeightsForBinaryFormRadicals.lean:77`.

The proof begins by introducing the field data and the putative counterexample
(`intro F _ _ G H hG hsq hH hHG a b hb hy w125360`, line 79), then negates the
conclusion (`by_contra hcon`, line 80) and unfolds `w242830` and `w131092` in
the threshold hypothesis `w125360` (line 81). The nine data components are
obtained from `w098952` at lines 81–83 with arguments
`s, w187845 (w246861 s q n), kf (w246861 s q n), 1, q, n`. Then the proof binds
the abbreviations used throughout the middle: `l := w246861 s q n`,
`m := w187845 l`, `κ := kf l`, `r := w265872 q n`, `k := w160667 s m κ 1 q n`,
`Q := B k`, the explicit constant
`Φ := 100 * (q + r) ^ 5 * (3 * w701306 q s l m + 9 + Q) + Q` (line 89), and
`hgt := ht ((a : F) / b)`, the height of the putative counterexample ratio
(line 90). Everything after this is the construction traced in the bullets
above, ending with the numerical verification that closes the
invertibility hypotheses at lines 228–235.

### The certificate close (`P.M84219:236–249`)

Line 236 applies the certificate `hC` to the auxiliary equations
`w597723 r (w182598 q m) G' s₀ n₀ M`, the side data `(w771717 r)`,
`(w752526 q s l m κ)`, and eight further components (`τ γ _ w845335 w472424
w443195 w006960 w508389`). It returns the prime `p`, the ring map `σ`, the
unit statement `w934598` for the prescribed product, the cutoff bound `hkp`,
and `w225853`, membership of the transformed coordinate data in the vanishing
collection. Line 238 splits the unit product with `IsUnit.mul_iff` after
`map_mul`, and line 239 destructures it into its factors: `us`, `un` (the two
unit factors), `w338154`, `w026888` (the factor that will matter), `w371046`,
and `w552569`. Line 240 obtains `θ` with `hθ` and the evaluation identity
`w628723` from `w948340`, applied to `σ (eval ![0, 1] G')`. Lines 241–243
obtain `E` with `hE` from `w851393.w944140`, the certificate's transformed
power statement, fed `w632393 l`, `w367731`, `w356582`, `p`, `hkp`, the mapped
data `σ (eval ![0, 1] G'), θ, σ s₀, σ n₀, σ M`, and the unit data
`w371046 hθ us un w338154` with the weight side condition
`(fun x => (hwt x).2.2)`. Lines 244–247 prove `hρ` by `funext` and rewriting
with `w592411` and `w628723`: mapping by `σ` the original auxiliary equations
gives exactly the equations built from the transformed data. Line 248 rewrites
`hE` backwards along `hρ`, and line 249 closes by
`w308051 p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) w026888
(w225853 _ hE)`: the nonzero-evaluation lemma applied to the unit factor
`σ (z (inl 0))` (that is `w026888`) against the vanishing membership
`w225853 _ hE`. This is the formal content of the guide's third bullet: the
evaluation of the transformed power at the unit is nonzero, by
`P.M47644 24–27` and `P.M70271 95–99` inside `w308051`, exactly contradicting
the membership supplied by the certificate.

### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The middle of the proof (`P.M84219:92–235`): the construction of `G'`, the
  two numerical constraints, and the invertibility-hypothesis verification
  ending at lines 228–235. Already traced in the guide bullets above.
- The packages `w072961`, `w316428`, `w213642`, `w074723`, `w242830`, and
  `w131092`. Used at their types only.
- The components `w098952`, `hC`, `w948340`, and `w851393.w944140`, including
  the definition of the vanishing collection behind `w225853`.
- The nonzero-evaluation lemma `w308051` and the transport components
  `w592411`, `w628723` (the latter obtained at `P.M84219:240`).
<!-- passage-translation:end -->
