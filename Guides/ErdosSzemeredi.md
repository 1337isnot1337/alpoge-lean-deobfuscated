# Erdős–Szemerédi over number fields

The first bound uses three sets. The second uses one set repeatedly.
The connection is easiest to see by asking what happens if both the sums
and products grow too slowly. Their slow steps can happen at **different**
times. The first bound has exactly the freedom to handle this.

## The two claims

Let $T_0(x)=x$ and $T_{j+1}(x)=2^{T_j(x)}$. Let $d,n$ be natural numbers,
$F$ any number field with $[F:\mathbb Q]\le d$, and $\varepsilon=1/(n+1)$.
See `Statements.ErdosSzemeredi 29–31` and `Statements.ErdosSzemeredi 43–54`.

**Three sets.** Take nonempty finite $A,B,C\subset F$ with $0\notin A$
and $0\notin C$. Zero is allowed in $B$. For any natural number $N$
bounding all three sizes from above and satisfying
$N\ge N_0(d,n)=T_9(10^9(n+1)^2+d)$, at least one strict inequality holds.

$$
|A+B|>|A||B|N^{-\varepsilon}
\qquad\text{or}\qquad
|A C|>|A||C|N^{-\varepsilon}.
$$

The threshold is on $N$. The sets need not have equal sizes or individually
exceed that threshold. A larger $N$ weakens both lower bounds.

**Many terms.** For any natural $h\ge2$ and any nonempty finite $A\subset F$,
including sets containing zero, let $S_j$ and $P_j$ be all sums and products
of $j$ entries of $A$. Then

$$
|A|^{h-\varepsilon}
\le T_9(10^9h^4(n+1)^2+d+1)\max(|S_h|,|P_h|).
$$

Here the tower is a multiplicative constant. There is no size threshold.
The tuple images in `Statements.ErdosSzemeredi 17–21` permit repetitions and
count each output once. For $A=\{0,1,2\}$, $S_2=\{0,1,2,3,4\}$ and
$P_2=\{0,1,2,4\}$. The value $4$ uses the same input twice in each operation.

The [entry point](../EntryPoints/project-03/ErdosSzemeredi.lean#L43-L50)
pairs two imported proofs. Compare `Statements.ErdosSzemeredi 60–61` with
`Statements.ErdosSzemerediProved 4–21`. Both come from one theorem in
`P.M05309 18–26`, assembled in `P.M64160 99–119`.

## From three sets to many terms

First assume $0\notin A$, put $a=|A|$, and suppose $a\ge M$ where
$M=N_0(d,n')$ and $n'=h^2(n+1)-1$. In this regime the proof gets the
many-term bound with constant **one**.

Suppose instead that both sizes at step $h$ are below $a^{h-\varepsilon}$.
For either sequence of sizes $f(j)$, we have $f(1)=a$. If every step
multiplied the size by more than $a^{1-\varepsilon/h}$, induction would give

$$
f(h)\ge a^{h-(h-1)\varepsilon/h}\ge a^{h-\varepsilon}.
$$

Thus there are $1\le j,k<h$ with

$$
|S_{j+1}|\le a^{1-\varepsilon/h}|S_j|,
\qquad |P_{k+1}|\le a^{1-\varepsilon/h}|P_k|.
$$

This is the induction and contrapositive in `P.M41827 68–93`.
Apply the first theorem with $B=S_j$, $C=P_k$, $N=a^h$ and parameter $n'$.
Tuple counts bound all three sizes by $N$, and a product of nonzero elements
is nonzero. The loss is exactly

$$
N^{-1/(n'+1)}=(a^h)^{-\varepsilon/h^2}=a^{-\varepsilon/h}.
$$

Since $A+S_j\subseteq S_{j+1}$ and $A P_k\subseteq P_{k+1}$, both strict
alternatives are impossible (`P.M41827 95–136`).

For general $A$, remove zero. If fewer than $M$ elements remain, $|A|\le M$
and the maximum of the two image sizes is at least one. Otherwise the remaining
set has at least half the original size and its two images lie inside the
corresponding original images. A single constant $(2M)^h$ covers both cases
(`P.M41827 138–209`). The fourth power of $h$ comes from squaring
$n'+1=h^2(n+1)$. `P.M38159 122–141` absorbs the outer power and factor
of two by adding one inside the ninth tower.

## Why small sum and product sets conflict

The harder implication runs through number-field heights. In `P.M64160 99–115`,
negating the disjunction gives two simultaneous upper bounds. The bridge
`P.M64160 54–61` turns them into the existence claim
[`LocalConcentration`](../Edition/P/Consequences/E/EntropySumProductStateDefinitions.lean#L116-L125)
(`v581810`).
The proof in `P.M37201 142–158` builds a finite set of primes containing the
supports of $A$ and $C$ and applies the preceding selection estimates.

Here is what that existence claim means (`P.M77800 110–119`). There are
nonempty finite sets $\Gamma\subset F^\times$ with nonnegative weights summing
to one, a finite prime set $S$, and positive integers $\Delta_q$ for $q\in S$.

* Ratios of two members of the same $\Gamma$ are units outside $S$. At every
  infinite place the absolute values within a set differ by a factor below two.
* Sets of size at least $R_0$ carry at least a quarter of the weight.
* At each $q\in S$, the weighted mean absolute deviation of the orders from
  integer centers depending on $q,\Gamma$ is at most $u\Delta_q$. In the large
  sets the weighted fraction of ordered pairs $(c_0,c)$ with $c=c_0$ or
  $3\,\mathrm{ord}_q(c/c_0-1)\ge\Delta_q$ is at least $1/u$. The fraction
  uses $|\Gamma|^2$ within each set and the original weights across sets.

`P.M64160 63–87` lists the arithmetic inputs used to rule this out. They
bound the number of elements of small height, the proportion of tuples with
a small polynomial relation, and how often units can be close to one at
the primes of $S$. “Small” in `P.M51105 19–26` means a nonzero integral
polynomial of total degree at most $E$ and sum of absolute coefficients at
most $2^E$. The unit estimate requires the absence of such a relation on
the specified tuple, including the auxiliary element.

### How the proof bounds the heights of ratios

The height used here is `logHeight₁` divided by $[F:\mathbb Q]$
(`P.M77800 45–49`). Set
$\rho=\sum_{q\in S}\Delta_q\log\mathrm Nq/[F:\mathbb Q]$.
For each large set, average the height of $c/c_0$ over its ordered pairs.
Sum these averages with the original weights of the large sets. The
[first bound](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L18-L25)
on this sum is $H_1=\log 2+2K_1\rho$, where
[the application](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L343-L345)
takes $K_1=u$ and $\kappa=1/u$. The difficulty is that $\rho$ still
depends on the primes and the depths $\Delta_q$.

In the [exclusion argument](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L142-L156)
(`P.M23267 137–272`),
the letters $A,B,C$ now denote real numbers. In the unit estimate, $A$
is the coefficient of $T$, $C$ is `coeffSum2` and $\delta=\kappa^2/(384K_1)$
denotes the local `ε`.
Here $r$ bounds the field degree, $k$ bounds the number of units $u_j$
and $D$ controls the proportion of exceptional tuples. The proof
[sets](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L168-L176)
$T=8H_1/\kappa$ and $B=r\rho+(A+\delta k)T+C$.
[Comparing weighted closeness](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L224-L244)
with the [unit estimate and its two errors](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L184-L215) gives

$$
\frac{k\kappa\rho}{3}\le B+
\frac{k\rho}{3}\frac{D+k}{R_0}+\frac{2k\rho}{3T}H_1.
$$

The [last term](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L245-L255)
equals $k\kappa\rho/12$ by the choice of $T$. The preceding term is
at most as large since $(D+k)/R_0\le\kappa/4$.
This leaves $k\kappa\rho/6\le B$.

Now [expand $B$](../Edition/P/Consequences/R/RatioHeightsAndValuationObstruction.lean#L256-L277).
The choice of $k$ gives
$r+16AK_1/\kappa\le k\kappa/8-1$, and $\delta kT$ adds $k\kappa/24$
to the coefficient of $\rho$. The total is at most $k\kappa/6-1$.
Subtracting leaves $\rho\le 8(A+\delta k)\log 2/\kappa+C=\rho_1$.
Thus the weighted sum is at most $H_0=\log 2+2K_1\rho_1$.

Now fix $c_0$ in a large set. Division by $c_0$ is injective. The small-height
count allows at most half the set to have ratio height at most $8H_0+1$
(`P.M23267 108–135`). The large sets therefore contribute at least
$(8H_0+1)/2$ times their weight, hence at least $H_0+1/8$. This contradicts
the upper bound (`P.M23267 273–286`).

The parameters connecting the two arguments are $u=T_3(3\cdot10^8(n+1)^2+d)$,
$g=2000u^5$, $E=T_5(10^8(g+1)^3)$ and $R_0=2^{(E+2)^g}$.
`P.M23267 288–296` and `P.M23267 338–366` specialize the exclusion argument.
`P.M64160 92–97` records the tower comparisons that make $N_0$ sufficient.

See the line-anchored passage translation below for the counting lemma and the closing contradiction read in full.

## Line-anchored passage translation: half the pairs have large ratio height

<!-- passage-translation:start -->
Two steps close the exclusion argument `w506289` (`P.M23267:137–286`,
project-03): a counting lemma `w850898` at `P.M23267:98–135`, and the final
four lines at `P.M23267:271–286` where the excluded configuration contradicts
itself. The unit estimate and the weighted closeness comparison in between
(lines 142–270) are black boxes here, already traced in the guide above.
Every citation `P.Mxxxxx:a–b` refers to lines `a–b` of the original
obfuscated module in project-03, recoverable byte-for-byte (SHA-256 checked
against the source inventory) with
`python3 scripts/edition.py --restore project-03 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w850898` | `P.M23267:98–135` | `theorem w850898 (Γ) (H) (M) (h0 : 0 ∉ Γ) (hΓ : Γ.Nonempty) (hM : ∀ U, (∀ x ∈ U, v818239 x ≤ H) → #U ≤ M) (hΓ2 : 2 * M ≤ #Γ) : H / 2 ≤ (∑ c₀ ∈ Γ, ∑ c ∈ Γ, v818239 (c / c₀)) / (#Γ) ^ 2` | reading name `half_height_le_mean_ratio_height` |
| `v818239` | `P.M23267:100–101` | `v818239 x` (normalized log height) | the guide's ratio height `logHeight₁ x / [K : ℚ]` |
| `w506289` | `P.M23267:137–286` | `theorem w506289 (r) (κ K₁ A ε coeffSum2) (k E M D R₀) (hSU ...) (hM ...) (hD ...) ... : ¬ v581810 K κ K₁ R₀` | reading name `exclude_valuation_configuration` |

### The counting lemma (`P.M23267:98–135`)

Fix `c₀ ∈ Γ`. Division by `c₀` is injective (`Set.InjOn`, lines 108–111)
since `c₀ ≠ 0` (`0 ∉ Γ`). Hence the image of the filtered set
`{c ∈ Γ | height (c / c₀) ≤ H}` under division by `c₀` is a set of that same
cardinality, all of whose elements have height at most `H`. The count
hypothesis `hM` bounds it by `M` (`w740289`, lines 107–113). This is the
guide's sentence: at most half the set can have `height (c / c₀) ≤ H`, since
`2M ≤ #Γ`.

The remaining `c` therefore have ratio height strictly above `H`. Splitting
the sum at the filter (lines 114–122) and bounding each large term below by
`H` gives `(Γ − M) * H` below the sum over `Γ × Γ` for this fixed `c₀`
(`w657095`, `w220781`). Summing over all `c₀` and dividing by `#Γ ^ 2`
(lines 126–135) yields the mean ratio height at least `H / 2`. Note the
lemma is applied in the guide with `H := 8H₀ + 1`, giving mean at least
`(8H₀ + 1) / 2`, of which the guide uses the weaker form `H₀ + 1/8` after
weighting.

### The closing contradiction (`P.M23267:271–286`)

`w974735` (lines 271–275) records the upper bound: the weighted mean ratio
height over large sets `cls` is at most `H₀`, from `w238452.trans` and the
bound `w794749` at the cost of `2K₁ ≥ 0`. `w800715` (lines 276–283) records
the lower bound: for each large `Γ`, the counting lemma applied with
`H := 8H₀ + 1`, count bound from `hM` (the small-height count at height
`8H₀ + 1` supplied through `hU`-side data `w305649`), gives mean at least
`(8H₀ + 1) / 2`, weighted by `wt Γ ≥ 0` (`w169137`). `w376869` (lines
284–285) uses that the large sets carry total weight at least `1/4`
(`w619423`), so the weighted mean is at least `(8H₀ + 1) / 2 * (1/4)`.
Together with `w974735`, `linarith` at line 286 closes: `(8H₀ + 1) / 8 ≤ H₀`
is false. This is the guide's contradiction, with the weight `1/4` explicit.

### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The height function `v818239` and its nonnegativity `Height.zero_le_logHeight₁`
  at `P.M23267:102`. Used at its type only.
- The unit estimate and weighted closeness comparison inside `w506289`
  (`P.M23267:142–270`), including the definitions `T`, `B`, `H₀`, `ρ₁`.
- The weight facts `w619423` (total weight of large sets at least `1/4`) and
  `w169137` (weights nonnegative), and the count transfer `w305649`.
<!-- passage-translation:end -->

## Reading the source

References give inclusive lines in the Alpöge–Anonymous–Claude archive
`project-03`. Use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-03 P.M41827
python3 scripts/inventory.py --read . project-03 P.M41827 | cat -n | sed -n '95,136p'
```

Compare [Polynomial values](PolynomialValues.md) for another image count and
[Four-term equations](FourTermEquation.md) for a different use of prime
valuations and heights. This source reading does not independently verify the
imported estimates. No Lean rebuild was run.
