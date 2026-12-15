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

The [entry point](../EntryPoints/project-03/ErdosSzemeredi.lean#L44-L51)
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
`P.M64160 54–61` turns them into an existence claim called `v581810`.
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

The height used here is `logHeight₁` divided by $[F:\mathbb Q]$
(`P.M77800 45–49`). Set
$\rho=\sum_{q\in S}\Delta_q\log\mathrm Nq/[F:\mathbb Q]$.
`P.M23267 154–178` and `P.M23267 220–272` compare weighted local
closeness with the unit estimate, bound $\rho$, and hence bound the weighted
mean height of the ratios over large sets by some $H_0$.

Now fix $c_0$ in a large set. Division by $c_0$ is injective. The small-height
count allows at most half the set to have ratio height at most $8H_0+1$
(`P.M23267 108–135`). The large sets therefore contribute at least
$(8H_0+1)/2$ times their weight, hence at least $H_0+1/8$. This contradicts
the upper bound (`P.M23267 273–286`).

The parameters connecting the two arguments are $u=T_3(3\cdot10^8(n+1)^2+d)$,
$g=2000u^5$, $E=T_5(10^8(g+1)^3)$ and $R_0=2^{(E+2)^g}$.
`P.M23267 288–296` and `P.M23267 338–366` specialize the exclusion argument.
`P.M64160 92–97` records the tower comparisons that make $N_0$ sufficient.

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
