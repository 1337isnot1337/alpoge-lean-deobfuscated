# Effective Shafarevich for curves

The [entry point](../EntryPoints/project-02/EffectiveShafarevich.lean#L15-L21) gives a plane equation over the original number field. The main step is to replace a spanning family of functions by another whose multiplication coefficients have smaller heights. A separate projection argument turns the improved family into two generators and one equation.

This guide follows project 02 of the Alpöge–Anonymous–Claude source. The references are to original line numbers. It records a reading of the argument without a new Lean build or independent verification.

## What the bound controls

Let $C/F$ be a smooth proper geometrically integral curve of genus $g\ge2$ over a number field of degree $d$. Let $S$ be **any** finite set of finite primes of $F$ outside which $C$ has good reduction. Put

$$
b=g+d,\qquad n=8g-8,\qquad
D(S)=1+\frac{1}{d}\sum_{\mathfrak p\in S}\log N\mathfrak p
+\log|\operatorname{disc}F|.
$$

Only the prime sum is divided by $d$. There are $u,v\in K=F(C)$ and an irreducible polynomial $P\in F[X,Y]$ such that

$$
F(u,v)=K,\qquad P(u,v)=0,\qquad \deg_{\rm tot}P\le n,
$$

$$
\sum_{\alpha\in\operatorname{supp}P}
\frac{\operatorname{logHeight}_1(P_\alpha)}{d}
\le \operatorname{ack}(28,b+5)\,D(S).
$$

The sum treats the coefficients separately. Rescaling an equation can affect it. The conclusion is existential and concerns the function field. The plane curve can have singularities, and the statement requires neither a rational point on $C$ nor a good integral plane equation outside $S$ (`Statements.EffectiveShafarevich 15`, `Statements.EffectiveShafarevich 25–30` and `Statements.EffectiveShafarevich 93–100`).

For example, for a genus-two curve over $\mathbb Q$ with good reduction away from $2,3$, the degree bound is $8$ and the sum is bounded by $\operatorname{ack}(28,8)(1+\log 6)$. The theorem supplies no count of isomorphism classes in this conclusion.

## From a smooth model to a function field

The public genus is the dimension of the intersection, over the points of $C$, of the spaces spanned by $a\,du$ for $a,u$ in the local ring. Good reduction at a prime means a smooth proper scheme over its valuation ring whose generic fiber is identified by a pullback square (`Statements.EffectiveShafarevich 42–57` and `Statements.EffectiveShafarevich 67–81`).

`Statements.EffectiveShafarevichDefinitions 12–37` converts between the two curve structures and checks the height, plane model and conductor definitions. Follow `Statements.EffectiveShafarevichProved 1–4` to `P.M01366 7`. There are two inputs.

* **Transfer of geometry.** `P.M38697 181` supplies the results collected at `P.M65371 172–189`. In `P.M07611 48–72` the proof extends constants to $\overline F$, producing a field $L$ in a pushout with $K$ and $\overline F$. It identifies its genus and transports reduction at each prime outside $S$. A reduction includes a function from $K$ whose residue stays transcendental and preserves the degree of the associated extension. It also preserves genus, and residues from $K$ generate the reduced field over its new constants (`P.M87205 40–56` and `P.M87205 80–83`).
* **A bound for that field data.** `P.M11876 20–27` asks for the plane model over $F$ with generators in $K$, even though the hypotheses involve $L$. `P.M35885 28–35` gives the factor $\operatorname{ack}(28,b+5)$.

One subtlety in the transfer is the genus comparison. For a nonconstant $\phi$ and sufficiently large $m$, a space of functions integral over $k[\phi]$ and, after division by $\phi^m$, integral over $k[\phi^{-1}]$ has dimension $m[L:k(\phi)]+1-g$ (`P.M37681 13–18`). `P.M07611 14–46` identifies this space with the divisor space for $m$ times the pole divisor of $\phi$. Comparing the two large-degree dimension formulas identifies the genera.

See the line-anchored passage translation below for the identification read in full.

### Line-anchored passage translation: identifying the two dimension formulas

<!-- passage-translation:start -->
The genus comparison is the theorem `w985665` at `P.M07611:14–46`
(project-02): if `L` has Riemann-Roch genus `g` in the sense of `w782387`,
then the chart genus of `L` equals `g`. The proof identifies the pole-power
space of `w146028` with a divisor space, applies the Riemann-Roch dimension
formula to the divisor space, and compares constants. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-02, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-02 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

#### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w146028` | `P.M37681:13–15` | `def w146028 (φ) (m) : Submodule k K := span k {f \| IsIntegral (adjoin k {φ}) f ∧ IsIntegral (adjoin k {φ⁻¹}) (f / φ ^ m)}` | functions integral over `k[φ]`, and after division by `φ^m` integral over `k[φ⁻¹]`: reading name `polePowerSpace` |
| `w782387` | `P.M37681:17–20` | `def w782387 (g) : Prop := (∃ φ ∉ k) ∧ ∀ φ ∉ k, Transcendental k φ ∧ FiniteDimensional k⟮φ⟯ K ∧ ∀ᶠ m in atTop, finrank k (w146028 k φ m) + g = m * finrank k⟮φ⟯ K + 1` | Riemann-Roch genus `g`: reading name `HasRiemannRochGenus` |
| `w985665` | `P.M07611:14–46` | `theorem w985665 (w739279) (h : w782387 k L g) : w563048.V.w236986 k L = g` | the chart genus equals the Riemann-Roch genus: reading name `genus_eq_of_has_genus` |
| `w169090` | `P.M07611:35` | `eq : w146028 k φ m = w169090 (m • (w269440 k φ)⁻)` | the divisor space for `m` times the pole divisor of `φ`, at the `ℚ`-divisor `w269440 k φ` |

#### The identification (`P.M07611:14–46`)

Fix `φ` transcendental over `k` with `L` finite over `k ⟮φ⟯`, and `m` large
enough for the dimension formula in `w782387` and for the divisor-space
formula `hN` (`P.M07611:22–26`). The degree of the pole divisor is
`m * finrank k⟮φ⟯ L` (`deg`, line 28, by `w674317`). The key step is the space
identity `eq : w146028 k φ m = w169090 (m • (w269440 k φ)⁻)` (line 35). A
function `f` lies in the divisor space exactly when at every place `P` its
valuation is at most `exp` of the divisor evaluated at `P` (`key`, lines
29–34, translating between valuation subrings and absolute values). For the
pole divisor, that bound is `max 1 (valuation φ)^m` raised appropriately:
integrality over `k[φ]` controls the places where `φ` is small, and
integrality of `f / φ^m` over `k[φ⁻¹]` controls the places where `φ` is
large. The two inclusions are the two directions of `ext f` at lines 36–44:
one direction feeds the integrality hypotheses into `key`. The other splits
into the trivial valuation and a prime place `P.1.valuationSubring`, and
applies `key` backwards. The integrality-to-divisor translation inside
`w739279` (the chart package hypothesis) is a black box here.

Then the arithmetic closes in four lines (lines 45–46 plus the final `omega`
at the end of the proof): the divisor-space dimension formula `hN` at degree
`m * finrank` says the divisor space has dimension
`(m * finrank) − (genus of the chart) + 1` in the normalization of `hN`; the
pole-power formula from `w782387` says the same space, rewritten by `eq`, has
dimension `(m * finrank) + 1 − g`. The rewrite `rw [deg, v750528, ← eq] at
this` identifies the two left-hand sides, and `omega` cancels the common
terms to give `w236986 k L = g`. This is the precise sense of the guide's
sentence: comparing the two large-degree dimension formulas identifies the
genera. The same comparison, applied to both fields in the transfer, is what
`genus_eq_of_has_genus` is used for at
`Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean:20`.

#### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The chart package hypothesis `w739279` and its integrality translations
  (`P.M07611:36–37`), including `w459524` and `w394388`.
- The divisor-space dimension formula `hN` and the normalization component
  `v750528` (`P.M07611:45–46`).
- The divisor `w269440 k φ`, the place machinery `v921748`, `w866371`,
  `w719894`, `w621130`, and the valuation-absolute-value comparison
  `Valuation.isEquiv_valuation_valuationSubring`. Used at their types only.
- The definition of the chart genus `w563048.V.w236986` itself. Only the
  equality to `g` is read here.
<!-- passage-translation:end -->

## A family whose products have controlled coefficients

Here is the path through `P.M89177 30–41`. First enlarge $S$ to $S'$ by adding primes dividing $c!$, where $c=8n^4$. Outside $S'$ all integers from $1$ through $c$ are units locally. The cost is

$$
D(S')\le (1+\log(c!))D(S)
$$

by `P.M97651 16` and `P.M08139 51–65`.

Choose a transcendental $x\in K$. Write $V_j$ for the space in $K$ obtained by pulling back the divisor space for $j\,\operatorname{div}(dx)$ in $L$. This is the description of regular $j$-differentials by their coefficients relative to $(dx)^j$ (`P.M77348 24–37` and `P.M28183 16–22`). The proof uses $V_4$, of dimension $7(g-1)$, with a family $e$ of length $(d+1)7(g-1)$. It starts from a basis, chooses local generators agreeing with that basis away from finitely many primes, then constructs a single spanning family matching the required local modules outside $S'$ (`P.M74425 49–78` and `P.M74425 104–117`).

The assertion about $e$ at height $J$ has three parts (`P.M54927 69–91` and `P.M44847 29–31`).

1. Its $F$-span is $V_4$.
2. There is a single linearly independent family $(b_j)$ in $K$ such that each product of $n$ members of $e$, repetitions allowed, can be written $\sum_j T_j b_j$ with each $T_j\in F$ of absolute logarithmic height at most $J$.
3. At each prime outside $S'$ the local span agrees with the prescribed module of integral sections.

The initial construction supplies some $J$. An estimate independent of that first choice is essential.

## Why halving works

Write $H^{[i]}$ for $i$-fold iteration of a function $H$ and $D'=D(S')$. The input `P.M84485 55–57` takes a sufficiently large $J$ and gives lattice and norm estimates at scale $J/m$. These involve both $V_4$ and $V_{4n}$. In particular multiplication sends the product of $n$ elements of the first lattice into the second, with a corresponding norm inequality at infinity (`P.M54927 93–103`).

This input comes from `P.M49663 37–68`. Its arithmetic hypothesis includes a bound on the negative sum of local logarithms of selected nonzero values. The selection may vary with the place. Under the polynomial and height hypotheses the sum is strictly less than $J/s$ (`P.M43401 11–14` and `P.M56052 13–23`). The passage from those hypotheses to the lattice estimates is a substantive input to the descent.

In `P.M07251 63–98` take the starting index $i=0$ and write $H$ for its growth function. Set $C_0=H^{[20]}(b)$ and choose $m=4C_0$. For $J\ge H^{[24]}(b)D'$ the estimates apply and $4C_0D'\le J$. Converting the lattices back to generators (`P.M07251 19–25`) costs at most

$$
C_0\left(\frac{J}{4C_0}+D'\right)
=\frac J4+C_0D'\le\frac J2.
$$

Consequently a family exists at or below the threshold. The elementary argument at `P.M26877 12–34` observes that otherwise all the heights $J_0/2^k$ would still exceed a fixed positive number. The version passed to the projection step allows the larger bound $H^{[30]}(b)D'$.

## Projecting to the plane and paying for the constants

Take three linear combinations $s_0,s_1,s_2$ of the improved family, using integer coefficients in $[0,c]$. The two generators are $u=s_1/s_0$ and $v=s_2/s_0$. `P.M51870 118–135` constructs two triples with complementary local properties. The final extraction uses the first. Its monic equation in $Y$ has degree $[K:F(u)]=n$, and each nonzero coefficient of $X^iY^j$ satisfies $i+j\le n$ (`P.M09964 17–18`, `P.M09964 27–28`, `P.M09964 61–73`, `P.M09964 89–91` and `P.M51870 85–105`).

After substituting $u$ the equation is the minimal polynomial of $v$ over $F(u)$. Monicity gives irreducibility back in $F[X][Y]$. The conversion to a two-variable polynomial bounds the support by $(n+1)^2$ and multiplies the individual height bound by that number (`P.M36390 38–75`). The estimate in `P.M47186 19–42` allows $H^{[37]}(b)\max(1,J)$ per coefficient before this multiplication.

To see where the final index comes from, define $\mathcal J(H)(t)=H^{[H^{[99]}(t)]}(t)$ as in `P.M51105 9–11`. Starting with the auxiliary function in `P.M51912 92–93`, the proof uses eight applications of $\mathcal J$ for the arithmetic input (`P.M78841 91–94` and `P.M12818 68`), nine more to reach $H$ for the lattice estimates, and six more for the model, including the cost of $S'$ (`P.M46729 11–14` and `P.M89177 42–57`). `P.M17739 6–8` bounds all 23 applications together by $\operatorname{ack}(28,b+5)$. The last step keeps the same equation and increases the permitted height using nonnegativity of $D(S)$.

To follow the assembly in [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4, use the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-02 P.M89177
python3 scripts/inventory.py --read . project-02 P.M89177 | cat -n | sed -n '30,57p'
```
