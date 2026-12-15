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

### Why the two genus formulas agree

<!-- passage-translation:start -->
The reduction uses [`genus_eq_of_has_genus`](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L20-L52)
twice, once for each field in the comparison at
[the end of the base change argument](../Edition/P/Curves/S/ShafarevichReductionToGeometricData.lean#L62-L70).
Here is the proof in project 02, `P.M07611:14–46`.

Let $k$ be algebraically closed and $L$ a field over $k$. The theorem
assumes `w739279 : w508443` (properties of integral closure in the two
charts) and the [genus condition](../Edition/P/GeometricBounds/F/FunctionFieldDifferentialBounds.lean#L19-L24)
`w782387 k L g`. The latter supplies a nonconstant $\phi\in L$, proves it
transcendental and gives $d=[L:k(\phi)]<\infty$. For all sufficiently large
$m$ it gives

$$
\dim_k V_m+g=md+1,
$$

where $V_m$ is the **span** of the functions $f$ integral over $k[\phi]$
for which $f/\phi^m$ is integral over $k[\phi^{-1}]$ (`P.M37681:13–18`).

The other definition of genus uses [the dimension of a divisor space](../Edition/P/AdditionalResults/F/FunctionFieldPlacesDivisorsAndMorphisms.lean#L59-L62).
If $D$ has sufficiently large degree, it gives
$\dim_k L(D)+g_{\rm div}=\deg D+1$.
[The genus theorem](../Edition/P/AdditionalResults/F/FunctionFieldGenusAndDivisorSpaces.lean#L159)
supplies a threshold for this formula. Choose one $m$ large enough
for both calculations (lines 17–20). The divisor
$D=m\,\operatorname{div}(\phi)^-$ has degree $md$ (line 22), so $d\ge1$
makes the choice sufficient.

**Why is $V_m=L(D)$?** Lines 23–33 compare the two valuation conventions
at one place $P$. In the valuation attached to its valuation subring the
condition is $v(f)\le\max(1,v(\phi))^m$. If $\phi$ has no pole at $P$,
this just says $v(f)\le1$. Otherwise the bound permits a pole of order
at most $m$ times the pole order of $\phi$. These are exactly the
multiplicities in $D$.

Lines 34–42 lift this calculation to equality of spaces. The integral
closure hypothesis converts membership in the span to a condition over
valuation subrings. In the reverse direction the whole field is automatic,
and any other eligible valuation subring comes from a place. With the
spaces identified, lines 43–46 substitute the common dimension and degree.
Both formulas now have the same right side, so $g_{\rm div}=g$.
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

In `P.M07251 63–98` the three iteration counts are $i+20$, $i+24$ and
$i+30$. Take $i=0$ here and write $H$ for the growth function. Set
$C_0=H^{[20]}(b)$, $m=4C_0$ and $B=H^{[24]}(b)D'$. The growth estimates give
$1\le C_0$ and $4C_0\le H^{[23]}(b)\le H^{[24]}(b)$. Since $D'\ge 1$,
every $J\ge B$ satisfies $0<4C_0D'\le J$.

At such a $J$ the uniform threshold hypothesis supplies a lattice pair
at scale $J/(4C_0)$. Converting it back to generators (`P.M07251 19–25`)
gives a new bound of

$$
C_0\left(\frac{J}{4C_0}+D'\right)
=\frac J4+C_0D'\le\frac J2.
$$

The first term uses $C_0>0$ to cancel $C_0$. The second fits into the
remaining $J/4$ because $4C_0D'\le J$.

### The halving step, in detail

The lemma behind the descent (`P.M26877 12–34`) works for any predicate
$P:\mathbb R\to\mathrm{Prop}$ and any positive threshold $B$. Start with
a witness $P(J_0)$. If $P(J)$ and $B\le J$ always imply $P(J/2)$, then
some $J\le B$ satisfies $P(J)$.

The proof keeps two possibilities open by induction on $k$. Either a
witness at or below $B$ has already appeared, or $P(J_0/2^k)$ holds, where
$J_0$ is the first witness. At each successor step, if $J_0/2^k\le B$ the
first alternative applies. Otherwise the halving hypothesis applies at that
value and gives $P(J_0/2^{k+1})$.

Termination is explicit. Choose a natural number $k>J_0/B$. Since
$B>0$ and $k\le 2^k$, we have $J_0<kB\le 2^k B$. Dividing by $2^k>0$
gives $J_0/2^k\le B$, so either alternative at this $k$ supplies a witness.

In the application, $P(J)$ says that some family $e$ satisfies
`IsIntegralSpanningBasis J e` (`P.M07251 81–96`). Increasing the bound keeps
the same family. Only the size estimate changes. The span and local
unit-sublattice conditions stay fixed (`P.M26877 36–38`). This monotonicity
lets us use the displayed estimate to get $P(J/2)$, even if the new bound
is smaller. Once the lemma yields $J\le B$, the same reasoning gives the
looser bound $H^{[30]}(b)D'$ used for projection (`P.M07251 97–98`).

### How power sums bound a norm

One step inside those lattice estimates bounds the size of a function $u$ at an
infinite place. It is attained at one sample point, as the largest of the
absolute values $|z_1|,\ldots,|z_r|$ of $u$ under the embeddings over that point.
Evaluating the trace polynomial of $u^k$ there gives
$p_k=z_1^k+\cdots+z_r^k$, so a bound on its coefficients bounds $p_k$
([`P.M23825 19–43`](../Edition/P/Arithmetic/F/FrameHeightFromTraceCoefficients.lean#L25-L49)).

[`P.M53704 46–93`](../Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean#L51-L98)
then bounds the largest value $M=\max|z_a|$ from the hypothesis
$|p_k|\le\delta M^{k-1}$ for $1\le k\le r$. Let $c_k$ be the coefficient of
$X^{r-k}$ in $\prod_a(X-z_a)$, with $c_0=1$. Newton's identity
([`P.M07400 22–43`](../Edition/P/Arithmetic/L/LinearFactorNewtonIdentities.lean#L28-L49)) is

$$
-k\,c_k=\sum_{i<k}c_i\,p_{k-i}.
$$

Every $|z_a|$ is at most $M$, so $|c_i|\le2^rM^i$
([lines 45–64](../Edition/P/Arithmetic/L/LinearFactorNewtonIdentities.lean#L51-L70)).
This is why $M$ has to belong to the largest value. Each of the $k$ terms is
at most $2^r\delta M^{k-1}$, whatever $i$ is. Dividing by $k$ gives
$|c_k|\le2^r\delta M^{k-1}$
([`P.M53704 13–44`](../Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean#L18-L49)).
Substituting the largest $z_a$ into its polynomial yields
$M^r\le r\,2^r\delta M^{r-1}$. Hence $M\le r\,2^r\delta$, which the statement
records as $M\le r^2\,2^r\delta$.

The missing power of $M$ in the hypothesis is what the application supplies.
In [`P.M18073 44–115`](../Edition/P/Arithmetic/F/FrameNormBoundsViaMonomialMatrices.lean#L49-L120)
a section $s$ of norm $N$ is written in a reduced basis. In $s^{j+1}$ only $j$
factors are expanded, at a cost of $N$ each, and the last factor stays $s$.
The trace coefficients are therefore at most a constant times $N^j$ instead
of $N^{j+1}$. Cancelling powers of $N$ leaves a bound for $N$ by constants.

## Projecting to the plane and paying for the constants

Take three linear combinations $s_0,s_1,s_2$ of the improved family, using integer coefficients in $[0,c]$. The two generators are $u=s_1/s_0$ and $v=s_2/s_0$. `P.M51870 118–135` constructs two triples with complementary local properties. The final extraction uses the first. Its monic equation in $Y$ has degree $[K:F(u)]=n$, and each nonzero coefficient of $X^iY^j$ satisfies $i+j\le n$ (`P.M09964 17–18`, `P.M09964 27–28`, `P.M09964 61–73`, `P.M09964 89–91` and `P.M51870 85–105`).

After substituting $u$ the equation is the minimal polynomial of $v$ over $F(u)$. Monicity gives irreducibility back in $F[X][Y]$. The conversion to a two-variable polynomial bounds the support by $(n+1)^2$ and multiplies the individual height bound by that number (`P.M36390 38–75`). The estimate in `P.M47186 19–42` allows $H^{[37]}(b)\max(1,J)$ per coefficient before this multiplication.

To see where the final index comes from, define $\mathcal J(H)(t)=H^{[H^{[99]}(t)]}(t)$ as in `P.M51105 9–11`. Starting with the auxiliary function in `P.M51912 92–93`, the proof uses eight applications of $\mathcal J$ for the arithmetic input (`P.M78841 91–94` and `P.M12818 68`), nine more to reach $H$ for the lattice estimates, and six more for the model, including the cost of $S'$ (`P.M46729 11–14` and `P.M89177 42–57`). `P.M17739 6–8` bounds all 23 applications together by $\operatorname{ack}(28,b+5)$. The last step keeps the same equation and increases the permitted height using nonnegativity of $D(S)$.

To follow the assembly in [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4, use the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-02 P.M89177
python3 scripts/inventory.py --read . project-02 P.M89177 | cat -n | sed -n '30,57p'
```
