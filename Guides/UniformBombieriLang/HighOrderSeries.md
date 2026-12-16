# Weighted coefficients and high-order series

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Proof of the weighted lowest-coefficient calculus

The box stability statement w230998 is not a closure property imposed on the definition of a box.
Its proof is w075181 in [P.M61148 55–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61148.lean#L55-L103) ([reading 60–108](../../Edition/P/AdditionalResults/C/CoefficientSpacesAndBoxOperations.lean#L60-L108)).
The proof first establishes a calculus of unique lowest-weight coefficients in P.M09316.
It then uses the derivative recurrence to lower a box exponent, and the relation between Taylor maps in a field tower to join boxes in disjoint sets of variables.
The characteristic-zero assumption is used in lowering exponents and comparing Taylor coefficients, not in the product calculation.

### Induction by adding individual coordinates

The induction lemma v777704 in [P.M09316 8–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L8-L15) ([reading 14–21](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L14-L21)) concerns a predicate $P$ on finitely supported natural-valued exponents.
Assume $P(\alpha)\Rightarrow P(\alpha+e_i)$ for every $\alpha,i$.
For each exponent $\delta$, the lemma gives

$$
P(\alpha)\Longrightarrow P(\alpha+\delta)
$$

for arbitrary $\alpha$.
The proof uses linear induction on finitely supported functions.
For $\delta=0$ the implication is unchanged.
For $\delta=f+g$, apply the implication for $f$ at $\alpha$ and the implication for $g$ at $\alpha+f$.
Associativity identifies the resulting index with $\alpha+(f+g)$.
For a single coordinate $ne_i$ the proof inducts on the natural number $n$.
The zero case is again unchanged, and the successor case uses the original one-coordinate implication at $\alpha+ne_i$.
This does not require the variable index type to be finite.
The result is used twice below, with different predicates: backward existence of a lowest term under differentiation, and forward equality of Taylor coefficients.

### Multiplication of two unique lowest-weight coefficients

For a natural weight function $\omega$ on the variables put

$$
W_\omega(\alpha)=\sum_i\alpha_i\omega_i.
$$

The sum is finite because $\alpha$ is finitely supported.
The predicate w449706 in [P.M09316 17–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L17-L21) ([reading 23–27](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L23-L27)) is

```math
L_\omega(s,\gamma)\quad\Longleftrightarrow\quad
[\gamma]s\ne0\ \land\ \forall\delta\ne\gamma,\ [\delta]s\ne0\Rightarrow
W_\omega(\gamma)<W_\omega(\delta).
```

In particular if $[\delta]s\ne0$, then $W_\omega(\gamma)\le W_\omega(\delta)$, whether or not $\delta=\gamma$.
This is w449706.le.
The constant lemma w897811 gives $L_\omega(C(c),0)$ for $c\ne0$.
The coefficient at zero is $c$, and every coefficient at a nonzero index vanishes.
Positivity of the weights is not required for either of these elementary statements.

The multiplication lemma w449706.mul in [P.M09316 22–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L22-L36) ([reading 28–42](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L28-L42)) assumes $L_\omega(s,\gamma)$ and $L_\omega(t,\eta)$.
For any pair of exponents $(\alpha,\beta)$ with nonzero product $[\alpha]s[\beta]t$, the weak weight inequalities give

$$
W_\omega(\gamma)\le W_\omega(\alpha),\qquad
W_\omega(\eta)\le W_\omega(\beta).
$$

If the pair is not $(\gamma,\eta)$, at least one inequality is strict.
The source splits into the case $\alpha=\gamma$ and its complement; in the first case $\beta\ne\eta$ and in the second the first inequality is strict.
Since weight is additive on exponents, in either case

$$
W_\omega(\gamma+\eta)<W_\omega(\alpha+\beta).
$$

Consider the coefficient convolution at $\gamma+\eta$.
The pair $(\gamma,\eta)$ belongs to its finite antidiagonal.
Every other pair on that antidiagonal has zero product of coefficients, since a nonzero product would give the displayed strict inequality with the same exponent on both sides.
Thus the sum is exactly

```math
[\gamma+\eta](st)=[\gamma]s[\eta]t\ne0.
```

Now let $\delta\ne\gamma+\eta$ have a nonzero coefficient in $st$.
A finite sum of products can be nonzero only if some term is nonzero.
Choose a pair $(\alpha,\beta)$ in the antidiagonal of $\delta$ with nonzero coefficient product.
That pair cannot be $(\gamma,\eta)$, by the inequality of the exponents.
The strict weight comparison gives $W_\omega(\gamma+\eta)<W_\omega(\delta)$.
This establishes $L_\omega(st,\gamma+\eta)$.
The argument does not presume that a nonzero coefficient is produced by a unique nonzero term at every exponent; uniqueness of the contributing pair is proved only at the designated minimum.

### Lowering an exponent by the Taylor derivative recurrence

The shift lemma w449706.w107538 in [P.M09316 37–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L37-L40) ([reading 43–46](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L43-L46)) assumes characteristic zero and a coefficient identity

$$
[\alpha]t=(\alpha_i+1)[\alpha+e_i]s
$$

for every $\alpha$.
If $L_\omega(s,\gamma+e_i)$, the coefficient of $t$ at $\gamma$ is nonzero: both $\gamma_i+1$ and the designated coefficient of $`s`$ are nonzero.
For an exponent $\delta\ne\gamma$ with $[\delta]t\ne0$, the coefficient of $`s`$ at $\delta+e_i$ is nonzero.
Cancellation of the same added exponent shows $\delta+e_i\ne\gamma+e_i$.
The strict weight inequality for $`s`$ therefore reads

$$
W_\omega(\gamma)+\omega_i<W_\omega(\delta)+\omega_i.
$$

Cancel the common weight $\omega_i$ to get the required strict inequality for $t$.
Thus $L_\omega(t,\gamma)$.

The lowering theorem low in [P.M09316 41–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L41-L44) ([reading 47–50](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L47-L50)) assumes a set $S$ of series with the following closure property:
for each $s\in S$ and each coordinate $`i`$, there exists $t\in S$ satisfying the coefficient identity of the shift lemma.
If $\gamma\le\gamma'$ coordinatewise, write $\gamma'=\gamma+\delta$.
Use the first induction lemma with the predicate

$$
P(\alpha)=
\left(\exists s\in S,\ L_\omega(s,\alpha)\right)
\Longrightarrow
\left(\exists t\in S,\ L_\omega(t,\gamma)\right).
$$

The initial implication at $\alpha=\gamma$ is the identity.
For the successor implication, take a witness at $\alpha+e_i$.
The closure hypothesis and the shift lemma produce a witness in the same set at $\alpha$.
Apply the preceding implication $P(\alpha)$.
Induction by adding $\delta$ yields $P(\gamma')$.
Hence existence of a lowest-weight witness at $\gamma'$ implies existence at $\gamma$ without changing the weight function.
This is a statement about a derivative-stable set of series; it does not assert that a single unchanged series has two different unique lowest terms.

### Copying a lowest term into a larger set of coordinates

The lemma w449706.v602423 in [P.M09316 45–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L45-L56) ([reading 51–62](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L51-L62)) transfers $L_\omega(s,\gamma)$ along an injection $e:\sigma\hookrightarrow\sigma'$.
Write $`e_*\alpha`$ for the embedded exponent, which is zero outside the image of $e$.
Let $M>0$ and let the new weight function satisfy $\omega'(e(i))=M\omega(i)$.
Assume that a new series $t$ satisfies

$$
[e_*\alpha]t=[\alpha]s
$$

for every old exponent $\alpha$.
There is also a hypothesis on all new-coordinate terms: whenever $a\notin e(\sigma)$, $`\beta_a\ne0`$ and $[\beta]t\ne0$,

$$
MW_\omega(\gamma)<\omega'(a).
$$

The conclusion is $L_{\omega'}(t,e_*\gamma)$.
The proof first calculates

$$
W_{\omega'}(e_*\alpha)=MW_\omega(\alpha)
$$

by summing over the embedded support and substituting the weight identity.
The designated coefficient of $t$ is the nonzero coefficient of $`s`$.
Take any different exponent $`\beta`$ of $t$ with nonzero coefficient.
If the support of $`\beta`$ is contained in the image of $e$, it can be written as $`e_*\alpha`$ for its restriction to the old coordinates.
Then $`\alpha\ne\gamma`$, and the equality of coefficients transfers nonzeroness to $`s`$.
The old strict weight inequality remains strict after multiplying by positive $`M`$.
If the support is not contained in the image, choose a coordinate $`a`$ outside the image where $`\beta_a\ne0`$.
The new-coordinate hypothesis gives strict inequality from the weight of $`e_*\gamma`$ to $\omega'(a)$.
Since the exponents and weights are nonnegative integers and $\beta_a\ge1$, we have $\omega'(a)\le W_{\omega'}(\beta)$.
This proves the required strict inequality in the second case.
The hypothesis permits terms involving new coordinates; they need not all vanish if their weights are large enough.

### Comparing Taylor coefficients after extending the coefficient field

The compatibility theorem v387518 in [P.M09316 57–66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L57-L66) ([reading 63–72](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L63-L72)) compares Taylor maps on fields $K,L$.
Let $\phi:K\to L$ be a ring map, $e:\sigma\hookrightarrow\sigma'$ the coordinate injection, and $\tau,\tau'$ the two Taylor maps with identity constant coefficients.
Suppose their derivation families satisfy the coefficient recurrences, and the derivatives agree under $\phi$ in the embedded coordinates:

$$
D'_{e(i)}(\phi f)=\phi(D_i f).
$$

With characteristic zero of $L$, the theorem proves

$$
[e_*\alpha]\tau'(\phi f)=\phi([\alpha]\tau(f))
$$

for every $\alpha,f$.
Apply v777704 to the predicate that this equality holds for all $f$ at exponent $\alpha$.
At zero, the coefficient identities reduce both sides to $\phi f$.
For the successor at coordinate $`i`$, use the recurrence for $\tau'$ at $`e_*\alpha`$ and input $\phi f$:

```math
[e_*\alpha]\tau'(D'_{e(i)}(\phi f))
=(\alpha_i+1)[e_*\alpha+e_{e(i)}]\tau'(\phi f).
```

The coefficient at $e(i)$ of $`e_*\alpha`$ is $`\alpha_i`$.
By the compatibility of derivatives the left side is $`[e_*\alpha]\tau'(\phi(D_i f))`$.
The induction hypothesis for the input $D_i f$ makes this $\phi([\alpha]\tau(D_i f))$.
Apply the old recurrence, and use preservation of sums, products and natural-number scalars by $\phi$, to rewrite it as

$$
(\alpha_i+1)\phi([\alpha+e_i]\tau(f)).
$$

The common factor $\alpha_i+1$ is nonzero in $L$ and can be cancelled.
The embedded exponent of $\alpha+e_i$ is $e_*\alpha+e_{e(i)}$, so this is the desired next equality.
The coefficient comparison is only for exponents supported on the embedded coordinates.
No equality of entire series with different variable types is asserted.

The vanishing lemma w684590 in [P.M09316 67–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L67-L70) ([reading 73–76](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L73-L76)) concerns a series with zero derivative in coordinate $`i`$, expressed by

$$
0=(\alpha_i+1)[\alpha+e_i]s.
$$

If $\gamma_i\ne0$, write $\gamma=\delta+e_i$ using the coordinatewise order.
The coefficient identity at $\delta$ and cancellation in characteristic zero give $[\gamma]s=0$.
It will exclude all new-coordinate terms in the lifted series from the lower field.

### Agreement of two derivations on a transcendence basis

The theorem w833574 in [P.M09316 71–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L71-L91) ([reading 77–97](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L77-L97)) supplies the derivative compatibility required above.
Let $k\subseteq K\subseteq L$ in characteristic zero and let $t_i$ be a transcendence basis of $K/k$.
Suppose $D:K\to K$ and $D':L\to L$ are $`k`$-derivations and agree on the images of all $t_i$.
Form the difference derivation with values in $L$:

```math
\Delta(c)=D'(\operatorname{algebraMap}_{K,L}(c))-
\operatorname{algebraMap}_{K,L}(D(c)).
```

Both maps have the required Leibniz rule for the $K$-module structure of $L$, so their difference is a derivation.
First prove $\Delta=0$ on the intermediate field $A=k(t_i)$ by induction on field adjoin.
The generating coordinates have zero difference by hypothesis, and the base scalars have zero derivative.
Addition preserves zero by additivity.
Multiplication preserves zero by the Leibniz rule.
Inversion preserves zero by the inverse derivative rule, including zero with totalized inversion.
This proves the vanishing on $A$.

For a polynomial $p\in A[T]$ and $c\in K$, polynomial induction proves

$$
\Delta(p(c))=p'(c)\Delta(c).
$$

For a monomial the derivative of the coefficient is zero by the vanishing on $A$.
The derivative of the power is the ordinary natural-power Leibniz formula.
The polynomial addition case follows from additivity of evaluation and of the derivative.
Since the tuple $t_i$ is a transcendence basis, $K/A$ is algebraic.
Take $p$ to be the minimal polynomial of $c$ over $A$.
The left side is $\Delta(0)=0$.
Characteristic zero of $A$ implies separability of $c$ over $A$, so $p'(c)\ne0$.
The nonzero scalar action on $L$ allows cancellation and gives $\Delta(c)=0$.
This proves agreement on all elements of $K$, not only on the rational function subfield.
The use of separability is essential to this extension argument.

### The coefficient-space operations used for boxes

The helpers in [P.M61148 9–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61148.lean#L9-L23) ([reading 14–28](../../Edition/P/AdditionalResults/C/CoefficientSpacesAndBoxOperations.lean#L14-L28)) work with sets of representing elements, not necessarily submodules.
For the remainder of the proof write

$$
\mathcal W_\tau(U)=w380327(\tau,U),
\qquad
S_\tau(u,c)=v762676(\tau,u,c).
$$

The reindexing theorem w516983 turns any finite tuple with $u_i\in U$ into a member of $\mathcal W_\tau(U)$.
The bijection with a finite initial segment preserves the finite sum and all membership conditions.
The coefficient formula co is

$$
[\alpha]S_\tau(u,c)
=\sum_i u_i\operatorname{algebraMap}_{F,K}([\alpha]\tau(c_i)).
$$

It follows directly by taking the coefficient of the finite sum defining $S_\tau$.
The singleton representation with Taylor coefficient $1$ gives $C(u)\in\mathcal W_\tau(U)$ for every $u\in U$ (w848619).

The product lemma w981774 assumes that $s\in\mathcal W_\tau(U)$ and $t\in\mathcal W_\tau(U')$, and that a set $W$ contains every product $uu'$ with $u\in U$ and $u'\in U'$.
The representing tuples for the two series can be indexed by finite initial segments.
The product is the filtered sum indexed by pairs of those indices:

```math
S_\tau(u,c)S_\tau(u',c')
=
S_\tau\big((u_i u'_j)_{i,j},(c_i c'_j)_{i,j}\big).
```

This uses multiplicativity of the Taylor map and of the coefficient-field map, followed by distribution of the finite sums.
Each first component lies in $W$ by the set-product hypothesis.
Hence $st\in\mathcal W_\tau(W)$.
This formulation applies to the singleton set of a scaling constant and to products of submodules, with the same proof.

### Boxes with no variables, powers and scaling

The trivial-field lemma w277002 in [P.M61148 27–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61148.lean#L27-L31) ([reading 32–36](../../Edition/P/AdditionalResults/C/CoefficientSpacesAndBoxOperations.lean#L32-L36)) starts with a nonzero $`k`$-submodule $U$ of $K$.
Choose a nonzero $u\in U$.
Use the empty type for the variables of the coefficient field $`k`$ over itself.
The empty tuple is a transcendence basis for $k/k$, and $`k`$ is finitely generated over itself; these are the two assertions of w763032 in [P.M09316 92–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L92-L94) ([reading 98–100](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L98-L100)).
The derivation family and the weight function have no entries.
The Taylor map is the structure map of $`k`$ into its formal power series ring.
Its constant coefficient is the identity by w986258 (P.M09316 103–105; reading 109–111).
There are no coordinate derivative identities to check.
The constant series $C(u)$ lies in the filtered set by w848619 and has a unique lowest-weight coefficient at the zero exponent by w897811.
The requirements of positive weights and exponent equal to $N$ in every coordinate are vacuous on the empty variable type.
Thus the box over the coefficient field $`k`$ exists for every $N$.
No assumption $1\in U$ is necessary.

The power theorem w747348 in [P.M61148 32–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61148.lean#L32-L48) ([reading 37–53](../../Edition/P/AdditionalResults/C/CoefficientSpacesAndBoxOperations.lean#L37-L53)) takes a box over $`F`$ in $U$ of size $N$ and natural numbers $j,N'$ with $N'\le jN$.
It keeps the Taylor frame, Taylor map and weight function of the original box.
Let $\gamma$ be its exponent, with $\gamma_i=N$ for every $`i`$.
By w220534 in [P.M09316 101–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L101-L102) ([reading 107–108](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L107-L108)), there is a finitely supported exponent $\delta$ with $\delta_i=N'$ for every $`i`$ and

$$
\delta\le j\gamma.
$$

The construction uses the finite variable type to regard the constant function with value $N'$ as a finitely supported function.
The coordinate inequality follows from the hypothesis $N'\le jN$.

First construct a witness of the larger exponent $j\gamma$ in $\mathcal W_\tau(U^j)$.
For $j=0$ take $C(1)$, since the unit belongs to the zeroth submodule power.
The unique minimum is at exponent zero.
In the successor step multiply the witness for $`j`$ by the original witness for $\gamma$.
The coefficient-space product lemma gives membership in $\mathcal W_\tau(U^{j+1})$.
The lowest-weight product lemma gives the exponent $j\gamma+\gamma=(j+1)\gamma$.
Thus every natural power, including zero, has the required witness at the multiplied exponent.

To lower from $j\gamma$ to $\delta$, prove the closure condition of low for the set $\mathcal W_\tau(U^j)$.
For a represented series $`S_\tau(u,c)`$ and variable $`i`$, take

$$
S_\tau(u,(D_i c_\ell)_\ell).
$$

The tuple of representing elements $u$ is unchanged and all new scalar entries are in $`F`$.
It follows that the new series still belongs to $\mathcal W_\tau(U^j)$.
Taking the coefficient at $\alpha$ gives

```math
\begin{aligned}
[\alpha]S_\tau(u,D_i c)
&=\sum_\ell u_\ell\operatorname{algebraMap}_{F,K}([\alpha]\tau(D_i c_\ell))\\ &=(\alpha_i+1)\sum_\ell u_\ell
\operatorname{algebraMap}_{F,K}([\alpha+e_i]\tau(c_\ell)).
\end{aligned}
```

The second equality uses the Taylor derivative law in the coefficient field, compatibility of the scalar map with natural-number scalars, and distribution of a common factor over the finite sum.
The final expression is $(\alpha_i+1)[\alpha+e_i]S_\tau(u,c)$.
Characteristic zero of $K$ lets low apply to these coefficients.
It gives a series in the same filtered set with unique minimum at $\delta$.
The original positive weights remain positive, and the new exponent equals $N'$ in every coordinate.
This proves the box in $`U^j`$ of size $N'$.
The inequality on sizes is sufficient: the proof need not divide $N'$ by $N$ or assume either is positive.

The scaling theorem w583709 in [P.M61148 49–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61148.lean#L49-L53) ([reading 54–58](../../Edition/P/AdditionalResults/C/CoefficientSpacesAndBoxOperations.lean#L54-L58)) starts with a box over $`F`$ in a $`k`$-submodule $U$ of $K$,
a nonzero $c\in K$, and a set $U'\subseteq K$ containing $cu$ for every $u\in U$.
Multiply its witness by $C(c)$.
The constant witness has exponent zero, so the product lemma preserves the unique minimum exponent and all weights.
The coefficient-space product lemma applied to $`\{c\}`$ and $U$ puts the product in $\mathcal W_\tau(U')$.
Thus the same size $N$ is attained in $U'$.
Taking $c=1$ gives the inclusion version of box monotonicity as a special case.

### Combining two transcendence bases and Taylor frames

For the last clause of w075181 consider the tower $k\subseteq F\subseteq F'\subseteq K$.
The first box is over $`F`$ with base field $`k`$ and representing submodule $U$ of $K$ over $`k`$.
The second box is over $F'$ with base field $`F`$ and representing elements in the $`F`$-span of a second $`k`$-submodule $U'$ of $K$.
Both have size $N$.
Write their Taylor data as $(\sigma,t,D,\tau,\omega,\gamma)$ and $(\sigma',t',D',\tau',\omega',\gamma')$.
The first tuple is a transcendence basis of $F/k$ and the second of $F'/F$.
Their coordinates in $F'$ form a transcendence basis on the disjoint union $\sigma\oplus\sigma'$ by the tower basis lemma w398686.
Finite generation of $F'/k$ follows by transitivity from the two Taylor-frame hypotheses.
The analytic-frame theorem w846000 therefore gives derivations $E$ for this combined tuple.
The Taylor existence theorem w785269 gives a map $\theta$ on $F'$ for this frame.
Write $i_L,i_R$ for the two coordinate injections into the disjoint union.

The relation theorem w243048, with its statement in P.M32657 63–65, applies to the upper coordinates and the inclusion $i_R$.
The coordinates outside the range of $i_R$ are precisely the lower-field coordinates $t_i$, whose images lie in $`F`$.
The first conclusion of that theorem gives

$$
E_{i_R(i)}(f)=D'_i(f)\qquad(f\in F').
$$

Here the comparison is on all inputs in $F'$, not only on the new basis elements.
As $`D'_i`$ is an $`F`$-derivation, this derivative vanishes on the image of $`F`$.
This is the relation used in the new-coordinate vanishing argument below.
The proof uses the published relation theorem w243048 as an input, alongside the two frame-existence inputs.

For the lower coordinates, duality of the combined frame says that

$$
E_{i_L(i)}(t_j)=\mathbf{1}_{i=j}
$$

in $F'$, where the lower tuple has been mapped into $F'$.
The same identity holds for $D_i(t_j)$ in $`F`$.
The derivation agreement theorem w833574 shows that $E_{i_L(i)}$ restricted to the image of $`F`$ agrees with $D_i$ followed by inclusion.
Apply v387518 with $\phi=\operatorname{algebraMap}_{F,F'}$ and coordinate injection $i_L$.
This gives, for every $f\in F$ and lower exponent $\alpha$,

$$
[(i_L)_*\alpha]\theta(\phi f)=\phi([\alpha]\tau(f)).
$$

For the upper coordinates apply the same comparison with the identity of $F'$ and injection $i_R$, using the relation theorem just established.
For every $f'\in F'$ and upper exponent $`\beta`$ it gives

$$
[(i_R)_*\beta]\theta(f')=[\beta]\tau'(f').
$$

These two separate coefficient identities allow the two box witnesses to be transported to the same Taylor map.

### Lifting the first witness to the combined frame

Let the lower witness be $s=S_\tau(u,c)$, with each $u_\ell\in U$ and $c_\ell\in F$.
Define

$$
s_L=S_\theta(u,\phi\circ c).
$$

Its representing elements are still in $U$.
For every lower exponent $\alpha$, the coefficient formula co and the first compatibility identity give

$$
[(i_L)_*\alpha]s_L=[\alpha]s.
$$

Indeed the two scalar maps from $`F`$ into $K$ agree by the field tower.
The equality holds coefficient by coefficient, including the designated nonzero coefficient at $\gamma$.

Now suppose an exponent $`\beta`$ of the combined series has nonzero coordinate at $i_R(i)$.
For each lower scalar entry $c_\ell$, the derivative $E_{i_R(i)}(\phi(c_\ell))$ is zero by the relation theorem and $`F`$-linearity of $`D'_i`$.
The Taylor recurrence for $`\theta(\phi(c_\ell))`$ therefore has the zero-derivative form of w684590.
It follows that

$$
[\beta]\theta(\phi(c_\ell))=0.
$$

Applying the scalar map to $K$ and taking the finite sum gives $[\beta]s_L=0$.
Thus $s_L$ has no nonzero coefficient with support outside the lower coordinates.
This fact will discharge the extra-coordinate hypothesis of the lowest-weight copying lemma for the first witness.
It is obtained from the derivative recurrence, not from an assertion that the two Taylor maps are definitionally the same on $`F`$.

### Rewriting the second witness with representing elements over the bottom field

Write the upper witness as $s'=S_{\tau'}(u',c')$.
Here each $`u'_\ell`$ lies in $`\operatorname{span}_F U'`$, and $`c'_\ell\in F'`$.
For every $`\ell`$, finite-span membership gives a natural number $`q_\ell`$, entries $x_{\ell b}\in U'$ and coefficients $a_{\ell b}\in F$ satisfying

```math
u'_\ell=\sum_{b<q_\ell}
\operatorname{algebraMap}_{F,K}(a_{\ell b})x_{\ell b}.
```

The finite index type for the new representation is the dependent sum of the types $\mathrm{Fin}(q_\ell)$.
For each pair $(\ell,b)$ use the representing element $x_{\ell b}$ and Taylor scalar $\phi(a_{\ell b})c'_\ell$ in $F'$.
The resulting series is

```math
s_R=S_\theta\big((x_{\ell b})_{\ell,b},
(\phi(a_{\ell b})c'_\ell)_{\ell,b}\big).
```

It belongs to $\mathcal W_\theta(U')$ with no extra field-span condition on its representing elements.

For an upper exponent $`\beta`$, take its embedded coefficient using the second compatibility identity:

```math
[(i_R)_*\beta]\theta(\phi(a_{\ell b})c'_\ell)
=[\beta]\tau'(\phi(a_{\ell b})c'_\ell).
```

Because $\tau'$ is an $`F`$-algebra map, its value on $\phi(a_{\ell b})$ is the constant series with that scalar.
Consequently

```math
[\beta]\tau'(\phi(a_{\ell b})c'_\ell)
=\phi(a_{\ell b})[\beta]\tau'(c'_\ell).
```

Map the coefficient into $K$ and sum over the dependent pairs $(\ell,b)$.
For each fixed $`\ell`$, the finite sum over $b$ gives $`u'_\ell`$ by the chosen span representation.
Thus

```math
[(i_R)_*\beta]s_R
=\sum_\ell u'_\ell\operatorname{algebraMap}_{F',K}([\beta]\tau'(c'_\ell))
=[\beta]s'.
```

The coefficient identity is only along the upper variables.
Unlike the first witness, $s_R$ may have nonzero coefficients at exponents involving lower variables.
The proof does not require these coefficients to vanish.

### Choosing the common weights and multiplying the witnesses

Choose a natural number $`M`$ strictly larger than $W_{\omega'}(\gamma')$.
In particular $M>0$.
On the combined coordinates define the weights

$$
\widetilde\omega(i_L(i))=M\omega(i),
\qquad
\widetilde\omega(i_R(i))=\omega'(i).
$$

The weights on both groups are positive because the box weights are positive and $M>0$.
Apply the copying lemma v602423 to $s_L$ and the lower injection with scale $`M`$.
The embedded-coefficient hypothesis was proved above.
For any exponent involving an upper coordinate, the coefficient of $s_L$ is zero, so the extra-coordinate hypothesis holds by contradiction.
This gives

$$
L_{\widetilde\omega}(s_L,(i_L)_*\gamma).
$$

Apply the copying lemma to $s_R$ and the upper injection with scale $1$.
Its embedded-coefficient hypothesis is the upper equality above.
An exponent involving an outside coordinate now involves a lower variable $i_L(i)$.
For that variable, positivity of $\omega(i)$ gives

$$
W_{\omega'}(\gamma')<M\le M\omega(i)
=\widetilde\omega(i_L(i)).
$$

Thus the extra-coordinate hypothesis holds regardless of the coefficients at those exponents.
This gives

$$
L_{\widetilde\omega}(s_R,(i_R)_*\gamma').
$$

The asymmetry of the two applications is important: one uses exact vanishing outside the old coordinates, the other a weight separation.

Multiply the two witnesses.
The coefficient-space product lemma with the representing submodules $U,U'$ shows

$$
s_Ls_R\in\mathcal W_\theta(UU').
$$

The lowest-term product lemma gives the unique minimum exponent

$$
\widetilde\gamma=(i_L)_*\gamma+(i_R)_*\gamma'.
$$

The coordinate formula w942729 in [P.M09316 95–100](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09316.lean#L95-L100) ([reading 101–106](../../Edition/P/AdditionalResults/L/LowestWeightPowerSeriesTerms.lean#L101-L106)) proves

$$
\widetilde\gamma(i_L(i))=\gamma_i,\qquad
\widetilde\gamma(i_R(i))=\gamma'_i.
$$

The two images are disjoint, so the other embedded summand has zero coordinate at each index of the specified group.
Both original exponents equal $N$ at every coordinate; hence so does $\widetilde\gamma$.
The combined basis and derivations give the required frame on $F'/k$, and $\theta$ has the required Taylor properties.
The combined weight function is positive and the product has nonzero designated coefficient.
All fields, basis data, weights and series now satisfy the box predicate for $k\subseteq F'\subseteq K$ and $UU'$.
This proves the last clause of w230998.

The four conclusions of the box-stability input are therefore obtained in w075181 with no alteration of the box size in the tower-product clause:
the trivial coefficient-field box for nonzero $U$, powering with a possibly smaller target size, scaling by a nonzero constant, and the box on the product submodule.
The assembly P.M40064 44 records the theorem using analytic frames, the restriction relation and Taylor expansion as its three published inputs.
It is this exact stability result that is used in the dimension-induction argument when two independently obtained boxes have been rescaled to the same size.

## Elementary bounds and stability under products

The integer estimate w914628 is proved in [P.M08380, lines 10–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L10-L19).
Its hypotheses on natural numbers are

$$
A^{q+1}\le cI,\qquad B+1\le MA,\qquad cM^q\le\kappa,\qquad 0<\kappa<A.
$$

The conclusion supplies $N$ with

$$
N(B+1)^q<I,\qquad A\le 2\kappa N.
$$

The witness in the proof is the natural quotient $N=(A-1)/\kappa$.
The hypotheses give $N>0$ and the quotient inequalities

$$
N\kappa\le A-1<\kappa(N+1).
$$

Suppose that the required strict bound on $I$ fails.
Then $I\le N(B+1)^q$.
Multiplication by $c$ and the bound on $B+1$ give

$$
cI\le cN(MA)^q=N(cM^q)A^q.
$$

Using $cM^q\le\kappa$ bounds the last expression by $N\kappa A^q$.
The quotient inequality and $A>0$ make this strictly smaller than $A^{q+1}$.
This contradicts the first hypothesis.
For the second desired bound, $A-1<\kappa(N+1)$ implies $A\le\kappa(N+1)$.
Since $N>0$, one has $N+1\le2N$.
Combining these gives $A\le2\kappa N$.
Both the strict inequality and the factor two are needed in the subsequent box extraction.

The finite transcendence basis lemma w385291 in [P.M08380, lines 22–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L22-L25) supplies a basis indexed by a finite initial segment.
Its size equals the transcendence degree of the finitely generated field.
This lets the proof replace the number of Taylor variables by the corresponding natural number.
The same lemma is used again after passing to the intermediate field.

The ratio preservation argument w829455 in [lines 26–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L26-L28) assumes $U\ne0$ and that ratios from $U'$ generate.
Choose a nonzero $u\in U$.
For each pair $a,b\in U'$, both $ua$ and $ub$ belong to $UU'$.
The identity $ua/ub=a/b$ follows by cancelling the nonzero multiplier.
It also holds for the totalized field division used in the original statement.
Thus the field generated by ratios from $UU'$ contains the generating ratios from $U'$.
The power version w752021 in lines 29–32 uses this result with $U^{j-1}$ and $U$ for $j>0$.
The first factor is nonzero, as follows from the nonzero submodule and the rules for powers.
Consequently the positive power retains the ratio-generation property.
There is no corresponding assertion here about arbitrary submodules without the ratio hypothesis.

The membership lemmas w516983, w751369, w370546 and w637111 occupy [P.M08380, lines 35–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L35-L55).
The first reindexes a finite representation of a filtered series by a finite initial segment.
The constant-series case uses a singleton representation with Taylor coefficient $1$.
For the multiplication case, choose the two finite representations from the two membership hypotheses.
Expanding their product gives a sum indexed by pairs of indices.
The constant coefficient factors are products $u_i u'_j$ of the two submodule elements.
They therefore belong to the product submodule.
The Taylor factors combine by multiplicativity of the Taylor map and of the coefficient map.
The resulting representation establishes membership in the filtered set for the product.
The power lemma proceeds by induction.
The zeroth power is the constant series $1$, which is admitted by the unit submodule.
The successor step uses the product membership just proved.
In particular these arguments concern membership, not the order of the resulting product.

The order estimate is used separately by w431664 in [lines 57–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L57-L60).
A member of the leading-exponent set has a witnessing nonzero series.
For a degree-lexicographically least exponent of that series, its degree agrees with the order.
Applying the assumed order bound gives $\deg\gamma\le Tj$ for every leading exponent of the filtered set for $`U^j`$.
The exponents of bounded total degree in finitely many variables form a finite set.
Hence the leading-exponent set under consideration is finite.
This is the finiteness argument required when using the eventual counting inequality.

The span comparison w095269 in lines 62–63 identifies

$$
\operatorname{span}_F(U^j)=\bigl(\operatorname{span}_F U\bigr)^j.
$$

It uses the span-of-powers and scalar-tower span identities.
Taking dimensions consequently converts the growth-rate numbers in the Taylor predicates into dimensions of powers of an $`F`$-submodule.

These auxiliary results correspond to [PowerSeriesBoxBoundAssembly, lines 16–69](../../Edition/P/AdditionalResults/P/PowerSeriesBoxBoundAssembly.lean#L16-L69).

## The field of algebraic elements in a bounded fibre of embeddings

The fibre input w811979 from [P.M32806 48–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L48-L52) is proved by v892529 in [P.M32089 51–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32089.lean#L51-L99) ([reading 57–105](../../Edition/P/AdditionalResults/T/TranscendenceDegreeSpecialization.lean#L57-L105)).
This is the theorem on pairs of embeddings used by the high-order descent; it is not the weighted-section fibre theorem having the same archive code in P.M61470.
The construction identifies the intermediate field explicitly as the preimage under the second embedding of the relative algebraic closure of the image of the first.
The lower bound on its relative transcendence degree comes from the chosen independent tuple.
The upper bound uses the universal relation hypothesis and an intersection argument for conjugate algebraic closures.

### Relative algebraic closures and independent monomials

For a field $A$ in $\Omega$ and an algebraically independent tuple $u$ over $A$, v072991 in [P.M84045 9–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84045.lean#L9-L23) ([reading 15–29](../../Edition/P/AdditionalResults/R/RelativeAlgebraicClosureOfEmbeddings.lean#L15-L29)) chooses the relative algebraic closure $`M`$ of $A(u)$ in $\Omega$, regarded as an intermediate field over $A$.
The criterion for adding one element to an independent tuple gives

$$
a\in M\quad\Longleftrightarrow\quad
(a,u)\text{ is algebraically dependent over }A.
$$

The tuple $(a,u)$ is indexed by the option type, with $`a`$ in the none coordinate.
Each $u_i$ belongs to $`M`$.
Lift them to a tuple $w$ in $`M`$.
Its image is $u$, so it is still independent.
If some $a\in M$ were transcendental over the algebra generated by $w$, the enlarged tuple in $`M`$ would be independent.
Its image in $\Omega$ would then contradict the displayed membership criterion.
Thus $`M`$ is algebraic over the algebra generated by $w$, making $w$ a transcendence basis of $M/A$.
This is the field witness and the membership implication of v072991.

The monomial criterion mono in [P.M84045 25–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84045.lean#L25-L30) ([reading 31–36](../../Edition/P/AdditionalResults/R/RelativeAlgebraicClosureOfEmbeddings.lean#L31-L36)) identifies algebraic independence of a tuple $v$ with linear independence of the entire family

$$
v^\alpha=\prod_i v_i^{\alpha_i},\qquad \alpha\in\mathbb N^{(\iota)}.
$$

The family is obtained by applying the polynomial evaluation map to the monomial basis of the multivariate polynomial algebra.
Injectivity of evaluation maps that basis to an independent family.
Conversely, independence of the images of the spanning basis implies injectivity of the linear evaluation map, hence of polynomial evaluation.
The index type need not be finite in this criterion; each exponent has finite support.

### An intersection criterion for linear independence

The lemma w730013 in [P.M84045 32–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84045.lean#L32-L61) ([reading 38–67](../../Edition/P/AdditionalResults/R/RelativeAlgebraicClosureOfEmbeddings.lean#L38-L67)) considers intermediate fields $B_y$ in $\Omega_0$, indexed by $y\in Y$, and an intermediate field $H$ in $\Omega_0$.
Assume every element of $\Omega_0$ belonging to all the $B_y$ belongs to $H$.
For a tuple $v$ in an extension $\Omega/\Omega_0$, suppose that independence over $B_y$ on any finite subfamily implies independence over $\Omega_0$ on that subfamily.
If $v$ is independent over $H$, the conclusion is independence over $\Omega_0$.
The hypothesis on finite subfamilies is needed for each individual $y\in Y$, not only for their intersection.

The proof uses finite-set erase induction on the index set $S$ of a proposed $\Omega_0$-linear relation.
Suppose a coefficient at $i_0\in S$ is nonzero.
Normalize the relation by its inverse to obtain

$$
\sum_{i\in S}g_i v_i=0,\qquad g_{i_0}=1.
$$

For each $y\in Y$ this finite subfamily is dependent over $B_y$; otherwise the scalar-extension hypothesis would contradict the given relation.
Choose a nontrivial relation with coefficients $f_i\in B_y$.
Subtract $f_{i_0}$ times the normalized relation.
The coefficient at $i_0$ is now zero.
It follows that the relation

```math
\sum_{i\in S\setminus\{i_0\}}(f_i-f_{i_0}g_i)v_i=0
```

has support in a strictly smaller finite set.
The induction hypothesis forces $f_i=f_{i_0}g_i$ for every remaining index.
The same equality holds at $i_0$ by normalization.
If $f_{i_0}=0$, every $f_i$ would be zero, contradicting the chosen nontriviality.
Consequently $g_i=f_i/f_{i_0}$ lies in $B_y$ for every $i\in S$.
This works for every $y\in Y$.
The intersection hypothesis therefore puts each $g_i$ in $H$.
Use these coefficients in the assumed independence over $H$ to conclude $g_{i_0}=0$, contradicting $g_{i_0}=1$.
This proves the result for the whole tuple without assuming $\Omega_0/H$ algebraic.

### Algebraic closure of the image of an embedding

Write $\operatorname{ac}(x)$ for the relative algebraic closure of $x(K)$ in the ambient field of a $`k`$-algebra embedding $x$, viewed as an intermediate field over $`k`$.
The definitions and comparison lemmas are in [P.M84045 73–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84045.lean#L73-L97) ([reading 79–103](../../Edition/P/AdditionalResults/R/RelativeAlgebraicClosureOfEmbeddings.lean#L79-L103)).
The lemma v934469 lifts an embedding through another injective algebra map when its range lies in the latter map's range.
It codomain-restricts to that range and uses the inverse of the algebra equivalence onto the range.
The resulting map has the prescribed composition.
Membership in $\operatorname{ac}(x)$ means precisely algebraicity over $x(K)$, by w451896.
If the ambient field is algebraically closed, so is $\operatorname{ac}(x)$, by w015082.
The implication w252582 reflects membership along another embedding $`s`$: if $s(c)\in\operatorname{ac}(s\circ x)$, then $c\in\operatorname{ac}(x)$.
It uses the field-range isomorphism induced by $`s`$ and the algebraicity transfer criterion for a commutative square with an injective ambient map and surjective coefficient-field map.
In the special case of the structure map of $K$ into an extension field, w069943 turns membership in its relative algebraic closure into algebraicity over $K$ itself.
The independence transfer v159054 is the analogous comparison for independent tuples.
Given an isomorphism $e:K\cong A$ and compatible maps into a common field, independence of the image tuple over $\operatorname{ac}(y)$ implies independence of the original tuple over $A$.
The coefficient map is the composition of $e^{-1}$ with $y$ restricted to $\operatorname{ac}(y)$.
Its compatibility with the ambient maps follows from the equality of the two maps on the image of $K$.

The simple cardinal lemmas w973213 and w312980 in [P.M84045 63–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84045.lean#L63-L70) ([reading 69–76](../../Edition/P/AdditionalResults/R/RelativeAlgebraicClosureOfEmbeddings.lean#L69-L76)) will exclude a tuple of length $d+1$.
If the original index type has cardinal $d$ and the relative transcendence degree is at most $d$, independence on its option type would give $d+1\le d$.
When the degree bound is only on the field generated by a set, lift the tuple to that field first.
These are the two versions used for the chosen pair and for pairs obtained by composition.

### Constructing an independent copy and controlling conjugate roots

In the helper mk, [P.M11196 10–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M11196.lean#L10-L19) ([reading 16–25](../../Edition/P/AdditionalResults/E/ExtendingEmbeddingsOverTranscendenceBases.lean#L16-L25)), let $w$ be a finite transcendence basis of $L/A$ and $\phi:A\to\Omega_0$ a $`k`$-algebra map.
Use $\phi$ as the $A$-algebra structure on $\Omega_0$.
The common-field theorem w758238 from P.M40362 gives an extension $\Omega/\Omega_0$ and an $A$-embedding of $L$ into $\Omega$ such that $\Omega$ is generated over $\Omega_0$ by the image of $L$ and the relative transcendence degree is that of $L/A$.
The finite-basis independence theorem w774972 gives independence of the image of $w$ over $\Omega_0$.
Restrict scalars to $`k`$ using the compatibility of $\phi$ on $`k`$.
The resulting $`k`$-algebra map $j:L\to\Omega$ satisfies

```math
j(\operatorname{algebraMap}_{A,L}(a))
=\operatorname{algebraMap}_{\Omega_0,\Omega}(\phi(a)).
```

This construction is used below with the field range of the first embedding as $A$.

For conjugates the helper w670872 in [P.M11196 22–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M11196.lean#L22-L40) ([reading 28–46](../../Edition/P/AdditionalResults/E/ExtendingEmbeddingsOverTranscendenceBases.lean#L28-L46)) takes $\Omega_0$ algebraically closed, an intermediate field $B$ over $`k`$ in $\Omega_0$, and $`F`$ intermediate in $K/k$.
Assume that any element of $K$ whose image in $\Omega_0$ lies in $B$ belongs to $`F`$.
Let $c\in\Omega_0$ be algebraic over $K$.
Suppose that for every $K$-algebra self-map $`s`$ of $\Omega_0$ and $c'$ with $s(c')=c$ we have $c'\in B$.
Then $c$ is algebraic over $`F`$.
To prove it, take the monic minimal polynomial $p$ of $c$ over $K$.
Its image in $\Omega_0[T]$ splits.
Each root $c'$ belongs to the relative algebraic closure of $K$ in $\Omega_0$.
The minimal-polynomial conjugacy theorem gives a $K$-algebra automorphism of that relative algebraic closure taking $c'$ to $c$.
Choose a transcendence basis of $\Omega_0$ over that closure.
The extension theorem w465195.w307637, applied to the induced map of the polynomial algebra on this basis, extends the map on coefficients to a field embedding of $\Omega_0$ into itself.
The embedding fixes $K$ and takes $c'$ to $c$.
The hypothesis therefore puts every root $c'$ in $B$.
Since the mapped minimal polynomial is monic and splits with all roots in the image of $B$, its coefficients also lie in the image of $B$.
The coefficient of the original polynomial in $K$ thus belongs to $`F`$ by the assumed preimage condition.
Lift all coefficients to a polynomial over $`F`$.
This polynomial is nonzero because its image is the monic $p$.
Its evaluation at \(c\) is zero by compatibility of polynomial evaluation.
This proves algebraicity over $`F`$.
The extension theorem is used as published here; the argument does not require the chosen transcendence basis of $\Omega_0$ to be finite.

### Comparing the degree with the intersection of closures

The scalar-extension lemma v341924 in [P.M32089 11–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32089.lean#L11-L16) ([reading 17–22](../../Edition/P/AdditionalResults/T/TranscendenceDegreeSpecialization.lean#L17-L22)) has $A$ algebraically closed of characteristic zero and a tower $A\subseteq\Omega_0\subseteq\Omega$.
Suppose $u$ is independent over $\Omega_0$, each $(v_i,u)$ is dependent over $A$, and the family $v$ is linearly independent over $A$.
The closure construction v072991 gives an intermediate field $`M`$ over $A$ in which $u$ is a transcendence basis after lifting.
All $v_i$ belong to $`M`$ by their dependence hypothesis.
The lifts of the $v_i$ retain linear independence over $A$.
Because $A$ is algebraically closed, every element of $`M`$ algebraic over $A$ lies in the scalar field.
Thus the relative-algebraic-closedness hypothesis of the scalar-extension theorem v341924 from P.M40362 holds for $M/A$.
Apply that theorem to the inclusion $M\hookrightarrow\Omega$, using independence of $u$ over $\Omega_0$.
It shows that the original $v_i$ are independent over $\Omega_0$.
This is the scalar-extension input for the intersection lemma.

The theorem v537254 in [P.M32089 19–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32089.lean#L19-L42) ([reading 25–48](../../Edition/P/AdditionalResults/T/TranscendenceDegreeSpecialization.lean#L25-L48)) assumes $\Omega_0$ algebraically closed and a compatible tower from $`k`$ through $`F`$ and $\Omega_0$ to $\Omega$.
Let $x:K\to\Omega$ and $z$ be a tuple in $K$ such that $u=x\circ z$ is independent over $\Omega_0$.
Let $Y$ be a nonempty family of embeddings $K\to\Omega_0$, with chosen member $y_0$.
The hypotheses are that $(x(a),u)$ is dependent over $\operatorname{ac}(y)$ for all $a\in K$, $y\in Y$, and that elements of $\Omega_0$ lying in every $\operatorname{ac}(y)$ are algebraic over $`F`$.
Then

```math
\operatorname{trdeg}_k K
\le \operatorname{trdeg}_k F+\#z.
```

Give $\Omega$ its $`F`$-algebra structure through $\Omega_0$.
Since $u$ is independent over $`F`$, choose by v072991 the intermediate field $N$ which is algebraic over $F(u)$ and contains all elements that are dependent upon $u$ over $`F`$.
It suffices to show $x(a)\in N$ for each $a\in K$.
Then v934469 lifts $x$ to $N$ and the transcendence-degree inequality follows from injectivity and the tower formula.

For this membership suppose instead $(x(a),u)$ is independent over $`F`$.
Extend the coefficient field to the relative algebraic closure $H$ of $`F`$ in $\Omega_0$; independence survives because $H/F$ is algebraic.
By mono all monomials in $(x(a),u)$ are linearly independent over $H$.
Apply w730013 with $B_y=\operatorname{ac}(y)$.
Its intersection condition holds by the assumption on elements algebraic over $`F`$.
To verify the finite-subfamily scalar-extension condition, note that every such $B_y$ is algebraically closed and of characteristic zero.
Each monomial in the tuple is the image under $x$ of a product of powers of the corresponding entries of $(a,z)$.
By the dependence hypothesis for every element of $K$, this monomial is dependent upon $u$ over $B_y$.
For any finite linearly independent subfamily over $B_y$, the preceding scalar-extension lemma therefore gives independence over $\Omega_0$.
The intersection criterion now gives independence over $\Omega_0$ of all monomials in $(x(a),u)$.
By mono the tuple itself is independent over $\Omega_0$.
Restricting scalars to $\operatorname{ac}(y_0)$ contradicts the dependence hypothesis at $y_0$.
Hence $x(a)\in N$ as required.
The tower formula and the basis of $N/F$ of cardinal $`\#z`$ finish the degree bound.

The auxiliary w708684 in [P.M32089 44–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32089.lean#L44-L48) ([reading 50–54](../../Edition/P/AdditionalResults/T/TranscendenceDegreeSpecialization.lean#L50-L54)) supplies the intersection condition in the situation of the main theorem.
Suppose $Y$ contains the given structure embedding $K\to\Omega_0$, and contains $s\circ x$ for every $K$-algebra self-map $`s`$ of $\Omega_0$.
Take $c$ in every $\operatorname{ac}(y)$.
The first membership makes $c$ algebraic over $K$.
For any $c'$ with $s(c')=c$, membership of $c$ in $\operatorname{ac}(s\circ x)$ and reflection w252582 give $c'\in\operatorname{ac}(x)$.
Apply w670872 with $B=\operatorname{ac}(x)$ and the given preimage condition for $`F`$.
It yields algebraicity of $c$ over $`F`$.

### The exact relative transcendence degree in the fibre theorem

In v892529 take the two relations $\rho,\rho'$ on pairs of embeddings specified by w811979.
The first relation is invariant under simultaneous composition with further embeddings.
Composing two instances of $\rho$ gives $\rho'$, and $\rho'$ bounds the corresponding relative transcendence degree by $d$.
Suppose $\rho_L(x,x')$ and

$$
\operatorname{trdeg}_{x(K)}x(K)(x'(K))=d.
$$

Embed $L$ into an algebraically closed field $\Omega_0$ via $\iota$.
Put $L_1=x(K)(x'(K))$ in $L$.
Lift $x'$ to $x_1':K\to L_1$ using v934469, so that its composition with the inclusion of $L_1$ equals $x'$.
The images of $x_1'$ generate $L_1$ over $x(K)$.
Choose a transcendence basis of $L_1/x(K)$ from these images.
Its cardinal is $d$ and hence its index type is finite.
Choose preimages $z_i\in K$ such that $x_1'(z_i)$ is that basis.
Use mk with the embedding of $x(K)$ into $\Omega_0$ which sends $x(a)$ to $\iota(x'(a))$.
We obtain an extension $\Omega/\Omega_0$ and a map $j:L_1\to\Omega$ extending it, with $u=j\circ x_1'\circ z$ independent over $\Omega_0$.
In particular the two maps in the common-field diagram satisfy

$$
j(x(a))=\operatorname{algebraMap}_{\Omega_0,\Omega}(\iota(x'(a))).
$$

The relation $\rho_\Omega(\iota\circ x',j\circ x_1')$ holds, with the first map composed into $\Omega$.
Indeed, after replacing that first map by the compatible map through $L_1$, invariance of $\rho$ twice reduces it to $\rho_L(x,x')$.

Define

$$
F=(x')^{-1}(\operatorname{ac}(x))\subseteq K.
$$

There is an injective map $`F\to\overline{x(K)}^{\,L}`$ induced by $x'$.
If $a\in K$ is algebraic over $`F`$, the image $x'(a)$ is algebraic over this relative algebraic closure by the algebraicity transfer lemma.
It therefore belongs to that closure since the latter is relatively algebraically closed in $L$.
This gives $a\in F$ and proves relative algebraic closedness of $`F`$ in $K$.
By definition every $a\in F$ has $x'(a)$ algebraic over $x(K)$, the third required conclusion.
It remains to prove $\operatorname{trdeg}_F K=d$.

For the upper bound use the $K$-algebra structure on $\Omega_0$ induced by $\iota\circ x'$.
Let

```math
Y=\{y:K\to\Omega_0\mid y=\iota\circ x'\ \text{or}\ \rho_{\Omega_0}(y,\iota\circ x')\}.
```

This set contains the structure embedding.
It also contains every $s\circ\iota\circ x$ for $K$-algebra self-maps $`s`$ of $\Omega_0$ in the indicated structure.
Indeed $\rho_L(x,x')$ transfers first by $\iota$ and then by $`s`$, while $`s`$ fixes the structure map $\iota\circ x'$.
Membership of an element $a\in K$ in the preimage of $\operatorname{ac}(\iota\circ x)$ implies $a\in F$ by reflection of algebraic closure membership along $\iota$.
The lemma w708684 now gives the required intersection condition for the fields $\operatorname{ac}(y)$ over $`F`$.

For the dependence condition of v537254, consider any $a\in K$ and the enlarged tuple $(j(x_1'(a)),u)$.
When $y=\iota\circ x'$, independence of this tuple over $\operatorname{ac}(y)$ would transfer by v159054 to independence over $x(K)$ of the tuple $(x_1'(a),x_1'\circ z)$ in $L_1$.
This contradicts $`\operatorname{trdeg}_{x(K)}L_1=d`$ by w973213.
When $`\rho_{\Omega_0}(y,\iota\circ x')`$ holds, compose it with $\rho_\Omega(\iota\circ x',j\circ x_1')$ after extending into $\Omega$.
By the relation hypothesis $\rho'_\Omega(y,j\circ x_1')$ holds, and the relative transcendence degree of the two field ranges is at most $d$.
Independence of the enlarged tuple over $\operatorname{ac}(y)$ would transfer to independence over $y(K)$.
All its entries are in the image of $j\circ x_1'$.
Apply w312980 to the generated field and the bound $d$ to rule this out.
Thus the dependence hypothesis holds in both branches.

Apply v537254 to $j\circ x_1'$ with the independent tuple $z$, the family $Y$, and $`F`$ to obtain

$$
\operatorname{trdeg}_k K\le\operatorname{trdeg}_k F+d.
$$

The extension $K/k$ is finitely generated, so it has a finite transcendence basis and its transcendence degree is finite.
In particular $\operatorname{trdeg}_k F$ is finite.
Use the tower formula to rewrite the left side and cancel the finite cardinal $\operatorname{trdeg}_k F$.
This gives $\operatorname{trdeg}_F K\le d$.
The finiteness argument is necessary for cancellation of cardinals in the proof.

For the opposite bound the tuple $x'\circ z$ in $L$ is independent over $x(K)$, by the choice of basis in $L_1$ and injectivity of inclusion.
Independence persists over the relative algebraic closure of $x(K)$ in $L$ because it is algebraic over $x(K)$.
Use the map $`F\to\overline{x(K)}^{\,L}`$ induced by $x'$ and the compatible ambient embedding $x':K\to L$ to reflect independence to $z$ over $`F`$.
Its cardinal is $d$, so $d\le\operatorname{trdeg}_F K$.
The two bounds prove equality.
The theorem thus produces the field, the required relative algebraic-closedness and the exact degree, and the algebraicity property for every element of that field.
The original assembly P.M40064 39 invokes v892529 before the high-order descent in line 40.

## The ideal generated by high-order series

The ideal-generation theorem w823793 is proved by w266859 in [P.M89037 124–150](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89037.lean#L124-L150) ([reading 130–156](../../Edition/P/AdditionalResults/T/TaylorSeriesPrimeIdealArguments.lean#L130-L156)).
It uses the high-order algebraicity implication w163397, not an assumption that the series ideal has finite colength.
There are two steps: prove that every prime containing the high-order family contains the variables, and replace the union over positive grades by a finite family at a single positive grade.
The second step also makes the exponents of the pure powers uniform.

### The common-grade radical argument

The general lemma w441847 in [P.M89037 8–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89037.lean#L8-L41) ([reading 14–47](../../Edition/P/AdditionalResults/T/TaylorSeriesPrimeIdealArguments.lean#L14-L47)) works in a commutative ring $A$.
Let $x_i$ be indexed by a finite type and $G_j$ be a set of elements for each natural number $`j`$.
Assume that for positive $j,m$, $s\in G_j$ implies $s^m\in G_{jm}$.
Assume also that every prime ideal containing all $G_j$ for $j>0$ contains every $x_i$.
Write

```math
I=\operatorname{span}_{\mathrm{ideal}}\{s:\exists j>0,\ s\in G_j\}.
```

The radical of $I$ is the intersection of the primes containing $I$.
The prime hypothesis therefore puts every $x_i$ in the radical.
For each $`i`$ there exists $n_i$ with $x_i^{n_i}\in I$.
By the finite-support property of ideal span, choose a finite subset $T_i$ of the union of the positive-grade families such that

$$
x_i^{n_i}\in (T_i).
$$

The union $T$ of the finitely many $T_i$ is finite.
For each $s\in T$ choose a grade $j_s>0$ with $s\in G_{j_s}$.
The proof chooses $j_s=1$ outside $T$ when extending this function to the whole ring.
Put $J=\prod_{s\in T}j_s$; this is positive, including when $T$ is empty.
Every $j_s$ for $s\in T$ divides $J$.
By the power hypothesis,

$$
s^{J/j_s}\in G_J.
$$

Indeed $J/j_s>0$ and $j_s(J/j_s)=J$ in natural numbers.
Let $S$ be the finite image of $T$ under this power operation.
Each member $`s`$ of $T$ belongs to the radical of the ideal $(S)$, because the corresponding positive power of $`s`$ is a generator.
As $x_i^{n_i}$ lies in $(T_i)$, it lies in the radical of $(S)$.
Radical membership for the power implies radical membership for $x_i$ itself.
Thus choose $N_i$ such that $x_i^{N_i}\in(S)$.
Take the finite supremum $N=\sup_i N_i$; ideal membership persists on increasing a power.
This yields the positive common grade $J$, the finite family $S\subseteq G_J$, and $x_i^N\in(S)$ for every $`i`$.
The proof uses the product of the grades, not an assumption that any $G_j$ is nested or closed under sums.

### The field specialization at a prime

The lemma w510364 in [P.M89037 43–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89037.lean#L43-L45) ([reading 49–51](../../Edition/P/AdditionalResults/T/TaylorSeriesPrimeIdealArguments.lean#L49-L51)) takes a prime ideal $P$ of a $`k`$-algebra $A$.
Its residue field $L$ has the induced $`k`$-algebra structure.
The map $\phi:A\to L$ has $\phi(a)=0$ exactly when $a\in P$.
This is the map to the residue field of a prime, so no assumption that $P$ was maximal in $A$ is needed.

The lemma w084031 in [P.M89037 47–62](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89037.lean#L47-L62) ([reading 53–68](../../Edition/P/AdditionalResults/T/TaylorSeriesPrimeIdealArguments.lean#L53-L68)) takes $\phi:K[[X_\sigma]]\to L$ over $`k`$ and a map $x:K\to L$ with $x(a)=\phi(C(a))$.
Suppose $\phi(X_i)$ is algebraic over the field range $x(K)$.
If it were nonzero, there would be a polynomial $p$ over $x(K)$ vanishing at it and with nonzero constant coefficient.
The nonzero constant condition follows from nonzeroness of the algebraic element; the proof uses the algebraicity lemma with the element in the non-zero-divisors.
Lift every polynomial coefficient to $K$ via $x$, writing $x(c_n)=p_n$.
In particular $c_0\ne0$.
The series

$$
v=\sum_{n=0}^{\deg p}C(c_n)X_i^n
$$

has constant coefficient $c_0$.
It is a unit in the formal power series ring by the unit criterion.
But $\phi(v)=p(\phi(X_i))=0$, by compatibility of $x$ and $\phi$ on constants.
The image of a unit under a ring homomorphism to a field cannot be zero.
Hence $\phi(X_i)=0$.
This argument does not evaluate an infinite formal series at a scalar or use convergence; it maps the finite polynomial expression through the given algebra map.

### Recovering the Taylor image of a coordinate

For use in the prime argument, v957874 in [P.M89037 64–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89037.lean#L64-L91) ([reading 70–97](../../Edition/P/AdditionalResults/T/TaylorSeriesPrimeIdealArguments.lean#L70-L97)) determines a series $`s`$ over a characteristic-zero field from its coefficient derivative relations.
Assume for every variable $`\ell`$ and exponent $\alpha$,

```math
(\alpha_\ell+1)[s]_{\alpha+e_\ell}
=[\mathbf{1}_{\ell=i}]_\alpha.
```

The expression on the right is the coefficient of the constant series $1$ if $`\ell=i`$, and of the zero series otherwise.
The conclusion is $`s=C([s]_0)+X_i`$.
At the zero exponent the coefficients of the two sides agree by definition.
For a nonzero exponent $`\beta`$, choose $`\ell`$ with $`\beta_\ell>0`$ and write $\beta=\alpha+e_\ell$.
The integer $\alpha_\ell+1$ is nonzero in the field.
If $`\ell=i`$ and $\alpha=0$, the relation gives $`[s]_{e_i}=1`$.
If $`\ell=i`$ and $`\alpha\ne0`$, the right-hand coefficient is zero and cancellation gives $`[s]_\beta=0`$.
If $\ell\ne i$, the right-hand coefficient is again zero.
In this last case $`\beta`$ cannot equal $e_i$ because its $`\ell`$th coordinate is positive.
Thus all coefficients at nonzero exponents agree with those of $X_i$.
Apply this to $s=\tau(t_i)$, with the Taylor derivative rule and the dual-frame equations $D_\ell(t_i)=\mathbf{1}_{\ell=i}$.
The constant coefficient is $t_i$.
This recovers $\tau(t_i)=C(t_i)+X_i$ from the given Taylor frame, without invoking a separate existence theorem for a new frame.

### Positive powers of a filtered series and its order

The representation lemmas in [P.M89037 96–114](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89037.lean#L96-L114) ([reading 102–120](../../Edition/P/AdditionalResults/T/TaylorSeriesPrimeIdealArguments.lean#L102-L120)) give the closure required by the common-grade argument.
The lemma w516983 replaces an arbitrary finite index type by a finite initial segment, preserving the membership condition on the first tuple.
For w370546, if $`s`$ and $r$ have filtered representations from submodules $U$ and $V$, expand their product as a sum over pairs of the two index types.
The first tuple consists of products $u_i v_j\in UV$; the second consists of products $c_i d_j$ in $`F`$.
This gives a representation from $UV$.
The lemma w637111 then gives membership of $s^{m+1}$ in the filtered set for $U^{m+1}$ by induction on $m$.
The base case is exactly the membership of $`s`$ in the set for $U$.
The successor multiplies the previous representation by that of $`s`$.
The statement here concerns positive powers, which is enough for the grade argument.
The separate order inequality v182947 in [P.M89037 117–122](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89037.lean#L117-L122) ([reading 123–128](../../Edition/P/AdditionalResults/T/TaylorSeriesPrimeIdealArguments.lean#L123-L128)) states

```math
a\le\operatorname{ord}s\ \Longrightarrow\ am\le\operatorname{ord}(s^m).
```

Induct on the natural number $m$ using the inequality for the order of a product.
The zero-power case is the trivial nonnegative lower bound.
The result remains valid for the zero series with order top.

### Applying the radical criterion to the vanishing implication

In w266859 let

```math
G_j=\{s\in w380327(\tau,U^j): aj\le\operatorname{ord}s\}.
```

For positive $j,m$, the two preceding power lemmas give $s^m\in G_{jm}$.
Take an arbitrary prime $P$ in the formal power series ring over $K$ containing all $G_j$ with $j>0$.
Let $L,\phi$ be its residue field and specialization map from w510364.
Define

$$
x(b)=\phi(C(b)),\qquad
f(c)=\phi(\operatorname{map}_{F,K}(\tau(c))).
$$

Both are $`k`$-algebra maps with the scalar structures in w163397.
For each representation by $u_\ell\in U^j$, $c_\ell\in F$ of order at least $aj$, the represented series lies in $P$ by the prime hypothesis.
Its image under $\phi$ is therefore zero.
Expanding the finite sum shows that

$$
\sum_\ell x(u_\ell)f(c_\ell)=0.
$$

This is precisely the antecedent of the high-order algebraicity implication for the pair $x,f$.
Apply it to $t_i$ to obtain algebraicity of $f(t_i)$ over $x(K)$.
The coordinate identity from v957874 gives

$$
f(t_i)=x(\operatorname{algebraMap}_{F,K}(t_i))+\phi(X_i).
$$

The first summand belongs to the field range of $x$ and is algebraic over it.
Subtracting it shows that $\phi(X_i)$ is algebraic over that field.
The unit argument w084031 forces $\phi(X_i)=0$.
By the kernel criterion this means $X_i\in P$.
The prime hypothesis of w441847 now holds, with $x_i=X_i$.
Apply that lemma to obtain one positive grade $J$, a finite family in $G_J$, and a common power $N$ of all variables in its ideal.
This proves w823793.
The assembly records it in P.M40064 41.
Neither the prime proof nor the passage to a common grade requires ratio generation of $U$; that hypothesis is needed in the subsequent counting step.

## Constructing a large family from the high-order ideal

The proof of w171515 in [P.M76395 114–130](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76395.lean#L114-L130) ([reading 120–136](../../Edition/P/AdditionalResults/D/DescendedHeightWitnessCounting.lean#L120-L136)) turns the high-order family and pure powers furnished by w823793 into a bound on the number of leading exponents.
Its underlying finite-family construction is ring-theoretic; the coefficient-space calculation is a separate rank argument.
The condition of independence in the ring-theoretic construction is stronger than independence over the constant field.

### Adjoining an ideal generator without losing unit independence

Let $R$ be a commutative $K$-algebra, where $K$ is a field, and let $\mathfrak m$ be an ideal.
Assume that for each $r\in R$ there is $c\in K$ with $r-C(c)\in\mathfrak m$, where $C$ denotes the scalar map.
The definitions v658437 and P in [P.M81133 49–52](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L49-L52) ([reading 55–58](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L55-L58)) are as follows.
A finite tuple $g$ is unit-independent when every relation

$$
\sum_i b_i g_i=0,\qquad b_i=0\ \text{or}\ b_i\in R^\times
$$

has all $b_i=0$.
For a set $E$ and ideals $J,I$, the predicate $P(K,E,J,I)$ asks for a finite tuple $g_i\in E\cap I$ which is unit-independent and such that

```math
I\subseteq J+\operatorname{span}_K\{g_i\}.
```

Here the right hand side is a sum of $K$-submodules, not the ideal generated by the family together with $J$.

The extension lemma v791119 in [P.M81133 54–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L54-L82) ([reading 60–88](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L60-L88)) assumes $P(K,E,J,I)$ and an element $g\in E$ with $\mathfrak m g\subseteq I$.
It extends the predicate to $I+(g)$.
If $g\in I$, the new ideal equals $I$ and the old witness suffices.
Otherwise prepend $g$ to the existing tuple $(f_i)$.
All entries belong to $E$ and to the new ideal.
For a unit-or-zero relation involving the new tuple, the coefficient $b_0$ of $g$ must be zero.
Indeed the other terms all lie in $I$, so $b_0g\in I$.
If $b_0$ were a unit, multiplying by its inverse would imply $g\in I$, contrary to the branch hypothesis.
After removing the zero term the old unit-independence property forces the remaining coefficients to be zero.

For the spanning property write an element of $I+(g)$ as $y+rg$, with $y\in I$.
Choose $c\in K$ such that $r-C(c)\in\mathfrak m$.
Then

$$
y+rg=\bigl(y+(r-C(c))g\bigr)+cg.
$$

The first parenthesis lies in $I$ by the assumed multiplication condition.
It therefore lies in $`J+\operatorname{span}_K\{f_i\}`$ by the old spanning property.
The last term is in the enlarged scalar span.
This proves the spanning property without requiring the new generator to be independent modulo $J$.

The finite-set extension w260479 in [P.M81133 83–92](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L83-L92) ([reading 89–98](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L89-L98)) assumes a finite $T\subseteq E$ with $\mathfrak m g\subseteq I$ for each $g\in T$.
It proves the predicate for $I+(T)$ by finite-set induction.
The empty case changes nothing.
In the successor case the previously adjoined elements enlarge $I$, so the multiplication condition for the next element still holds.
Thus the singleton extension applies at every stage.

### The two decreasing ideal inductions

The theorem v113546 in [P.M81133 93–124](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L93-L124) ([reading 99–130](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L99-L130)) takes finite sets $S,Y\subseteq R$ with $\mathfrak m=(Y)$.
Write $A=(S)$ and assume $\mathfrak m^B\subseteq A$.
For a fixed natural number $`j`$, suppose

$$
S^iY^d\subseteq E\qquad(i<j,\ d<B).
$$

Here the powers of sets mean products of the indicated numbers of elements, not the image of an elementwise power map.
The desired predicate is $P(K,E,A^j,R)$.
The identity

$$
(S^iY^d)=A^i\mathfrak m^d
$$

follows from the product and power identities for ideal spans.
Finiteness of the set on the left follows from w252397 (lines 42–45), by induction for powers of finite sets and finiteness of the product.

Fix $i<j$ and assume the predicate for $I=A^{i+1}$.
The inner decreasing induction proves it for

$$
I_d=A^{i+1}+A^i\mathfrak m^d
\qquad(0\le d\le B).
$$

At $d=B$, the inclusion $\mathfrak m^B\subseteq A$ gives $A^i\mathfrak m^B\subseteq A^{i+1}$.
Thus $I_B=A^{i+1}$, the hypothesis of the inner induction.
For the step from $d+1$ to $d$, the finite set to adjoin is $S^iY^d$.
It lies in $E$ because $i<j$ and $d<B$.
For $g$ in that set and $r\in\mathfrak m$, the product $rg$ belongs to $A^i\mathfrak m^{d+1}$.
It is therefore in $I_{d+1}$, giving the hypothesis of the finite-set extension.
The resulting ideal is

$$
I_{d+1}+(S^iY^d)
=A^{i+1}+A^i\mathfrak m^{d+1}+A^i\mathfrak m^d
=I_d.
$$

The last equality uses $\mathfrak m^{d+1}\subseteq\mathfrak m^d$.
At the end of the inner induction, $I_0=A^{i+1}+A^i=A^i$.

The outer induction is decreasing from $i=j$ to $i=0$.
For $i=j$ choose the empty tuple, which is unit-independent and spans the zero submodule; the containment of $A^j$ in itself plus that span is immediate.
At each predecessor apply the inner induction with the witness already obtained for $A^{i+1}$.
The result at $i=0$ is the predicate for the whole ring because $A^0=R$.
This produces a unit-independent finite tuple from $E$ whose constant-field span, together with $A^j$, contains every element of $R$.
No claim is made that the tuple is a basis of the quotient by $A^j$.

### The variable ideal and the number of low-order coefficients

Specialize to $R=K[[X_1,\ldots,X_q]]$ and $\mathfrak m=(X_1,\ldots,X_q)$.
The proof of w125775 in [P.M81133 164–184](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L164-L184) ([reading 170–190](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L170-L190)) gives membership in $\mathfrak m$ for any series $r$ with zero constant coefficient.
For each nonzero exponent $\gamma$, choose an index $i(\gamma)$ with $\gamma_{i(\gamma)}>0$.
Define $p_i$ by assigning $[\gamma]r$ to it when $\gamma\ne0$ and $i(\gamma)=i$, and zero otherwise.
In particular all $p_i$ have zero constant coefficient.
The coefficient of $\sum_i p_i$ at a nonzero exponent equals the coefficient of $r$ there, because exactly one index was chosen.
The zero coefficients also agree.
Thus $r=\sum_i p_i$ by extensionality.
Whenever $\gamma_i=0$, the coefficient of $p_i$ at $\gamma$ is zero.
The variable-divisibility criterion gives $X_i\mid p_i$.
So each $p_i$ belongs to the variable ideal and their finite sum does too.
Taking $c=[0]r$ gives $r-C(c)\in\mathfrak m$, which is v807956 in lines 185–187.
This verifies the scalar-reduction hypothesis of the two ideal inductions.

The order estimate v121985 in [P.M81133 188–203](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L188-L203) ([reading 194–209](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L194-L209)) assumes that every element of $S$ has order at least $`a`$.
It proves that every element of $(S)^j$ has order at least $aj$.
First use ideal-span induction to establish the lower bound $`a`$ on $(S)$ itself.
The zero series has order top.
The sum inequality is $\min(\operatorname{ord}r,\operatorname{ord}s)\le\operatorname{ord}(r+s)$, and multiplying by an arbitrary series cannot reduce the lower bound.
The induction on $`j`$ starts at $j=0$, when the desired lower bound is zero on the whole ring.
In the successor step use submodule product induction.
For a product of elements from $(S)^j$ and $(S)$, the order is at least the sum of their orders, hence at least $a(j+1)$.
The sum step preserves the lower bound.
This is why the ideal power, not just the finite set of products of generators, has the order restriction.

The lower-rank lemma low in [P.M81133 204–237](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L204-L237) ([reading 210–243](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L210-L243)) assumes $q>0$, an ideal $J$ all of whose elements have order at least $D$, and a tuple $g$ of length $n$ whose scalar span together with $J$ contains the whole series ring.
It gives

$$
\binom{D+q-1}{q}\le n.
$$

If $D=0$, the binomial coefficient is zero since $q>0$.
In the successor case write $D=D_0+1$.
The finite index type $\iota$ in the proof consists of multi-indices on $\operatorname{Option}(\mathrm{Fin}(q))$ of total degree exactly $D_0$.
The extra coordinate at none is a slack coordinate.
The map $\gamma\mapsto\gamma|_{\mathrm{some}}$ drops that coordinate.
It is injective because the omitted coordinate is determined by

$$
\gamma(\mathrm{none})+|\gamma|_{\mathrm{some}}=D_0.
$$

The antidiagonal cardinality formula gives

$$
|\iota|=\binom{D_0+q}{q}=\binom{D+q-1}{q}.
$$

Consider the $K$-linear map $\pi:R\to K^\iota$ which takes the coefficients at the exponents $\gamma|_{\mathrm{some}}$.
It is surjective: extend an arbitrary function on $\iota$ by zero to the remaining exponents using injectivity of the restriction map.
For every $f\in J$ all these coefficients vanish because their degrees are at most $D_0<D$.
Decompose a series realizing any desired coefficient vector as $y+z$, with $y\in J$ and $`z\in\operatorname{span}_K\{g_i\}`$.
Then $\pi(y)=0$, so the desired vector lies in the span of the $\pi(g_i)$.
This span is the entire $K^\iota$.
Its dimension is $|\iota|$, and a spanning family of length $n$ implies the stated lower bound.
The proof uses only a spanning property and the lower bound on orders, not independence of the images of the $g_i$ in the quotient.

### Clearing a denominator in a fixed grade

Return to the filtered series over a coefficient field $F\subseteq K$ with submodule $U$ over $`k`$.
The lemma v455516 in [P.M81133 127–159](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L127-L159) ([reading 133–165](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L133-L165)) supplies simultaneous numerator and denominator membership in a common grade.
If $`a`$ belongs to the intermediate field generated by ratios of members of $U$, there are $c\in\mathbb N$ and $w\ne0$ with

$$
w\in U^c,\qquad wa\in U^c.
$$

The proof is induction on the intermediate-field adjoin.
For a generating ratio $g/g'$, if $g'=0$ the totalized division is zero, so use $c=0,w=1$.
Otherwise take $c=1,w=g'$.
For a scalar in $`k`$, take $c=0,w=1$ because all scalars belong to $U^0$.
For a sum $a+b$ use witnesses $(c,w)$ and $(d,v)$ for the summands and take $(c+d,wv)$.
The numerator is

$$
wv(a+b)=(wa)v+w(vb)
$$

and both terms lie in the common grade $U^{c+d}$.
For a product use the same denominator; the numerator is $(wa)(vb)\in U^{c+d}$.
For inversion at a nonzero $`a`$, use denominator $wa$ and numerator $w$, both in grade $c$.
The new denominator is nonzero since both factors are nonzero.
At $a=0$, its inverse is zero and the existing nonzero denominator still works.
This proof does not require $1\in U$.

The filtered representation calculus of [P.M76395 11–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76395.lean#L11-L42) ([reading 17–48](../../Edition/P/AdditionalResults/D/DescendedHeightWitnessCounting.lean#L17-L48)) provides singleton filtered sums $C(u)\operatorname{map}(\tau(c))$, constants with $u\in U$, and closure under finite addition by concatenating the representations.
Every coefficient of a filtered series for $U$ is in $\operatorname{span}_F U$: it is the sum of the first tuple entries multiplied by scalar coefficients of the Taylor images.
Products of filtered sums for $U^n$ and $U^m$ lie in the set for $U^{n+m}$ by expanding over the product of the index types.
These facts are used with the same Taylor map throughout.

Define the predicate w915273 as in [P.M76395 44–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76395.lean#L44-L69) ([reading 50–75](../../Edition/P/AdditionalResults/D/DescendedHeightWitnessCounting.lean#L50-L75)):

$$
D_n(g)\quad\Longleftrightarrow\quad
\exists w\in K^\times,\ C(w)g\in w380327(\tau,U^n).
$$

If $D_n(g)$ and $D_m(g')$ hold, multiply the nonzero witnesses and use the filtered-product lemma to get $D_{n+m}(gg')$.
Since $U\ne0$, choose $u\ne0$ in $U$.
The constant $C(u^n)$ is a filtered series for $U^n$, giving $D_n(1)$ for every $n$, including zero.
If $n\le m$, multiply by this witness for $1$ at grade $m-n$ to pass from $D_n(g)$ to $D_m(g)$.
This establishes monotonicity of the scaled predicate even though the original submodule powers need not be nested.
For a set $T$ of series with $D_n(g)$ for all $g\in T$, induction on $`i`$ now gives $D_{ni}(g)$ for every $g\in T^i$.
At $i=0$ use the witness for $1$; at the successor multiply the two witnesses.

When ratios generate $K$, apply v455516 to the image of a Taylor coordinate $t_i$ in $K$.
It gives $w\ne0$ with $w$ and $wt_i$ both in $U^c$.
Using the Taylor coordinate identity,

$$
C(w)X_i=C(w)\operatorname{map}_{F,K}(\tau(t_i))+C(-wt_i).
$$

Both summands are filtered sums from $U^c$, the first a singleton and the second a constant.
Closure under addition gives $D_c(X_i)$.
This is w621362 in [P.M76395 74–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76395.lean#L74-L82) ([reading 80–88](../../Edition/P/AdditionalResults/D/DescendedHeightWitnessCounting.lean#L80-L88)).
The finite-dimensionality lemma v460242 in lines 70–73 uses a finite spanning set over $`k`$ and the scalar-tower span identity to obtain finite dimension over $`F`$ of the $`F`$-span.
The sum lemma w724403 in lines 83–86 follows by sum induction and the zero constant, and will allow the full rectangular coefficient family to lie in a single filtered series set.

### A large unit-independent family with bounded scaled grade

In w083519, [P.M76395 87–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76395.lean#L87-L98) ([reading 93–104](../../Edition/P/AdditionalResults/D/DescendedHeightWitnessCounting.lean#L93-L104)), suppose $U\ne0$, $q>0$, and $S$ is a finite family with $D_1(s)$ and order at least $`a`$ for every $s\in S$.
Suppose each $X_i$ satisfies $D_c(X_i)$ and $\mathfrak m^B\subseteq(S)$ for the variable ideal $\mathfrak m$.
For $`j`$ satisfying $cB\le j$, the goal is a family $`g_\ell`$ of length $n$ satisfying

$$
D_{2j}(g_\ell),\qquad v658437(g),\qquad
\binom{aj+q-1}{q}\le n.
$$

To apply the two decreasing ideal inductions, take $`Y=\{X_i\}`$ and $`E=\{g:D_{2j}(g)\}`$.
For $i<j$, $d<B$, an element of $S^iY^d$ is a product of an element of $S^i$ and an element of $Y^d$.
The scaled-power lemmas put these factors in grades $`i`$ and $cd$.
Their product satisfies the scaled predicate at grade $i+cd$.
The inequalities $i<j$ and $cd\le cB\le j$ give $i+cd\le2j$.
Monotonicity of the scaled predicate therefore places the product in $E$.
The scalar-reduction hypothesis for $\mathfrak m$ is v807956.
Apply v113546 to obtain a finite tuple in $E$ that is unit-independent and whose scalar span together with $(S)^j$ contains the whole ring.
The order bound v121985 gives lower order $aj$ on $(S)^j$.
Apply low with $D=aj$ to obtain the required lower bound on $n$.
All three conclusions are obtained for the same tuple.

### Counting the leading exponents of a rectangular coefficient family

The lemma lead in [P.M81133 238–247](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L238-L247) ([reading 244–253](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L244-L253)) says that if all coefficients of $`s`$ of degree smaller than $|\gamma|$ vanish, then

```math
[\gamma](\phi s)=[0]\phi\,[\gamma]s.
```

In the product coefficient sum, the pair $(0,\gamma)$ gives the displayed term.
For every other pair $(\alpha,\beta)$ with $\alpha+\beta=\gamma$, $`\alpha\ne0`$ and $|\beta|<|\gamma|$.
The coefficient of $`s`$ there is zero.
Thus the leading coefficient obeys the scalar law even for multiplication by a nonconstant series.

The counting theorem v655071 in [P.M81133 248–280](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81133.lean#L248-L280) ([reading 254–286](../../Edition/P/AdditionalResults/L/LeadingExponentDimensionCounting.lean#L254-L286)) takes a ring map $\tau:F\to R$ with constant coefficient the scalar inclusion.
Let $`(g_\ell)_{\ell<n}`$ be unit-independent, $`w_\ell\in K^\times`$, and $(u_i)_{i<r}$ an $`F`$-linearly independent family in $K$.
Let $Z$ be a set of series containing all the expressions

$$
T(c)=\sum_{\ell,i}\tau(c_{\ell i})C(u_i)C(w_\ell)g_\ell,
\qquad c_{\ell i}\in F.
$$

Every coefficient of every series in $Z$ is assumed to lie in a finite-dimensional $`F`$-submodule $V$ of $K$.
Assume the degree-lexicographic leading exponents of its nonzero series lie in a finite set $G$.
Then

$$
rn\le |G|\dim_F V.
$$

The proof treats $T$ as an additive map from the space of rectangular coefficient arrays.
It satisfies $T(fc)=\tau(f)T(c)$ for $f\in F$ by the ring-map property.
It is important that $T$ need not be $`F`$-linear for the constant-field action on series.

To prove injectivity, suppose $T(c)=0$ and group by the index $`\ell`$.
Write

$$
b_\ell=C(w_\ell)\sum_i\tau(c_{\ell i})C(u_i).
$$

The constant coefficient of $b_\ell$ is $w_\ell\sum_i c_{\ell i}u_i$, with scalars mapped into $K$.
If this coefficient is zero, cancellation of $w_\ell\ne0$ and independence of $(u_i)$ show that every $c_{\ell i}$ in that row is zero.
In particular the entire series $b_\ell$ is then zero.
If the constant coefficient is nonzero, $b_\ell$ is a unit.
Hence each $b_\ell$ is either zero or a unit.
The grouped relation $\sum_\ell b_\ell g_\ell=0$ and unit independence imply $b_\ell=0$ for every $`\ell`$.
Taking constant coefficients once again gives all $c_{\ell i}=0$.
Thus $T$ is injective.
The use of unit independence cannot be replaced here by ordinary $K$-linear independence of $g$, since the coefficients $b_\ell$ are themselves formal series.

Apply the abstract leading-index counting lemma up from P.M81133 7–40 to the domain of arrays, using coefficient maps $c\mapsto[\gamma]T(c)$ in degree-lexicographic order.
They take values in $V$ by the assumptions on $Z$.
When all earlier coefficients vanish, all coefficients of strictly lower total degree vanish.
The identity $T(fc)=\tau(f)T(c)$ and lead give exactly the conditional scalar law of up.
Joint vanishing of all coefficient maps implies $T(c)=0$ by extensionality, and hence $c=0$.
The possible least nonzero indices lie in $G$ by the defining assumption on $Z$.
The domain dimension is $nr$ because it is the space of arrays indexed by $\mathrm{Fin}(n)\times\mathrm{Fin}(r)$.
The conclusion of up is the desired inequality.

### Instantiating the rectangular family and the eventual bound

The theorem w938614 in [P.M76395 99–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M76395.lean#L99-L111) ([reading 105–117](../../Edition/P/AdditionalResults/D/DescendedHeightWitnessCounting.lean#L105-L117)) takes a finitely generated $U$ and a unit-independent family $g$ of length $n$ satisfying $D_{2j}(g_\ell)$.
Choose nonzero multipliers $w_\ell$ realizing those predicates.
Choose a family $u_i\in U^j$ that is $`F`$-independent and spans $\operatorname{span}_F U^j$; its length is $r=\dim_F\operatorname{span}_F U^j$.
Finite-dimensionality of this span and of $\operatorname{span}_F U^{3j}$ follows from finite generation and v460242.
The ring map for v655071 is the given Taylor map on $`F`$ composed with coefficient inclusion into $K$.
Use $Z=w380327(\tau,U^{3j})$ and $`V=\operatorname{span}_F U^{3j}`$.
Each product in the rectangular sum is a product of a singleton filtered sum from $`U^j`$ and a scaled $`g_\ell`$ from $U^{2j}$.
It therefore lies in the filtered set for $U^{j+2j}=U^{3j}$.
Closure under finite sums puts all $T(c)$ in $Z$.
The coefficient-in-span lemma puts their coefficients, and those of every other member of $Z$, in $V$.
The finite set of leading exponents in v655071 is now precisely the set w047340 for $U^{3j}$, assuming its finiteness.
Thus

```math
\dim_F\operatorname{span}_F U^j\;n
\le
\bigl|w047340(\tau,U^{3j})\bigr|\dim_F\operatorname{span}_F U^{3j}.
```

Finally, in w206821 take the finite family $S\subseteq w380327(\tau,U)$ of order at least $`a`$, whose ideal contains $X_i^N$ for all $`i`$.
The Taylor-coordinate theorem and ratio generation give a grade $c_i$ with $D_{c_i}(X_i)$ for every variable.
Take $c=\sup_i c_i$ and use scaled monotonicity to put every variable in grade $c$.
For $s\in S$, use the multiplier $1$ and the original filtered membership to obtain $D_1(s)$.
Since every variable has a power in $(S)$, the variable ideal lies in its radical.
That ideal is finitely generated by the variables, so some power $\mathfrak m^B$ lies in $(S)$.
For all $`j`$ beyond the fixed threshold $cB$, w083519 produces the large unit-independent family with $D_{2j}$ witnesses and length at least $\binom{aj+q-1}{q}$.
Whenever the leading-exponent set for $U^{3j}$ is finite, apply w938614 to this family and substitute the lower bound on its length.
This proves

$$
\dim_F\operatorname{span}_F U^j\binom{aj+q-1}{q}
\le
\bigl|w047340(\tau,U^{3j})\bigr|\dim_F\operatorname{span}_F U^{3j}
$$

eventually in $`j`$, with the finiteness condition as in the original statement.
The fixed threshold $cB$ need not be computed explicitly in this argument.
The result is recorded in P.M40064 42 and supplies the counting input used in the next box-extraction argument.

## The counting argument over a positive-dimensional coefficient field

The auxiliary lemma low is in [P.M08380, lines 65–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L65-L95).
Write

```math
G(n_0)=n_0!\,(2\cdot3^{n_0})(2\cdot2^{n_0}\cdot3+1)^{n_0}.
```

This is the constant w488808 in the source.
The hypotheses include $n\le n_0$, $q+1\le n_0$, and $\operatorname{trdeg}_F K\le n_0$.
There are $q+1$ Taylor variables over $`F`$.
The submodule $U$ is finitely generated, nonzero, and satisfies ratio generation.
The high-order algebraicity predicate holds for $a>0$, and the order bound holds with $T=2\cdot2^n a$.
The desired output is a positive exponent $e$, a box of size $N$ for $U^e$ over $`F`$, and

$$
ae\le3n_0(2G(n_0))N.
$$

The ideal-generation input w823793 is stated in [P.M32806, lines 55–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L55-L56).
Applied to the high-order algebraicity assumption, it gives a positive $j_1$, a finite family $S$ of series for $U^{j_1}$, and a natural number $N_1$.
Every series in the family has order at least $aj_1$.
The ideal generated by the family contains the pure powers $X_i^{N_1}$ for all Taylor variables.
This supplies precisely the high-order and ideal hypotheses of the counting statement.
The proof does not replace this input by an independent dimension estimate.

Put $V=\operatorname{span}_F(U^{j_1})$.
Finite generation passes from $U$ to its positive power and then to this span.
The submodule $V$ is nonzero since $U$ is nonzero.
The growth input w771207 in [P.M32806, lines 41–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L41-L42) gives frequently, for $`j`$ tending to infinity,

$$
\dim_F V^{3j}\le2\cdot3^{n_0}\dim_F V^j.
$$

Here the upper transcendence-degree hypothesis permits the exponent $n_0$ in the bound.
The counting input w171515 in [lines 57–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L57-L59) gives an eventual inequality, conditional on finiteness of the indicated leading-exponent set.
For this input, ratio generation and nonzeroness have passed to $U^{j_1}$.
The high-order family and the pure powers in its ideal were provided by w823793.
The proof intersects this eventual condition with the eventual inequality $j>G(n_0)$ and the frequent growth bound.
Thus it obtains a single $`j`$ for which all three statements hold.
In particular $`j`$ is positive.
It is important that the growth bound is only needed frequently; it is not strengthened to a bound for every large $`j`$.

For this $`j`$, set

$$
A=aj_1j,\qquad B=2\cdot2^n a\bigl(j_1(3j)\bigr).
$$

Let $I$ be the finite cardinality of the leading-exponent set for $(U^{j_1})^{3j}$.
The upper order bound and w431664 bound the degree of each of these exponents by $B$.
They also establish the finiteness condition for the counting input.
Let $R=\dim_F V^j$.
The nonzero finitely generated submodule $V^j$ has $R>0$.
The span comparison above and the counting estimate yield

$$
R\binom{A+q}{q+1}\le I\dim_F V^{3j}.
$$

Using the frequent growth inequality bounds the right-hand side by $I(2\cdot3^{n_0})R$.
Cancelling the positive $R$ gives

$$
\binom{A+q}{q+1}\le I(2\cdot3^{n_0}).
$$

The rising-factorial identity, together with the bound of its factors below by $A$, implies

$$
A^{q+1}\le(q+1)!\binom{A+q}{q+1}.
$$

As $q+1\le n_0$, the factorial is bounded by $n_0!$.
It follows that $A^{q+1}\le cI$ for $c=n_0!(2\cdot3^{n_0})$.

Now put $M=2\cdot2^{n_0}\cdot3+1$ and $\kappa=G(n_0)$.
The definitions of $A,B$, the positivity of $A$, and $n\le n_0$ give $B+1\le MA$.
The bound on the number of variables gives $cM^q\le\kappa$.
The chosen $`j`$ satisfies $\kappa<j\le A$ because $`a`$ and $j_1$ are positive.
Also $\kappa>0$ from its definition.
These verify every hypothesis of w914628.
That integer lemma gives $N$ with

$$
N(B+1)^q<I,\qquad A\le2G(n_0)N.
$$

The leading-exponent-to-box input w920300 in [P.M32806, lines 43–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L43-L44) now applies.
There are $q+1$ variables, so its exponent for the counting bound is exactly $q$.
The degree bound is $B$, and the strict cardinality inequality has just been obtained.
The submodule to which the input is applied is $(U^{j_1})^{3j}$.
Its power of exponent $q+1$ therefore has the required box over $`F`$.
Take $e=j_1(3j)(q+1)$, which is positive.
The power identities identify this submodule with $U^e$.
The second bound from the integer lemma gives

$$
ae=3(q+1)A\le3n_0(2G(n_0))N.
$$

This proves the two conclusions of low with the same $N$.

## The product-submodule assembly

The declaration w791373 in [P.M08380, lines 97–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08380.lean#L97-L133) uses low after a field descent.
Here $n=\operatorname{trdeg}_k K\le n_0$, and the submodules $U,B_0$ are finitely generated.
The second submodule is nonzero and its ratios generate $K$.
The natural numbers $b,i$ are positive and $b^n<\dim_k U$.
Choose the finite transcendence basis of size $n$ and its self-field Taylor frame using the earlier frame inputs.
The first part of w453838 in [P.M32806, lines 45–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L45-L47) gives a nonzero filtered series $`s`$ for $U$ of order at least $b$.
Choose a nonzero $\beta\in B_0$.
The series $s^i C(\beta)$ is nonzero, using the field power series ring and the nonzero factors.
Its membership in the filtered set for $U^iB_0$ follows from the constant, power and product lemmas.
The order rules for products and powers give order at least $bi$.
Thus the hypothesis needed for the last part of w453838 holds for the product submodule.

Apply that part with multiplier $2^n$.
It produces $j>0$, a number $`a`$ satisfying $bij\le2^na$, an order witness at least $2^na$, and the upper order bound with constant $2\cdot2^na$ on powers of $(U^iB_0)^j$.
In particular $a>0$ follows from $b,i,j>0$.
The order witness is the input to w250492 in [P.M32806, lines 53–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L53-L54).
That descent theorem supplies a non-bottom intermediate field $`F`$ relatively algebraically closed in $K$.
It transports the high-order algebraicity predicate and the upper order bound to Taylor frames over $`F`$.
These are the actual hypotheses used in low; no additional property of the descended field is presumed.

The intermediate field is finitely generated over $`k`$ by the field-generation input w642101 in [P.M86264 44–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86264.lean#L44-L50).
Its finite transcendence basis cannot have size zero.
Otherwise $F/k$ is algebraic, and relative algebraic closedness of $`k`$ in $K$ forces $`F`$ to be bottom, contrary to the descent output.
Write its size as $q+1$.
The transcendence-degree tower formula bounds $q+1$ and $\operatorname{trdeg}_F K$ by $n_0$.
Choose the corresponding Taylor frame over $`F`$.
The rank hypothesis implies $U\ne0$, so $U^i$ is nonzero.
Ratio generation for $B_0$ therefore passes to $U^iB_0$ and to its positive $`j`$th power.
Finite generation and nonzeroness also pass to that power.
Hence low applies to $(U^iB_0)^j$ and yields $j'>0$, a box of size $N$, and $aj'\le3n_0(2G(n_0))N$.
Putting $e=jj'$ gives the box for $(U^iB_0)^e$ over the same intermediate field.
Multiplying the inequality $bij\le2^na$ by $j'$ gives

$$
bie\le2^{n_0}\bigl(3n_0(2G(n_0))\bigr)N.
$$

This is the uniform product-submodule bound with the constant supplied by w791373.
The argument uses the given generating submodule $B_0$; it does not assume $U$ itself generates by ratios.

The counting argument and this application correspond to [PowerSeriesBoxBoundAssembly, lines 71–139](../../Edition/P/AdditionalResults/P/PowerSeriesBoxBoundAssembly.lean#L71-L139).

## The intermediate-field box estimate used in dimension induction

The next application uses the separate numerical and rank lemmas in [P.M81389, lines 24–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81389.lean#L24-L45).

The rank lemma v224196 assumes that the finitely generated submodule $U$ generates by ratios and that $K/k$ is not algebraic.
If $\dim_k U\le1$, all elements of $U$ are scalar multiples of a single element $v$.
When $v=0$, all ratios are zero.
When $v\ne0$, cancellation of $v$ places each ratio in the image of $`k`$.
In both cases the ratios lie in the relative algebraic closure of $`k`$ in $K$.
Since these ratios generate the whole field, the relative algebraic closure must then be the whole field.
This contradicts the nonalgebraicity hypothesis.
Therefore $1<\dim_k U$.

The numerical lemma v952775 compares the constant in low to the exponential bound needed later.
Using $n\le2^n$ gives $n!\le(2^n)^n$.
The factor $2\cdot2^n\cdot3+1$ is bounded by $2^3\cdot2^n$.
Bounding $3n$ by $2^2\cdot2^n$ and $3^n$ by $(2^2)^n$ gives

$$
2\cdot2^n\bigl(3n(2G(n))\bigr)\le2^{2n^2+7n+5}\le2^{2(n+2)^2}.
$$

The last comparison is an inequality between the exponents.
The constant comparison is independent of the field and the box witness.
These lemmas are read in [AlgebraicBaseChangeAndDimension, lines 29–50](../../Edition/P/UniformPoints/A/AlgebraicBaseChangeAndDimension.lean#L29-L50).

The actual intermediate-field extraction w177010 is in [P.M29800, lines 8–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29800.lean#L8-L32).
Its interface w310173 is stated in [P.M61470, lines 114–115](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L114-L115).
Now $n=\operatorname{trdeg}_k K>0$, $U$ is finitely generated over $`k`$ and $U$ itself satisfies the ratio-generation condition.
The field extension is not algebraic since its transcendence degree is positive.
The rank lemma gives $\dim_k U>1$, so $U\ne0$.
The starting order parameter can consequently be taken to be $b=1$.
Indeed $1^n<\dim_k U$, and w453838 supplies the initial nonzero series of order at least one.
Its last part with multiplier $2^n$ gives a positive $`j`$, a positive $`a`$, $j\le2^na$, a high-order witness, and the order bound for $`U^j`$.
Set $T=2\cdot2^na$.
The descent input gives the non-bottom relatively algebraically closed intermediate field $`F`$ and the transferred predicates.
As in the preceding application, finite generation and the relative algebraic closedness assumption on $`k`$ ensure a positive number $q+1$ of Taylor variables over $`F`$.
The tower formula bounds this number and $\operatorname{trdeg}_F K$ by $n$.
The positive power $`U^j`$ retains finite generation, nonzeroness and ratio generation.
Using low with $n_0=n$ gives a positive $j'$, a box of size $N$ for $U^{jj'}$ over $`F`$, and

$$
aj'\le3n(2G(n))N.
$$

Multiplication by $2\cdot2^n$ and the numerical lemma yield

$$
Tj'\le2^{2(n+2)^2}N.
$$

There is an additional rank conclusion in w177010 that is not supplied by low alone.
The input w554657 in [P.M61470, lines 111–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L111-L113) converts the self-field order bound for $`U^j`$ into w915899.
In the notation of that predicate, for every intermediate field $E$ with $\operatorname{trdeg}_k E=d$, and every positive $h$, the result is

$$
\dim_k (U^j)^h\le(Th+1)^d\dim_E\operatorname{span}_E((U^j)^h).
$$

The intermediate field $E$ in this universal rank estimate is not restricted to the field $`F`$ obtained in the descent.
The proof applies the rank-transfer input to the self-field order bound supplied before descent.
It does not derive the rank estimate from the existence of the final box.
It retains the first exponent $`j`$ and the second exponent $j'$ as separate witnesses.
The box is for $U^{jj'}$, whereas the universal rank estimate is for powers of $`U^j`$.
Together with $Tj'\le2^{2(n+2)^2}N$, these are the simultaneous conclusions required by the later dimension induction.

See [IntermediateFieldBoxEstimate, lines 13–37](../../Edition/P/UniformPoints/I/IntermediateFieldBoxEstimate.lean#L13-L37) and [WeightedSectionBoundsByDimension, lines 116–120](../../Edition/P/UniformPoints/W/WeightedSectionBoundsByDimension.lean#L116-L120).
The Taylor existence, high-order descent, ideal generation, counting, leading-exponent-to-box and rank-transfer results above are used as the declared inputs to this assembly.
Their proofs are not replaced by the estimates in this passage.

---

Previous · [Order of vanishing and the box estimate](OrderOfVanishing.md)

Next · [Section bounds and generic fibre powers](FibrePowers.md)
