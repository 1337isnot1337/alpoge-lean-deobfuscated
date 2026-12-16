# Taylor estimates and residue bases

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Polynomial Taylor estimates and finite Jacobian covers

The geometric part of the height argument uses the polynomial lemmas in P.M73753.
These supply both a local estimate at a displaced root and a finite family of polynomial Jacobians detecting two vanishing coordinates.
The latter is a Noetherian finiteness statement, not a numerical bound on the cardinality of that family.
Throughout the module $k$ is a field, $\Omega$ is an extension field, and characteristic zero is assumed in the lemmas that use it.
Use $\partial_i$ for the partial derivation of a multivariate polynomial ring.

### A one-variable displacement of a multivariate polynomial

For a family of univariate polynomials $g_j(T)$ over $\Omega$, evaluating a multivariate polynomial $P$ at the family gives a univariate polynomial.
The identity w457270 in [P.M73753 13–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L13-L18) is

$$
(P(g_j(T)))|_{T=x}=P(g_j(x)).
$$

It is proved by multivariate polynomial induction: constants, sums and multiplication by a variable.
The variable type is arbitrary, and either field can have positive characteristic.

Fix a point $s=(s_j)$ and a distinguished index $`i`$.
Set $g_j(T)=s_j$ for $j\ne i$ and $g_i(T)=T+s_i$.
Write $q(T)=P(g(T))$.
In w065055, [P.M73753 21–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L21-L37), the formal univariate derivative satisfies

$$
q'(T)=(\partial_i P)(g(T)).
$$

The constant and sum cases follow from the corresponding derivative rules.
For multiplication by $X_j$, split into $j=i$ and $j\ne i$.
In the first case the derivative of $T+s_i$ is one and the partial derivative of $X_i$ is one.
In the second both corresponding derivatives vanish.
The induction hypothesis and Leibniz in the two polynomial rings identify the remaining terms.
Iteration gives

$$
q^{(m)}(T)=((\partial_i)^mP)(g(T))
$$

by w328333, using one application of the derivative identity at each successor step.
No commutation between different partial derivatives is required here.
By w351057, evaluating $q$ at $T=x$ gives $P(s[i\leftarrow s_i+x])$.
The coefficient identity w677034 follows from the coefficient-zero formula for the $`m`$th univariate derivative:

```math
m!\,[T^m]q=((\partial_i)^mP)(s).
```

The proof evaluates the iterated derivative at zero, where the updated tuple is again $s$.
The factorial appears as a multiplier; this identity itself does not divide by it and remains valid in arbitrary characteristic.

The degree estimate w007826 in [P.M73753 77–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L77-L85) applies more generally to any family $g_j$ of univariate polynomials of degree at most one.
Expand $P$ over its monomial support.
The natural degree of the summand with exponent vector $\alpha$ is at most $\sum_j\alpha_j\operatorname{natDegree}(g_j)\le\sum_j\alpha_j$.
Multiplication by the constant coefficient cannot increase this bound.
The sum of the exponent entries is at most the total degree of $P$.
The univariate degree bound on a finite sum now gives $\deg q\le\deg P$.
This includes zero coefficients and constant substitutions.

### The valuation inequality at a displaced root

The theorem w116425 in [P.M73753 87–130](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L87-L130) assumes characteristic zero and a valuation subring $O$ containing the image of $k$.
Write $v$ for its multiplicative valuation.
For a multivariate polynomial $\beta$ and a tuple $s$, assume

$$
\beta(s[i\leftarrow s_i-\delta])=0,\qquad \beta(s)\ne0.
$$

The conclusion is that for some integer $a$ with $1\le a\le\deg\beta$,

```math
v(\beta(s))\le v(\delta)^a\,v(((\partial_i)^a\beta)(s)).
```

To see the exact role of the hypotheses, form $q$ as above for $\beta$.
Its degree is at most $d=\deg\beta$, and $q(-\delta)=0$ by the evaluation identity.
Expand this equation as a finite sum over $0,\ldots,d$:

$$
0=\sum_{m=0}^d q_m(-\delta)^m.
$$

Characteristic zero gives $m!\ne0$ in $k$, hence in $\Omega$.
The coefficient identity now yields $q_m=(m!)^{-1}((\partial_i)^m\beta)(s)$.
The inverse factorial is the image of a scalar of $k$ and therefore lies in $O$.
In particular its valuation is at most one; no growth bound on real factorials is used.
The constant term is $q_0=\beta(s)$.

Suppose the desired inequality fails for every $1\le m\le d$.
Then

$$
v(q_m(-\delta)^m)
\le v(\delta)^m v(((\partial_i)^m\beta)(s))
<v(\beta(s)).
$$

The valuation of $\beta(s)$ is nonzero by hypothesis.
The strict finite-sum valuation inequality makes the sum of the positive-degree terms have strictly smaller valuation than $\beta(s)$.
But the root equation says that this sum equals $-\beta(s)$.
Negation preserves valuation, a contradiction.
Thus there must be a positive index as claimed.
If the degree is zero, the same contradiction excludes the hypothesized displaced root.
The estimate concerns one nonvanishing iterated partial derivative, not a bound on the entire Taylor expansion.
See [reading evaluation and Taylor estimates](../../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L19-L136).

### Passing from homogeneous to affine chart equations

For a tuple $s$ of length $t+1$ and an index $`j`$ with $s_j\ne0$, put $z_i=s_{\operatorname{succAbove}_j(i)}/s_j$.
In [P.M73753 132–150](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L132-L150), w378002 identifies the field generated by all ratios of coordinates of $s$ with $k(z_i:i<t)$.
Every $s_a/s_j$ is either one or one of the selected chart coordinates.
If $s_b\ne0$, express $s_a/s_b=(s_a/s_j)/(s_b/s_j)$.
The right side belongs to the chart field.
If $s_b=0$, the source's field division gives zero, also in that field.
The converse inclusion holds because each chart coordinate is one of the generating ratios.
This identifies actual intermediate fields inside $\Omega$, without any assertion that every original coordinate is nonzero.

In w886272, [P.M73753 152–167](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L152-L167), suppose $t$ elements generate an intermediate field $`L`$ of transcendence degree $t$.
Lift the tuple into $`L`$.
The lifted tuple generates the top intermediate field over $k$, since mapping back into $\Omega$ gives the defining generated field.
Thus $`L`$ is algebraic over the field generated by the lifted tuple.
The finite-family transcendence-basis theorem, using the equality of the tuple cardinality and transcendence degree, makes that tuple a transcendence basis.
Mapping by the inclusion into $\Omega$ gives algebraic independence of the original tuple.
The conclusion uses the exact length $t$, rather than asserting that any finite generating tuple is independent.

For a homogeneous polynomial $G$ of degree $e$ in finitely many variables, w757346 establishes

```math
G(c\,y)=c^eG(y)
```

over a commutative $k$-algebra, by expanding the monomial support.
For each exponent in that support, the sum of its entries equals $e$, so the product of the factors of $c$ is $c^e$.
In w731145, [P.M73753 182–195](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L182-L195), take $c=s_j$ in a field and normalize the tuple by this coordinate.
The chart polynomial $G_j$ is obtained by setting variable $`j`$ to one and identifying the remaining variables with the $t$ affine variables.
The composition law for evaluation gives

$$
G(s)=s_j^e G_j(z).
$$

The proof uses the finite index decomposition into $`j`$ itself and the image of $\operatorname{succAbove}_j$.

Suppose now the field generated by all coordinate ratios has transcendence degree $t$, the tuple $s$ is not identically zero, and $G$ is homogeneous and nonzero.
Theorem w906055 in [P.M73753 197–224](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L197-L224) asserts $G(s)\ne0$.
Choose a nonzero coordinate $s_j$.
By the two field lemmas the associated chart coordinates $z$ are algebraically independent.
It remains to prove $G_j\ne0$.
For this, apply the same homogeneous evaluation identity to the generic tuple of all $t+1$ polynomial variables in the fraction field of the polynomial ring.
Each generic coordinate is nonzero by injectivity of localization.
If $G_j=0$, this identity would say that the image of $G$ in the fraction field is zero.
Injectivity would give $G=0$, contradicting the hypothesis.
So $G_j$ is a nonzero polynomial.
Independence of $z$ gives $G_j(z)\ne0$, and multiplication by $s_j^e\ne0$ proves the theorem.
This is a homogeneous nonvanishing test; the original tuple of length $t+1$ need not be algebraically independent.
See [reading homogeneous chart lemmas](../../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L138-L230).

### Partial derivations and the evaluation chain rule

In [P.M73753 226–234](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L226-L234), w136888 constructs derivations of the fraction field of $k[X]$ whose restrictions to polynomials are the partial derivatives.
The localization is formally étale over the polynomial ring.
Compose each polynomial partial derivation with inclusion into the fraction field.
Use the universal Kähler differential to turn it into a linear map on the module of differentials.
Extend that linear map by base change to the fraction field and use the inverse of the formally étale comparison of differentials.
Composing with the universal derivation of the fraction field gives the required derivation.
The comparison sends the differential of each polynomial to the base-changed differential of that polynomial.
This proves the restriction identity, rather than requiring an independent choice of transcendence coordinates in the fraction field.

For an arbitrary $k$-derivation $D$ of $\Omega$, the chain rule w544988 in [P.M73753 236–255](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L236-L255) is

$$
D(P(y))=\sum_i(\partial_i P)(y)D(y_i).
$$

Here the index type is finite.
Polynomial induction proves it for constants and sums using $D(k)=0$ and additivity.
For multiplication by $X_j$, the polynomial partial Leibniz rule makes the $`i`$th summand equal to

```math
y_j(\partial_i P)(y)D(y_i)+
\begin{cases}P(y)D(y_j)&i=j,\\0&i\ne j.\end{cases}
```

Summing uses the induction hypothesis for the first terms and the single surviving term for the second.
The ordinary Leibniz rule gives precisely $D(P(y)y_j)$.
This establishes the chain rule on arbitrary evaluated polynomials.
See [reading partial derivations and chain rule](../../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L232-L261).

### Extracting a finite family of open witnesses on prime ideals

The general Noetherian lemma w472221 in [P.M73753 257–285](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L257-L285) starts with an ideal $I$ of a commutative Noetherian ring $R$ and a predicate $\Phi(x,p)$ on witness objects and ideals.
Assume that for every prime $p\supseteq I$ one can choose $x$ and $j\notin p$ such that

$$
p'\text{ prime},\quad p\subseteq p',\quad j\notin p'
\quad\Longrightarrow\quad\Phi(x,p').
$$

The conclusion is a finite set of witness objects such that for every prime containing $I$, at least one member of that finite set satisfies $\Phi$.
The proof uses Noetherian induction on ideals $J\supseteq I$.
At each $J$, first consider an individual minimal prime $p$ over $J$.
Choose the witness $x$ and element $`j`$ from the hypothesis.
The ideal $p+(j)$ strictly contains $J$.
Indeed $J\subseteq p$ and $j\in p+(j)$, whereas $j\notin p$.
Apply the induction hypothesis to $p+(j)$ to get a finite family $T_p$.
For a prime $q\supseteq p$, there are two cases.
If $j\in q$, then $q\supseteq p+(j)$ and is covered by $T_p$.
If $j\notin q$, the original witness $x$ covers it.
Thus $`T_p\cup\{x\}`$ covers all primes containing $p$.
There are finitely many minimal primes over $J$ because the ring is Noetherian.
Take the union of those finite families.
Every prime containing $J$ contains some minimal prime over $J$, so the union covers every such prime.
Taking $J=I$ proves the lemma.
The argument makes no assumption that $\Phi$ is itself monotone in the prime ideal; it uses the explicit persistence condition away from $`j`$.
It supplies finiteness, not an explicit degree or cardinality bound.

### Elimination in one selected variable

The denominator-clearing lemma w919953 in [P.M73753 287–293](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L287-L293) works over a domain $R$ with fraction field $K$.
For any $p\in K[T]$, integer normalization for the localization produces $`d\in R\setminus\{0\}`$ and $P\in R[T]$ with

```math
P_K=d\,p.
```

This is a single scalar denominator for the whole polynomial, not a choice of a different denominator at each subsequent equation.

For w113353, take a prime polynomial $F\in R[T]$ of nonzero degree.
To prove primitivity, suppose a constant polynomial $C(r)$ divides $F$.
Write $F=C(r)q$.
Since $F\ne0$, the scalar $r$ is nonzero.
Primality gives either $F\mid C(r)$ or $F\mid q$.
The former would imply $\deg F\le0$, impossible.
In the latter case write $q=Fs$ and cancel the nonzero factor $F$ in $F=F C(r)s$.
Thus $C(r)s=1$ and $r$ is a unit of $R$.
Every constant divisor has unit coefficient, which is the primitive condition used in the fraction-field argument.

In w985771, [P.M73753 312–332](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L312-L332), further assume $R$ is a GCD domain, $F$ is prime and $F\nmid G$.
The conclusion is

```math
AF+BG=C(d),\qquad d\in R\setminus\{0\}
```

for some $A,B\in R[T]$.
If $\deg F=0$, take $A=1$, $B=0$, and $d=F_0\ne0$.
For positive degree, primitivity and Gauss's lemma give irreducibility of the image of $F$ over $K$.
Primitivity also shows that divisibility after passing to $K$ would imply $F\mid G$ over $R$, so this divisibility is excluded.
Consequently the two polynomials over $K$ are coprime.
Choose Bézout coefficients $u,v$ with $uF_K+vG_K=1$.
Clear denominators separately as $U_K=d_1u$ and $V_K=d_2v$, with $d_1,d_2\ne0$.
Then $A=C(d_2)U$, $B=C(d_1)V$ and $d=d_1d_2$ satisfy the stated equality after mapping to $K[T]$.
Injectivity of that map gives it over $R[T]$.
This is not a Bézout identity with right side one over $R[T]$; the nonzero constant in the selected variable is sufficient.

For polynomials $f,g$ in finitely many variables over $k$ with $f$ prime and $f\nmid g$, fix an index $`i`$.
In [P.M73753 334–368](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L334-L368), split the variable set into $`i`$ and the subtype of indices unequal to $`i`$.
Renaming and the option-variable algebra equivalence identify the polynomial ring with $R[T]$ for $R=k[X_j:j\ne i]$.
This coefficient ring is a GCD domain.
Apply w985771 to the images of $f,g$.
Transporting its identity back gives

$$
af+bg=\operatorname{rename}(d)
$$

with $d\ne0$ a polynomial in the other variables only.
The renamed polynomial remains nonzero because the variable inclusion is injective.
Its partial derivative in variable $`i`$ is zero, since that variable is absent from its variable support.
Thus w730578 supplies a nonzero combination of $f$ and $g$ killed by $\partial_i$.
The coefficients $a,b$ are not required homogeneous.
The subsequent argument must therefore take a homogeneous component before using a minimal homogeneous degree.

### Minimal homogeneous relations with nonvanishing partials

In [P.M73753 370–396](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L370-L396), commutativity of the partial derivations is proved by checking that their commutator is zero on each polynomial variable.
Derivation extensionality then gives zero on the whole ring.
Also, if $\partial_iQ=0$, the same holds for every homogeneous component of $Q$.
The coefficient formula for a partial derivative uses the coefficient at the exponent with one added in coordinate $`i`$.
Restricting the support to a homogeneous degree either retains that coefficient or makes it zero.
It follows directly that each component's derivative vanishes.
No cancellation between derivatives of different homogeneous degrees is needed.

Theorem w421243 in [P.M73753 398–434](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L398-L434) fixes a prime ideal $p\subset k[X_0,\ldots,X_t]$ with $X_0\notin p$.
Let $S$ be a predicate on polynomials closed under every partial derivative.
Assume $p$ contains some nonzero homogeneous polynomial satisfying $S$.
Choose such a polynomial $f$ with least homogeneous degree $d$.
Its degree is positive: a nonzero degree-zero polynomial over a field is a unit, impossible in a proper prime ideal.
The lemma proves that some chart partial $\partial_{i+1}f$ is not in $p$.
Otherwise all the chart partials belong to $p$.
Euler's homogeneous identity is

$$
d f=X_0\partial_0 f+\sum_{i<t}X_{i+1}\partial_{i+1}f.
$$

As $f\in p$, subtraction gives $X_0\partial_0 f\in p$.
Primality and $X_0\notin p$ imply $\partial_0 f\in p$.
Thus every partial belongs to $p$.
If any such derivative were nonzero, it would satisfy $S$ and be homogeneous of degree $d-1$, contradicting minimality of $d$.
All the derivatives must therefore be zero.
The Euler identity yields $df=0$, impossible because $d>0$, characteristic zero and $f\ne0$.
The argument specifically ensures a partial in the chart variables, not just one involving $X_0$.

With the unrestricted predicate, the selected polynomial of least degree is itself prime.
This is w364171 in [P.M73753 436–450](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L436-L450).
A nonzero homogeneous polynomial's factors are homogeneous, using the earlier homogeneous-factor theorem.
For a factorization $f=ab$, degrees add, so $d=\deg a+\deg b$.
Since $p$ is prime, either $a$ or $b$ belongs to $p$.
That factor is nonzero and homogeneous and hence has degree at least $d$ by minimality.
The other factor has degree zero and is a unit.
Also $f$ is not a unit because it belongs to $p$.
Thus $f$ is irreducible and, in the polynomial UFD over a field, prime.
No irreducibility of every homogeneous relation in $p$ is assumed.

### Two partial derivatives in triangular position

The hypothesis of w996433 in [P.M73753 452–487](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L452-L487) is a set $A$ of homogeneous polynomials with no common prime divisor, in the explicit sense that for every prime polynomial $\beta$ there exists $P\in A$ with $\beta\nmid P$.
Suppose $A\subseteq p$, $p$ is prime and $X_0\notin p$.
Use the condition for $X_0$ to obtain a nonzero element of $A$.
The minimal-degree lemma with $S$ unrestricted produces a nonzero homogeneous $f\in p$ and a chart index $`i`$ with $\partial_{i+1}f\notin p$.
The prime-polynomial lemma shows $f$ is prime.
The hypothesis on $A$ now gives a homogeneous $P'\in A$ with $f\nmid P'$.
Eliminate variable $i+1$ using w730578.
There are polynomials $a,b$ such that $Q=af+bP'\ne0$ and $\partial_{i+1}Q=0$.
Both $f,P'$ belong to $p$, so $Q\in p$.
Choose a nonzero homogeneous component $Q_n$ of $Q$.
Such a component exists because the sum of the homogeneous components equals $Q$.
One must prove $Q_n\in p$; it does not follow just from $Q\in p$, as $p$ need not be homogeneous.
Instead use homogeneity of $f$ and $P'$ separately.
The earlier homogeneous-factor/component lemma implies that every homogeneous component of $af$ is a multiple of $f$, and every component of $bP'$ is a multiple of $P'$.
Thus $Q_n\in p$ by additivity of the component map.
Also $\partial_{i+1}Q_n=0$ by the partial derivative component lemma.

Apply w421243 a second time, now with the predicate $S(h)$ meaning $\partial_{i+1}h=0$.
It is closed under all partial derivatives by commutativity.
The nonzero homogeneous $Q_n\in p$ witnesses its nonemptiness.
Obtain $h\in p$ satisfying $S$ and a chart index $`j`$ such that $\partial_{j+1}h\notin p$.
Necessarily $j\ne i$, since $\partial_{i+1}h=0\in p$.
The result is the pair

$$
f,h\in p,\qquad
\partial_{i+1}f\notin p,\quad
\partial_{j+1}h\notin p,\quad
\partial_{i+1}h=0,\quad i\ne j.
$$

The vanishing of the last partial is an equality of polynomials, stronger than vanishing modulo $p$.
See [reading elimination and minimal-degree lemmas](../../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L293-L493).

### From the triangular pair to a finite Jacobian cover

For a $t$-tuple of polynomials $F$, w911394 in [P.M73753 489–490](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L489-L490) defines the chart Jacobian

$$
J(F)=\det(\partial_{a+1}F_i)_{a,i<t}.
$$

Rows index differentiation variables and columns index the tuple entries.
For the coordinate tuple $F_i=X_{i+1}$, this matrix is the identity.
Changing the tuple entry at $`i`$ to $f$ changes exactly column $`i`$ to the corresponding partial derivative vector.
The determinant of the identity with its $`i`$th column changed to $v$ is $v_i$ by the column-sum determinant formula.
If the $`i`$th and $`j`$th columns are changed to $v,w$, with $i\ne j$ and $w_i=0$, the resulting matrix equals the product of the two separately changed identity matrices.
To check this product, every column other than $`j`$ already equals the corresponding column of the first matrix.
At $`j`$ the product is the first matrix applied to $`w`$.
Since $w_i=0$, the changed $`i`$th column contributes zero, leaving $`w`$ itself.
Multiplicativity of determinant now gives $v_iw_j$.
These are w007377 and w782648.
For the corresponding tuple modifications, w649463, w335759 and w999078 identify the matrix columns and yield

```math
J((X_{a+1})[i\leftarrow f][j\leftarrow h])
=\partial_{i+1}f\,\partial_{j+1}h
```

when $i\ne j$ and $\partial_{i+1}h=0$.
This uses precisely the triangular pair previously constructed.
See [reading chart Jacobian identities](../../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L495-L552).

The final theorem w382461 in [P.M73753 548–580](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73753.lean#L548-L580) retains the homogeneous-set and no-common-prime-divisor assumptions on $A$.
It seeks a finite set of polynomial tuples $\mathcal F$ such that for every prime $p$ containing $A$ and $X_0-1$ there exists $F\in\mathcal F$ with

$$
J(F)\notin p,\qquad
F_i,F_j\in p\ \text{for some distinct }i,j.
$$

Apply the Noetherian finite-cover lemma to the ideal generated by $`A\cup\{X_0-1\}`$.
For any prime containing this ideal, $X_0\notin p$: otherwise subtracting $X_0-1$ would put one in $p$.
The triangular-pair theorem now gives $f,h,i,j$ with the preceding properties.
Replace the $`i`$th and $`j`$th coordinates of the standard variable tuple by $f$ and $h$ to obtain $F$.
Its entries $F_i=f,F_j=h$ belong to $p$.
The chart determinant equals the product of the two partial derivatives and therefore does not belong to $p$, by primality.
Take the persistence element in the Noetherian lemma to be $J(F)$ itself.
For every prime $p'\supseteq p$ avoiding $J(F)$, the two entries remain in $p'$ by inclusion, and the determinant remains outside by the avoidance condition.
This verifies the exact persistence hypothesis of w472221.
The resulting finite family works for every prime in the specified chart.
In particular, the Jacobian witnesses are fixed before choosing the prime.
The conclusion does not require that every entry of a witness tuple is homogeneous, nor that every point has the same vanishing pair of entries.
The cover is the algebraic input for the later estimates at places where polynomial values vanish while a chart Jacobian is a unit.
See [reading exists_finite_jacobian_cover](../../Edition/P/AdditionalResults/P/PolynomialTaylorBoundsAndJacobianCovers.lean#L554-L586).

## Attaining a zero-weight local bound and lifting a basis from the residue field

The lower-dimensional scaled-basis statement v003300, [P.M61470 100–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L100-L101), is the input used in the second case of the relative fibre theorem w811979.
The proof v017346 in [P.M29583 13–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29583.lean#L13-L153) starts from an induction bound in dimension $d$ and works in dimension $d+1$.
Its given data are a nonzero scale $\Theta$, a positive degree $`w`$, and a tuple $b$ indexed by $\operatorname{Option}(\sigma)$.
The ratios $b_{\rm some(j)}/b_{\rm none}$ form a transcendence basis over the original base field $k$.
Each $b_o\Theta^w$ satisfies uniform level control at degree $`w`$.
The field $k$ is finitely generated over $\overline{\mathbb Q}$, the field $K$ is finitely generated over $k$, and the frame $D$ is dual to the transcendence basis $z$ of $K/k$.
The desired result is a basis $f$ with a degree $`N`$ such that

$$
0<N\le(d+4)B
$$

and w391041 for $D,k,\Theta,b,N,f$.
There are two local clauses of this condition, both at valuations at which an output coordinate has value at least one.
The first allows the uniformizer power for weight zero.
The second has no uniformizer twist when all the input coordinates $b_o$ are integral.
The proof first constructs an attaining section at a place of weight zero, then uses induction in its residue field.
The construction is not a choice of an arbitrary place with nonintegral input.

### Powers of a uniformizer and separation of finitely many places

The local argument in [P.M80183 12–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L12-L29) uses a relative discrete valuation ring $O$ and a uniformizer $\pi$.
For every nonzero $a\in O$, the value of $a$ is $v_O(\pi)^c$ for some natural number $c$.
Choose an irreducible element $\varpi$ of the DVR.
Every nonzero integral element is a unit times a nonnegative power of $\varpi$, so its value is a power of $v_O(\varpi)$.
In particular the uniformizer $\pi$ has such a power representation.
The exponent cannot be zero, since $v_O(\pi)<1$.
Consequently $v_O(\pi)\le v_O(\varpi)$.
The maximality clause of the uniformizer condition also gives $v_O(\varpi)\le v_O(\pi)$.
Their values agree, proving w857491 with the given $\pi$, not only with a separately chosen irreducible element.

It follows that whenever $v_O(h)<1$, the element $h^r\psi$ belongs to $O$ for all sufficiently large natural numbers $r$, for any fixed $\psi\in K$.
If $\psi$ is already integral, all nonnegative powers work.
Otherwise $\psi$ is nonzero and its inverse belongs to $O$.
Write $v_O(\psi^{-1})=v_O(\pi)^c$ as above.
Since $v_O(h)\le v_O(\pi)$, for $r\ge c$ one has $v_O(h)^r\le v_O(\psi^{-1})$.
Multiplication by $v_O(\psi)$ gives the membership criterion.
This is v447657.
It is an eventual statement for one fixed element; finite conjunctions will later provide a single exponent for finitely many constraints.

The inverse-value lemma v651521 in lines 30–32 says that $a\notin O$ implies $v_O(a^{-1})<1$.
This follows from $v_O(a)>1$ and the inverse-value identity.
Use it to show that two relative DVRs with uniformizers cannot be properly nested.
Indeed, suppose $O\subseteq O'$ and choose $a\in O'\setminus O$.
Then $v_O(a^{-1})<1$.
The preceding eventual-integrality result gives some $r$ for which $a^{-r}(\pi')^{-1}\in O$, with $\pi'$ a uniformizer of $O'$.
This element belongs to $O'$ by inclusion.
Multiplication by $a^r\in O'$ gives $(\pi')^{-1}\in O'$, contrary to the strict value of $\pi'$.
Thus the rings coincide.
This is the lemma top in lines 33–37.

The finite-place separation result v987712 in [P.M80183 39–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L39-L57) assumes an injectively indexed finite family $(P_s)$ of relative DVRs, with a uniformizer in each.
For a prescribed index $s$ and a finite set $\Psi\subset K$, it produces $\rho$ satisfying

$$
v_{P_s}(\rho)=1,\qquad
\rho\psi\in P_r\quad(r\ne s,\ \psi\in\Psi).
$$

For each other index $r$, non-inclusion of the two distinct rings gives $x\in P_s\setminus P_r$.
One needs an element that is integral at all the places and strictly small at $P_r$, while keeping value one at $P_s$.
For each index $`j`$, at most one scalar $c\in k$ satisfies $v_{P_j}(x-c)<1$.
If two distinct scalars did, their difference would have value strictly below one by subtraction.
But a nonzero scalar of $k$ and its inverse belong to every $P_j$, so its value is one.
The finite union of these exceptional scalar sets is finite.
Since the base field has characteristic zero and is infinite, choose $c$ outside their union.
Then $v_{P_j}(x-c)\ge1$ at every index.
At $P_s$ it is also at most one, since $x,c\in P_s$.
At $P_r$ it is strictly above one: otherwise adding $c$ to the integral element $x-c$ would make $x$ integral.
Thus $h_r=(x-c)^{-1}$ has the required values.
For $r=s$ take $h_s=1$.
The product $h=\prod_r h_r$ has value one at $P_s$ and strictly below one at every other place, since all its factors there have value at most one.
For each of the finitely many other places and each $\psi\in\Psi$, eventual integrality applies to $h^n\psi$.
Intersect the finitely many eventual conditions and choose a common exponent.
Then $\rho=h^n$ satisfies both requirements.
The argument does not prescribe the residue of $\rho$ at $P_s$, only that it is a unit there.

### Local sections and common control of finitely many multipliers

The predicate w964983, [P.M80183 60–75](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L60-L75), abbreviates the local degree-$`m`$ determinant condition for $g\pi^\nu$ with factor $\gamma$, for every uniformizer $\pi$ of $O$.
If $g'=hg$ and $v_O(h)\gamma\le\gamma'$, the scalar multiplication rule transfers the condition for $g$ to that for $g'$ with the new factor.
In particular multiplication by an integral $h$ preserves the original factor.
At an adapted basis $u$ for $O$ with distinguished uniformizer $u_i$ and weight $\mu(O)=0$, the predicate with exponent $m-\lceil m/\mu(O)\rceil=m$ and factor one has the equivalent form

$$
v_O(gu_i^m)\le v_O(\Delta_D(u))^m.
$$

One direction tests the uniformizer $u_i$ and uses the adapted-basis Jacobian criterion.
In the reverse direction every uniformizer $\pi$ has value at most $v_O(u_i)$.
Hence the bound for $gu_i^m$ gives the bound for $g\pi^m$, to which the other direction of the Jacobian criterion applies.
This equivalence w846900 includes degree zero.
The source uses the natural-number ceiling division convention at zero.

A separate preliminary result w641148, [P.M80183 76–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L76-L88), begins with a positive-degree witness $(l,y,g)$ for the weighted sections.
For any finite set $\Phi$ of multipliers it constructs a positive degree $`m`$ and a nonzero $t$ such that every $\phi t$, for $\phi\in\Phi$, has adapted control with factor one at degree $`m`$.
No positivity of all the weights is needed for this lemma.
The algebraic-tuple estimate applies to $\Phi$ because $K$ is algebraic over $k(y)$.
It returns $d_0\ne0$ and $`L`$ such that

$$
v_O(d_0)H_\Phi(O)\le H_y(O)^L
$$

at each relevant valuation.
Set $m=l(L+1)$ and $t=d_0g^{L+1}$.
At a particular valuation choose a nonzero $a$ from $`\{1\}\cup\operatorname{range}(y)`$ attaining $H_y(O)$.
The witness condition gives adapted control for $g$ and $ga$ at degree $l$.
Induction with the product rule gives control for $(ga)^r g$ at degree $l(r+1)$ with factor one.
At $r=L$, multiply by $d_0\phi/a^L$.
Its value is at most one by the algebraic-tuple estimate and $v_O(a)=H_y(O)$.
The resulting product is $\phi t$.
This proves the desired adapted control at every valuation, although the maximizing $a$ was chosen separately at each one.
The exponent and common multiplier themselves do not depend on the valuation.

### Choosing adapted charts for the zero-weight places

The setup of w996675 in [P.M80183 89–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L89-L102) fixes an adapted basis at a relative valuation ring and a finite set $T$ already integral there.
Let $T_0$ witness the generic-multiplicity-one condition for $\mu$.
The distinguished coordinate of the basis can be replaced by a uniformizer, retaining the adapted-basis property.
For an arbitrary element $b$ and all elements $\tau\in T_0$, choose a single natural exponent $C$ such that

$$
u_i^C b\in O,\qquad u_i^C\tau\in O.
$$

The eventual-integrality result and the finite conjunction justify this choice.
Apply the supplied finite-chart enlargement condition to the finite set
$`T\cup\{u_i^C\tau:\tau\in T_0\}`$.
It yields $A$ containing that set, all of whose elements are integral in $O$, with the required chart property.
If another relative DVR $`U`$ contains $A$ and $v_U(u_i)=1$, the integrality of every $u_i^C\tau$ implies the integrality of $\tau$.
Hence $\mu(U)=1$ by the defining property of $T_0$.
This additional conclusion is the reason to include the scaled exceptional set in $A$.
In particular it does not assert that all valuations containing $A$ have weight one.

Now consider the hypotheses of v537254 in [P.M80183 103–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80183.lean#L103-L120).
There is a transcendental $b\in K$ which belongs to every valuation subring of $K$ with nonzero weight.
There is a family $\mathcal G$ of test rings with adapted bases.
Its subset $`\mathcal G_0=\{O\in\mathcal G:\mu(O)=0\}`$ is finite.
For each degree $`m`$, a finitely generated submodule $R_m$ consists of adapted-controlled elements with factor one.
Conversely the local bounds at all rings of $\mathcal G$ suffice for membership of $R_m$.
The proof also has the preceding common-multiplier conclusion for every finite set of multipliers.
For each $O\in\mathcal G_0$, use w996675 to choose an adapted basis $u(O)$ with distinguished uniformizer $p_O=u(O)_{i(O)}$, finite chart $A_O$, and exponent $C_O$.
In particular $p_O^{C_O}b\in O$.
The source uses the relative-DVR result for adapted bases to verify all DVR hypotheses of the preceding separation theorem.

For the given nonnegative exponent $e$, form the finite sets

```math
\Psi_O=\{\beta^e/p_O^j:\ \beta\in\{1\}\cup A_O,\ 0\le j<C_O\}.
```

The range of exponents is a strict initial segment.
Each set is finite as the image of a product of finite sets.
Use the separation theorem at $O$ to obtain $\rho_O$ of value one there such that $\rho_O\psi$ is integral at every other zero-weight test ring for $\psi\in\Psi_O$.
The union

$$
\Phi=\bigcup_{O\in\mathcal G_0}\rho_O\Psi_O
$$

is finite.
Apply the common-multiplier result to $`\{1\}\cup\Phi`$.
This supplies a degree $m>0$ and $t_0\ne0$ with adapted factor-one bounds for all the required products.
The construction is valid if there are no zero-weight test rings: the union is then empty.

### The finite-dimensional invariant-submodule contradiction

At this fixed degree $`m`$, define a submodule $V$ by the tests

```math
t\in V\quad\Longleftrightarrow\quad
\forall U\in\mathcal G,\ \forall\phi,\quad
[\phi=1\ \lor\ (\mu(U)\ne0\land\phi\in\Phi)]
\ \Longrightarrow\ w964983(U,D,m-\lceil m/\mu(U)\rceil,m,\phi t,1).
```

This is the submodule defined in lines 121–125.
The zero condition uses the zero tuple as a local witness.
Addition follows from the local addition rule at equal degrees after distributing multiplication by $\phi$ and the uniformizer twist.
Closure under scalars follows from integrality of the base field at each test ring.
The element $t_0$ belongs to $V$ by its common control, and is nonzero.
The test with $\phi=1$ at every ring implies membership in $R_m$ by the converse hypothesis.
Thus $V\subseteq R_m$, and $V$ is finitely generated since $R_m$ is finite-dimensional over the field $k$.
Suppose the asserted attaining section does not exist.
The source shows that multiplication by $b$ preserves $V$.
A nonzero finite-dimensional subspace invariant under multiplication by $b$ would make $b$ integral over $k$ by the integral-endomorphism theorem.
This contradicts transcendence of $b$.
It remains to follow the local verification of this invariance under the assumed nonexistence.

Fix $t\in V$, $U\in\mathcal G$ and a permitted multiplier $\phi$.
If $\mu(U)\ne0$, multiplication by $b\in U$ preserves the original local bound, as required.
If $\mu(U)=0$, only $\phi=1$ is permitted.
For $t=0$ the conclusion follows from the original test.
Otherwise write $U=O$ for its index in the finite zero-weight family.
The equivalent zero-weight condition gives

$$
v_O(t p_O^m)\le v_O(\Delta_D(u(O)))^m.
$$

The left side is nonzero.
Consequently the determinant on the right is nonzero as well.
The quotient $tp_O^m/\Delta_D(u(O))^m$ is a nonzero integral element of $O$.
The DVR power representation gives a natural number $`j`$ such that its value is $v_O(p_O)^j$.
Divide $t$ by $p_O^j$ to obtain exact equality:

$$
v_O\bigl((t/p_O^j)p_O^m\bigr)=v_O(\Delta_D(u(O)))^m .
$$

In particular $t/p_O^j$ satisfies the local zero-weight bound at $O$.

If $j\ge C_O$, then $p_O^j b$ is integral at $O$, because $p_O^{C_O}b$ is integral and $p_O\in O$.
Multiply the last local bound by $p_O^j b$.
It gives the local bound for $bt$, proving the needed invariance at that test ring.
If $j<C_O$, instead set

$$
t_*=\rho_O t/p_O^j.
$$

Its value equality at $O$ persists since $v_O(\rho_O)=1$.
We will prove global adapted control of $`t_*`$ with factor $H_{A_O}^{-e}$.
The chosen chart and the exact equality will then give the asserted attaining section, contradicting the nonexistence hypothesis.

At any relative DVR $`U`$, choose a nonzero element $\beta$ of $`\{1\}\cup A_O`$ attaining the height $H_{A_O}(U)$.
The multiplier $\psi=\beta^e/p_O^j$ belongs to $\Psi_O$ because $j<C_O$.
Consider the element $\rho_O\psi t$.
At every test ring with nonzero weight it has the factor-one local bound by the definition of $V$, since $\rho_O\psi\in\Phi$.
At the zero-weight test ring $O$ it is $(t/p_O^j)\rho_O\beta^e$.
Both $\rho_O$ and $\beta$ belong to $O$.
Thus the attaining local bound for $t/p_O^j$ gives the factor-one bound for this product.
At any other zero-weight test ring, the separation property makes $\rho_O\psi$ integral.
Use the original test for $t$ and multiplication by that integral element.
Consequently $\rho_O\psi t\in R_m$.
Membership implies its global adapted factor-one control at $`U`$.
Multiply by $\beta^{-e}$, whose valuation is $H_{A_O}(U)^{-e}$.
This produces adapted control for $`t_*`$ at $`U`$ with that precise factor.
As $`U`$ was arbitrary, the proof of v537254 in lines 150–162 is complete: this $`t_*`$ contradicts the assumed nonexistence of an attaining section.
Therefore all tests for $bt$ would have held under that assumption, completing the invariant-submodule contradiction.

The wrapper w996693 in [P.M16515 8–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16515.lean#L8-L17) supplies the hypotheses of this abstract argument from the original section problem.
The finite-testing theorem w455496 gives $\mathcal G$, adapted chart data, finiteness of the zero-weight part and the sufficient local tests.
The weighted-section properties w605964 give finite generation and the membership equivalence for $R_m=w608293(D,\mu,m)$.
The original positive-degree witness supplies the common-multiplier property through w641148.
The theorem w383113 supplies the unique adapted-place charts, extending the given integral finite set.
Finally, choose a transcendental member of the tuple $b$. The weight condition puts it in every valuation subring $`U`$ of $K$ with $\mu(U)\ne0$.
Thus w996693 proves w243879 with exactly the chart condition w219439, the height factor and the attained determinant value.
The finite-testing and unique-chart theorems are used as published inputs.

### Auxiliary comparisons used to lift from the residue field

The helper w661860 in [P.M05774 17–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L17-L19) says that a local bound on $g\pi^r$ implies the bound on $g\pi^{r'}$ whenever $r\le r'$.
The same integral determinant witness works because $v_O(\pi)<1$.
The converse is not asserted.
A more precise extraction in lines 20–27, v675756, assumes

$$
w588642(D,O,m,a\Theta^m\pi^r,1),\quad
r<m,\quad v_O(a)\ge1 .
$$

It concludes $w588642(D,O,1,\Theta,1)$.
Let $v$ be the integral tuple in the original local bound and write $J=\Delta_D(v)$.
If $v_O(J)<v_O(\Theta)$, then $J/\Theta$ has value below one.
Here $\Theta$ is nonzero because its value is strictly above the nonnegative value of $J$.
The uniformizer condition gives $v_O(J/\Theta)\le v_O(\pi)$.
Thus the original bound gives

$$
v_O(a)v_O(\Theta)^m v_O(\pi)^r
\le v_O(J)^m\le v_O(\Theta)^m v_O(\pi)^m.
$$

Cancel the positive power of $v_O(\Theta)$ and use $v_O(a)\ge1$.
It follows that $v_O(\pi)^r\le v_O(\pi)^m$, contrary to $r<m$ and $0<v_O(\pi)<1$.
Hence $v_O(\Theta)\le v_O(J)$, using the same tuple.
This is exactly the degree-one bound.
The strict exponent inequality is indispensable for this implication.
The ceiling identities w141647 in lines 114–117 ensure it when the degree and weight are positive.
They also give $\lceil m/1\rceil=m$, $\lceil m/(m+1)\rceil=1$ and $\lceil m/m\rceil=1$ for $m>0$.

The helper w683317 in [P.M05774 73–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L73-L76) gives the change from the original frame $D$ to the frame $E$ dual to a new basis $u$.
The determinant $J=\Delta_D(u)$ is nonzero and the local condition for $g$ in $D$ at degree $`m`$ is equivalent to that for $g/J^m$ in $E$.
Indeed the frame theorem gives $\Delta_D(v)=J\Delta_E(v)$ for each tuple $v$.
Divide both sides of the local valuation inequality by the positive value of $J^m$.
The same integral tuple then supplies either implication.

For the construction of the degree-$`(m+1)`$ section, the inverse-coordinate estimate w826084 in [P.M05774 77–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L77-L88) is needed.
In a frame $E$ dual to $u$, suppose $H\ge1$ bounds the values of every coordinate of $u$ at a relative DVR.
For any uniformizer $\pi$ and any index $`i`$ one has

$$
w588642(E,O,1,u_i^{-1}\pi,H^{|\sigma|}).
$$

The original Jacobian dichotomy gives either unrestricted degree-one control with factor one or an adapted basis $v$ with a distinguished coordinate.
In the unrestricted branch enlarge the factor from one to $H^{|\sigma|}$.
In the adapted branch the uniformizer value is bounded by the value of the distinguished coordinate of $v$.
The adapted-basis estimate for the determinant of $u$ in the frame dual to $v$, together with change of frame and $\Delta_E(u)=1$, bounds the value of $\pi$ by the value of $\Delta_E(v)$ times the product of the values of the $u_j$.
Use $v$ as the degree-one witness.
Multiplication by $u_i^{-1}$ cancels the factor for that coordinate because all coordinates are nonzero.
The remaining product of values is bounded by $H^{|\sigma|}$.
This proves the estimate without assuming that $u$ itself is adapted at the test valuation.

Let $A$ contain every $u_j$ and suppose not all of $A$ belong to the ring.
Use $H=H_A(O)$ in the preceding estimate.
If $g\pi^r$ has degree-$`m`$ control with factor $H^{-(|\sigma|+1)}$, multiply by the degree-one bound for $u_i^{-1}\pi$.
The factors combine to $H^{-1}$.
Because some $a\in A$ is nonintegral, its value is above one and its inverse has value below one.
Thus $H^{-1}\le v_O(a^{-1})\le v_O(\pi)$, by the height inequality and uniformizer maximality.
Multiply by $\pi^{-1}$ and use the scalar rule to enlarge the factor to one.
The resulting element is $gu_i^{-1}\pi^r$ at degree $m+1$.
This is the correction w319538, lines 102–113, with the uniformizer exponent unchanged.
It handles precisely the test rings at which the chart generators are not all integral.

The finite residue-generator lemma w558204 in [P.M05774 90–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L90-L101) chooses for each valuation ring a finite set $T$ of integral elements.
If there is no adapted basis for the ring, the further requirement is vacuous and $T$ can be empty.
Otherwise the adapted-basis theorem gives finite generation of its residue field over $k$.
Use the canonical residue map and the induced algebra structure on the residue field.
Choose a finite generating set there and lift each generator to the ring using surjectivity.
The images of the lifted finite set generate the residue field.
This choice works for every adapted basis subsequently used at that ring; it is made before the attaining section is selected.

### Choosing the weights and obtaining an exact leading residue

Return to v017346, [P.M29583 13–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29583.lean#L13-L42).
Define the weight function by the three branches

$$
\mu(O)=
\begin{cases}
0&\text{some }b_o\notin O,\\
1&\text{all }b_o\in O,\ w588642(D,O,1,\Theta,1),\\
w&\text{all }b_o\in O,\ \neg w588642(D,O,1,\Theta,1).
\end{cases}
$$

The positive weights are at most $`w`$ because $w>0$.
For a relative DVR containing $\Theta$, every $b_o$ and all original basis coordinates $z_j$, the tuple $z$ witnesses the degree-one bound for $\Theta$ since its Jacobian is one.
Hence the finite set of these elements witnesses the generic-multiplicity-one condition.
Each $b_o\Theta^w$ belongs to $R_w(D,\mu)$.
When all $b_o$ are integral and the degree-one bound for $\Theta$ holds, use its $`w`$th power and multiply by $b_o$, with no twist because the weight is one.
When the weight is $`w`$, this follows directly from the given uniform level control.
When the weight is zero, enlarge the uniformizer exponent using w661860.
These three cases verify the membership equivalence at every relative DVR and uniformizer.

The index type $\sigma$ is nonempty because its cardinality is $d+1$.
One of the given ratios is transcendental and in particular nonzero, so $b_{\rm none}\ne0$.
The given basis of ratios and the common nonzero multiplier $b_{\rm none}\Theta^w$ now form a witness of degree $`w`$ for these weights.
Indeed multiplying this common multiplier by each ratio gives $b_{\rm some(j)}\Theta^w$.
At least one $b_o$ is transcendental over $k$, since if all were algebraic their ratios would be algebraic.
For each valuation ring choose the finite residue-generator set $T$ as above.
Apply w243879 with the height exponent $|\sigma|+1$ and these finite sets.
It returns a zero-weight place $O$, adapted basis $u$, distinguished uniformizer $p=u_i$, a finite chart $A$ containing $T(O)$ and all the chart coordinates, a positive degree $`m`$, and an element $t_0$ satisfying

$$
w141995(D,\mu,m,H_A^{-(|\sigma|+1)},t_0),\qquad
v_O(t_0p^m)=v_O(\Delta_D(u))^m .
$$

Moreover if a relative DVR $`U`$ contains $A$ and $v_U(p)=1$, then $\mu(U)=1$.
By w219439, $O$ is the unique valuation ring containing $A$ at which this pair $(u,i)$ is adapted. The residue bound below uses this uniqueness.

Choose the dual frame $E$ for $u$ and write $J=\Delta_D(u)\ne0$.
The adapted-basis theorem supplies the relative DVR property, residue basis and finite-generation statements.
Use the previously chosen residue field $S$ and residue map $\varphi:O\to S$ with the images of $T(O)$ generating $S$.
The residue basis consists of the images of all $u_j$ with $j\ne i$.
Choose a dual frame $\Delta$ on $S/k$ for this basis.
Its cardinality is $d$.
Divide by the frame determinant power and put $t=t_0/J^m$.
The change-of-frame equivalence gives the same adapted control in $E$ for $t$, with factor $H_A^{-(|\sigma|+1)}$.
The attained value at $O$ is now exactly $v_O(p^m t)=1$.
In particular the scaled element is integral and has nonzero residue.

For each $a$ in $`\{1\}\cup A`$, multiply by $a$.
At any test ring the value of $a$ is at most $H_A$.
Since $H_A\ge1$ and $|\sigma|+1\ge2$, the resulting factor is at most $H_A^{-1}$.
Thus $at$ satisfies the hypothesis of the original residue-bound theorem w783174.
Invoke it for the finite family indexed by $\operatorname{Option}(A)$, with $a=1$ at none and $a$ the chart element at some.
This yields a residue of each $p^m at$ with uniform level control of degree $`m`$ in the frame $\Delta$.
It also supplies local conditions at all relative DVRs different from $O$: control of $at$ with constant weight $`m`$, and degree-one control of $p^{-1}$ at those containing $A$.
These are the two outputs used in the next weight correction.

### Correcting the weights and supplying consecutive degrees

The proof does not use $\mu$ directly for the later compression.
Instead in [P.M29583 61–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29583.lean#L61-L91) define

$$
\nu(U)=
\begin{cases}
1&\mu(U)=1,\\
0&U=O,\\
m+1&\text{otherwise}.
\end{cases}
$$

These cases are compatible because $\mu(O)=0$.
In particular $\nu(O)=0$ and all other weights are positive.
For every $`a\in\{1\}\cup A`$, the element $at$ has adapted control in $E$ for $\nu$ at degree $`m`$ with factor one.
At rings where $\mu=1$ or at $O$, enlarge the previous height factor to one and the weight is unchanged.
At every remaining ring, the new weight is $m+1$, so the exponent is $m-1$.
The constant-weight-$`m`$ output of w783174 has exactly the same exponent, since both ceiling divisions are one.
This checks the third branch.

A further section of degree $m+1$ is $tp^{-1}$.
At $O$ use the tuple $u$, which is integral and has determinant one in $E$.
The new weight is zero.
For any uniformizer $\pi$ the value of $tp^{-1}\pi^{m+1}$ is at most the value of $tp^m$, which equals one.
This gives the desired local bound there.
At every other ring the new exponent is $m+1-\lceil(m+1)/\nu(U)\rceil$.
It is at least both of the exponents $m-\lceil m/\mu(U)\rceil$ and $m-\lceil m/\nu(U)\rceil$.
For $\mu(U)=1$ the two smaller exponents are zero.
For $\mu(U)\ne1$ the new weight is $m+1$ and the new exponent is $`m`$.
Both smaller exponents are at most $`m`$ by natural-number subtraction.
If all elements of $A$ are integral at $`U`$, multiply the bound for $t$ with weight $\nu$ by the degree-one bound for $p^{-1}$ from w783174.
Then enlarge the uniformizer exponent to the required one.
If some chart element is nonintegral, use w319538 with the original height factor $H_A^{-(|\sigma|+1)}$ for $t$ and then enlarge the exponent from the $\mu$ exponent.
These arguments prove the degree-$`(m+1)`$ adapted bound with factor one at all test rings.

Write $\beta_a=\varphi(p^m at)$, with $\beta_{\rm none}$ corresponding to $a=1$.
The residue map is local, and for an integral element the residue is nonzero if and only if its value is one (w880434).
Therefore $\beta_{\rm none}\ne0$.
By the membership equivalence, every $\beta_a$ lies in the residual graded space w398963 at degree $`m`$ for the weight $\nu$.
The element $\beta_{\rm none}$ also lies in the residual space at degree $m+1$ because

$$
p^{m+1}(tp^{-1})=p^m t.
$$

This is the same nonzero residue in two consecutive degrees.
Every $\beta_a$ has uniform level control at degree $`m`$ for the residual frame $\Delta$ from the earlier residue theorem.
Moreover $\beta_a/\beta_{\rm none}=\varphi(a)$ for each chart element $a$ by multiplicativity and nonzero denominator.
Since $T(O)\subseteq A$ has residue images generating $S$, the ratios of the tuple $\beta$ generate $S$.
The generating condition remains true for any set containing the range of $\beta$.
This verifies all the residue-space properties in lines 92–105, before applying the induction hypothesis.

### Induction in dimension d and compression of the residual degree

Use the canonical weight function w841755 for the tuple $\beta$ and degree $`m`$ in the residual frame.
By w605964 it is positive, satisfies the finite-exception condition and makes each $\beta_a$ a degree-$`m`$ section.
The section space is nonzero because it contains $\beta_{\rm none}$.
Its ratios generate $S$, so the algebraicity clause of w605964 gives a positive-degree basis witness at $`m`$.
The dimension of $S/k$ is $d$, since the residue basis is indexed by the complement of $`i`$ in a type of size $d+1$.
Apply the lower-dimensional induction hypothesis v413262 False $d$ $B$.
It yields a positive degree $n\le B$, a transcendence basis $y_j$ of $S/k$, and a nonzero multiplier $g$ such that $g,gy_j$ lie in the degree-$`n`$ residual-frame sections for the canonical weight.
No relative algebraic closedness assumption is introduced.

The original residue-power lifting theorem w745613 now applies.
Its hypotheses include the local map, the adapted bases, the zero weight $\nu(O)$, the degree-$`m`$ tuple $\beta$ with generating ratios and uniform control, and the nonzero residue at degree $m+1$.
Its conclusion gives $c\ne0$ and an additive degree offset $a_0$ so that for every power $`L`$, multiplication by $c$ maps the $`L`$th power of the span of the tuple $(g,gy_j)$ into the residual space at degree $a_0+nL$.
The source keeps the same multiplier for all powers.
The span-product lemma w066715, [P.M05774 33–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L33-L41), shows that

```math
g^L P\in\operatorname{span}_k\{g,gy_j\}^{\,L}
\quad\text{if }P\in\operatorname{span}_k\{1,y_j\}^{\,L}.
```

For a single factor the containment follows from the product of the singleton span of $g$ with the span of $1$ and the coordinates.
Raise the containment to the power $`L`$ and use membership of $g^L$ in the power of the singleton span.
Thus the lifting result supplies exactly the power containment required by w496632, the published residual degree-compression theorem.
That theorem also requires positive weights away from $O$ and nonzero residual sections at degrees $m,m+1$, already verified.
It yields $h\ne0$ with $h,hy_j$ in the residual space at degree

$$
N=(d+3)n+1.
$$

The degree bound $n\le B$ and positivity of $`n`$ give
$N\le(d+3)B+1\le(d+4)B$.
Both w745613 and w496632 remain invocations of the original proofs here.
No direct bound on the intermediate offset $a_0$ or on $`m`$ is required for the final estimate.

### Lifting the residual ratios and proving the two local clauses

By definition of the residual space, choose a lift $G_j$ in the degree-$`N`$ section space for $\nu$ and an element $x_j\in O$ such that $p^N G_j=x_j$ and

$$
\varphi(x_i)=h,\qquad
\varphi(x_j)=hy_j\quad(j\ne i).
$$

In particular $v_O(x_i)=1$ and $x_i\ne0$.
The common nonzero denominator $(p\Theta/J)^N$ defines the output tuple

$$
f_j=\frac{x_j}{(p\Theta/J)^N}.
$$

For every relative DVR $`U`$ and uniformizer $\pi$, adapted membership of $G_j$ in the frame $E$ and the change-of-frame equivalence yield

$$
w588642(D,U,N,f_j\Theta^N\pi^{N-\lceil N/\nu(U)\rceil},1).
$$

Indeed $f_j\Theta^N=G_jJ^N$ by the lift identity and nonzero denominator.
This is the uniform bound fa in lines 131–135.

There is some input coordinate $b_o$ nonintegral at $O$, since $\mu(O)=0$.
Apply the degree-one extraction v675756 to its original positive-degree uniform bound.
The exponent of the uniformizer is $w-\lceil w/w\rceil=w-1<w$, while $v_O(b_o)>1$ by nonintegrality.
Consequently $\Theta$ satisfies the degree-one local bound in $D$ at $O$.
Transfer to the frame $E$ to get the bound for $\Theta/J$.
The adapted-basis criterion at $u$ and $\Delta_E(u)=1$ show $v_O(\Theta/J)\le1$.
As $v_O(p)<1$, the denominator of $f_i$ has value strictly below one.
Using $v_O(x_i)=1$ gives $v_O(f_i)>1$.
The ratios $f_j/f_i=x_j/x_i$ for $j\ne i$ are integral at $O$ because the denominator $x_i$ has value one.
Their residues equal $y_j$ by the two lift equations and $h\ne0$.

The lifting criterion w933405, [P.M05774 44–71](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05774.lean#L44-L71), now gives the transcendence basis property.
For any nonzero polynomial in the ratios over $k$, evaluate it in the valuation ring.
Polynomial induction and compatibility of the residue map with scalars identify its residue with evaluation at the independent tuple $y_j$.
That residue is nonzero, so every such nonzero polynomial evaluation has value one.
This proves independence of the ratios.
The element $f_i^{-1}$ has value strictly below one.
If it were algebraic over the field of the ratios, clearing denominators of an algebraic relation gives a nonzero element of the algebra of the ratios equal to $f_i^{-1}$ times an element of the algebra generated by the ratios and $f_i^{-1}$.
The latter algebra is contained in $O$.
The nonzero element of the ratio algebra would have value one on the left, and value strictly below one on the right, a contradiction.
Therefore adjoining $f_i^{-1}$ to the independent ratios gives an independent tuple of full cardinality.
It is a transcendence basis by the original dimension.
The field generated by all $f_j$ contains the ratios and $f_i^{-1}$.
Thus $K$ is algebraic over that generated field.
The cardinality of the tuple of $f_j$ is again the dimension, so it is itself a transcendence basis.

Finally check w391041.
At every relative DVR $`U`$ where an output coordinate has value at least one, the first clause follows from fa by increasing its uniformizer exponent to $`N`$, which is the exponent for weight zero.
For the second clause also suppose all input coordinates $b_o$ belong to $`U`$.
Then $\mu(U)>0$ by construction and $U\ne O$.
Consequently $\nu(U)>0$.
Choose a uniformizer of $`U`$; the DVR existence lemma w405995 provides it.
The exponent $N-\lceil N/\nu(U)\rceil$ is strictly below $`N`$.
Apply v675756 to fa using $v_U(f_j)\ge1$ to obtain the degree-one bound for $\Theta$.
Together with integrality of all the input coordinates this forces $\mu(U)=1$, hence $\nu(U)=1$.
Now the exponent in fa is zero, so fa itself gives the required untwisted degree-$`N`$ local bound.
This proves both clauses and completes v017346 with the exact degree bound.
The use of an attaining zero-weight place and the later correction of the other weights are what allow the same output basis to satisfy both conditions.

See [uniformizer twists and the attaining section](../../Edition/P/UniformPoints/U/UniformizerTwistsAndLocalSections.lean#L17-L167),
[the local-section assembly](../../Edition/P/UniformPoints/L/LocalSectionCriteriaAssembly.lean#L13-L22),
[the adapted-basis comparison helpers](../../Edition/P/UniformPoints/A/AdaptedBasesAndValuationBounds.lean#L20-L123),
and [the residue induction and lifted output basis](../../Edition/P/UniformPoints/C/ControlledResidueBoundAssembly.lean#L18-L158).

---

Previous · [Adapted bases and regularity at every valuation](Regularity.md)

Next · [Bounds for polynomial operations](AlgebraicBounds.md)
