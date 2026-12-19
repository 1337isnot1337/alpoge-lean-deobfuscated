# Bounds for polynomial operations

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## The arithmetic input: exceptional numbers and their generated field

The exceptional-field estimate invoked in the rational-model argument
is proved in P.M09050, using the integer-polynomial and number-field
estimates of P.M99008. Here write $T_j(g)$ for the original arithmetic
growth function `T j g`, not for the function $U(j,g)$ used for
the later uniform bounds.

**Integer polynomials in one variable.**
In [P.M99008 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L8-L22), define

$$
L(p)=\sum_{i\in\operatorname{supp}p}|p_i|
$$

for $p\in\mathbb Z[X]$.
The algebra equivalence between univariate polynomials and
multivariate polynomials on the singleton variable set identifies
the coefficient at exponent $i$ with the coefficient at the
finitely supported exponent whose only value is $i$.
The support correspondence is a bijection; hence the coefficient
absolute-value sum is unchanged (`w418779`).
For the same reason the bound on total degree of the multivariate
polynomial is exactly the bound on the univariate natural degree
(`w917819`).
The proof includes the zero polynomial: both degree bounds are
verified using the absence of nonzero coefficients beyond the bound.
Evaluation at the singleton tuple with value $a$ equals ordinary
univariate evaluation at $a$ (`w954094`).

Consequently [P.M09050 14–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L14-L18)
gives the following characterization of the source's predicate
`w536022` (reading [`IsExceptionalNumber`](../../Edition/P/AdditionalResults/A/AlgebraicSizeAndValuationModels.lean#L21)):

```math
a\in S_g\quad\Longleftrightarrow\quad
\exists p\in\mathbb Z[X]\setminus\{0\},\ \deg p\le g,\ L(p)\le2^g,\ p(a)=0.
```

The equivalence preserves nonzeroness, the degree condition, the
coefficient sum and the evaluation identity in both directions.
In particular this is not a condition requiring the minimal
polynomial of $a$ to be monic over the integers.
For the source's separate size predicate `v074912`,
the certificate instead bounds each coefficient in absolute
value by $`g`$, as well as the degree by $`g`$.
The support contains at most $g+1$ exponents.
The inequality $(g+1)g\le2^{g+2}$ is proved by induction
in [P.M99008 23–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L23-L29).
Thus such a certificate gives $L(p)\le2^{g+2}$,
and hence membership in $S_{g+2}$ (`w324344`).
This explains the two-unit budget enlargement rather than
identifying the two size predicates.

**Bounding all the exceptional numbers at once.**
In [P.M09050 20–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L20-L36),
the earlier bounded-polynomial count `w074208` gives
a finite family of all bounded integer polynomials in the
singleton variable, including the zero polynomial if it
satisfies the size predicate.
After identifying them with univariate polynomials, take
the union of their finite sets of algebraic roots and
filter this union by membership in $S_g$.
The root multiset of the zero polynomial in Lean is empty;
this use of root multisets does not identify its actual
zero locus with a finite set.
Every element of $S_g$ occurs in the union because its
certificate is nonzero.
Conversely the final filter ensures that every element
retained belongs to $S_g$.
For each polynomial the cardinality of the root finset is
at most the cardinality of its root multiset, hence at most
its natural degree, which is at most $`g`$.
The bound on the number of polynomials is compared with
$T_9(g)$ in line 25 using the earlier growth identities.
Multiplication by $`g`$ is absorbed into $T_{10}(g)$ by
the indexed growth rule in line 29.
Thus `w361913` gives a finset $s$ with

$$
S_g=s,\qquad |s|\le T_{10}(g).
$$

It does not enumerate only irreducible certificates;
repeated roots and roots common to different polynomials
cannot increase the upper bound.

**Bounds on a leading-coefficient multiple of a root.**
Write $d=\deg p$ and $c=p_d$ for a nonzero integer polynomial.
The leading coefficient belongs to the support, so
$|c|\le L(p)$ by a single term of the coefficient sum
([P.M99008 30–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L30-L32)).
If $z$ is a complex root of $p$, the estimate
`v485831` in [33–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L33-L47) is

$$
|cz|\le L(p).
$$

When $|z|\le1$, use the leading-coefficient bound directly.
Otherwise $|z|>1$ and the root equation gives

$$
cz^d=-\sum_{i\in\operatorname{supp}p,\ i\ne d}p_i z^i.
$$

Each exponent on the right satisfies $i+1\le d$.
Multiply the triangle inequality by $|z|$ and compare
each resulting power $|z|^{i+1}$ with $|z|^d$.
After cancelling the positive common power $|z|^d$,
the result is bounded by the sum of the absolute values
of the nonleading coefficients, hence by $L(p)$.
The two cases avoid any division by $z$ when $z=0$.

For a root $x$ in a number field $F$, the element $cx$ is
integral over $\mathbb Z$ by the leading-coefficient
integrality theorem used at [P.M99008 60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L60-L60).
Every complex embedding $`\phi`$ sends the root equation to
the same integer polynomial evaluated at $\phi(x)$.
Applying the preceding estimate gives
$|\phi(cx)|\le L(p)$ (line 61).
Both the integrality and the conjugate bound concern $cx$;
the root $x$ itself is not assumed integral.

**Height of a root of an integer polynomial.**
In [P.M99008 64–87](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L64-L87), assume
$L(p)\le2^g$ and put $D=[F:\mathbb Q]$.
The source writes $x$ as the ratio of the integral pair
$(cx,c)$, using $c\ne0$.
The projective multiplicative height formula for this pair
has one local maximum at each place.
At each finite place both entries have absolute value
at most one by integrality.
At each infinite place both entries have absolute value
at most $2^g$: for $cx$ use the conjugate estimate,
and for $c$ use the leading-coefficient estimate.
The sum of the infinite-place multiplicities is $D$.
The finite-place product is at most one, so

$$
\operatorname{mulHeight}_1(x)\le(2^g)^D.
$$

Taking logarithms, the proof uses $\log 2<0.9$ (a consequence of `Real.log_two_lt_d9`) and
nonnegativity of the natural budgets to obtain

$$
\operatorname{logHeight}_1(x)\le(g+1)D.
$$

This is the field-dependent height appearing in the
number-field calculation. Dividing by the positive degree $D$
gives the normalized height bound for the exceptional number.
The polynomial certificate defines membership in the exceptional set.

**Bounding the degree of a field generated by a finite root set.**
In [P.M99008 48–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L48-L58),
`v301926` takes a finite set $s$ of elements of an
extension of $\mathbb Q$. Each has a nonzero annihilating
polynomial over $\mathbb Q$ of degree at most $`g`$.
The proof inducts on the finset.
For the empty set the generated field is $\mathbb Q$,
of dimension $1=g^0$.
For an insertion $z$ not already in $s$, the generated field
is the supremum of $\mathbb Q(z)$ and $\mathbb Q(s)$.
The degree of $\mathbb Q(z)$ is the degree of the minimal
polynomial of $z$, at most the degree of the given
nonzero annihilating polynomial.
The degree of the supremum is bounded by the product of
the two degrees.
Together with the induction hypothesis this gives

$$
[\mathbb Q(s):\mathbb Q]\le g^{|s|}.
$$

The argument does not assert equality or disjointness of
the fields generated by the individual elements.

Now in [P.M09050 76–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L76-L95),
choose an integer certificate $p_a$ for each $a\in S_g$.
Mapping coefficients into $\mathbb Q$ preserves nonzeroness
by injectivity and gives a rational annihilating polynomial
of degree at most $`g`$.
The exceptional field $F_g=\mathbb Q(S_g)$ is finite
dimensional, by adjoining the finitely many algebraic elements.
The previous degree bound and $|S_g|\le T_{10}(g)$ give
$[F_g:\mathbb Q]\le T_{12}(g)$ through the growth comparison
at line 87.
The source installs the number-field structure of $F_g$
at this point, before using its heights and discriminant.
The certificate for $a$ also vanishes on the corresponding
element of $F_g$: evaluation commutes with inclusion into
$\overline{\mathbb Q}$, and that inclusion is injective.
Using the height estimate just proved and the normalized
height identity in line 89 yields $h(a)\le g+1$ for $a\in S_g$.

**Converting a normalized height bound back to a certificate.**
For [P.M09050 37–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L37-L42),
`v602423` bounds $`|\phi(x)|`$ for any complex embedding
by $`\operatorname{mulHeight}_1(x)`$.
In the product formula for the affine height, the factor
at the infinite place associated to $`\phi`$ dominates
$`|\phi(x)|`$ (its multiplicity is positive).
Every other factor is at least one, so the whole product
dominates that one factor.
In [43–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L43-L70), let
$`D=[F:\mathbb Q]\le T_{12}(g)`$ and suppose
$\operatorname{logHeight}_1(x)\le gD$.
Exponentiate and use $\exp(1)<3$ to get

$$
\operatorname{mulHeight}_1(x)\le H=3^{gD}.
$$

The source bounds $H$ in its indexed growth system
at level three relative to $T_{12}(g)$.
The denominator-clearing theorem for affine height gives
a positive natural integer $n\le H$ with $nx$ integral.
For each complex embedding,

$$
|\phi(nx)|=n|\phi(x)|\le H^2.
$$

Apply the integral minimal-polynomial estimate
`v182749` of [P.M20502 126–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M20502.lean#L126-L133):
for an integral element all of whose conjugate norms
are bounded by $B\ge1$, its integer minimal polynomial
has degree at most $D$ and each coefficient is bounded
by $B^D D^D$.
Here use $B=H^2$ and write $q=\minpoly_{\mathbb Z}(nx)$.
The source chooses

$$
p(X)=q(nX).
$$

It is nonzero: its coefficient in the degree of the monic
polynomial $q$ is $n^{\deg q}\ne0$.
It vanishes at $x$ by composition of evaluation.
For indices above $\deg q$ its coefficients are zero.
For other indices the coefficient identity gives
$|p_j|=|q_j|n^j$.
The estimates used at lines 66–70 therefore give

$$
|p_j|\le (H^2)^D D^D H^D.
$$

The indexed product and power comparisons absorb this
expression into $`T_{19}(g)`$, also bounding the degree
by $`T_{19}(g)`$. This produces a certificate with
the separate coefficientwise size predicate.

In the assembly [P.M09050 98–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L98-L99),
take $x\in F_g$ with normalized height at most $`g`$.
Multiplication by the positive degree of $F_g$ gives
the required field-dependent logarithmic-height hypothesis.
The preceding lemma produces the size-$`T_{19}(g)`$ certificate;
the coefficient-sum conversion enlarges the size by two,
and the growth comparison in line 99 gives
membership in $S_{T_{20}(g)}$.
This implication is restricted to elements of $F_g$.
It is not a uniform degree bound on arbitrary algebraic
numbers of small normalized height.

**The discriminant bound for the generated field.**
The remaining input is `w739387` of
[P.M99008 88–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L88-L109).
Take a number field $F$ of degree $D$, a finite family
$w_0,\ldots,w_{N-1}$ of integral elements, and assume
agreement on all $w_j$ forces two complex embeddings
to coincide. Suppose all conjugates of the $w_j$ have
norm at most $h$, and $N,h,D\le t$, $14\le t$.

The primitive-element input
[P.M20502 67–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M20502.lean#L67-L89)
supplies an integral generator $\zeta$ for $F/\mathbb Q$
with

$$
|\phi(\zeta)|\le N(D^2N+1)^N h
$$

for every embedding.
To see the bound, for each ordered pair of distinct
embeddings $\phi,\psi$ the polynomial
$\sum_j(\phi(w_j)-\psi(w_j))Y^j$ is nonzero by separation.
The product over distinct pairs is nonzero and has
degree at most $D^2N$.
Choose an integer $a$ in $0,\ldots,D^2N$ outside its roots.
Then $\zeta=\sum_j a^j w_j$ is integral and its values
under different embeddings are distinct.
The primitive-element criterion gives $\mathbb Q(\zeta)=F$,
and the triangle inequality gives the stated bound.
The proof only needs separation of embeddings, not that
the $w_j$ form a basis.

Using $N,h,D\le t$, the elementary power-of-two estimates
at lines 91–96 bound the conjugates of $\zeta$ by

```math
2^{\,t+(3t+1)t+t}.
```

Take the power basis $1,\zeta,\ldots,\zeta^{D-1}$.
Each entry is integral, and its conjugates are bounded by
$B=2^{(t+(3t+1)t+t)t}$.
The determinant input
[P.M20502 91–124](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M20502.lean#L91-L124)
bounds the absolute value of the discriminant of this
power basis by $D!(DB^2)^D$.
Indeed the trace of each product of two basis elements
is bounded by $DB^2$ using the sum over embeddings.
The trace matrix is nonsingular because the elements
form a rational basis. Expanding the determinant gives
the factorial bound. Choose a $\mathbb Z$-basis of the ring
of integers and let $A$ be the matrix whose columns are the
coordinates of the powers of $\zeta$ in this basis. The entries
of $A$ are integers, so the power-basis discriminant is
$\det(A)^2$ times the field discriminant. This proves the
required divisibility even if the powers span a proper sublattice.
With $D\le t$ and $t\ge14$, the elementary inequalities
at [P.M99008 104–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99008.lean#L104-L109)
absorb the determinant estimate into $2^{t^5}$.
The result is $|\operatorname{disc}F|\le2^{t^5}$.

In [P.M09050 106–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L106-L113),
apply this to $F=F_g$ with the finite list of integral elements
$w_a=\operatorname{lc}(p_a)a$ indexed by $a\in S_g$.
They are integral by the leading-coefficient lemma and
their conjugates are bounded by $L(p_a)\le2^g$.
If two embeddings agree on all $w_a$, they agree on every
$a\in S_g$: cancel the nonzero integer $\operatorname{lc}(p_a)$,
which both embeddings fix. Since $S_g$ generates the field,
the embeddings coincide.
The previous estimates verify the input with
$t=T_{12}(g)$, including $14\le t$.
The final growth comparison at line 110 bounds the
discriminant by $T_{20}(g)$.
The degree estimate is enlarged to $T_{15}(g)$ for
the stated exceptional-field predicate.

The remaining clauses in the assembly [P.M09050 94–105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09050.lean#L94-L105)
use the earlier coefficientwise-size implication, the linear
certificate $X-q$ for an integer $q$ with $|q|\le g$,
and the fixed-field theorem.
For the linear certificate the budget is $g+1$;
the case $g=0$ is handled separately since then $q=0$.
An automorphism fixing every element of $S_g$ fixes
its generated field, and conversely.
The fixed-field identity for the fixing subgroup of $F_g$
therefore shows that an element fixed by all such automorphisms
belongs to $F_g$.
These conclusions, together with the count, height,
certificate, degree and discriminant estimates, are exactly
the conjunction `w181703` in
[P.M01073 13–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M01073.lean#L13-L16).
They supply the exceptional-field and exceptional-number
bounds used in the rational model, with no assumption
that the exceptional-number set itself is a field.

See the [reading integer-polynomial bounds](../../Edition/P/AdditionalResults/I/IntegerPolynomialRootAndFieldBounds.lean#L13-L114)
and [exceptional-number assembly](../../Edition/P/AdditionalResults/B/BoundedAlgebraicNumberEstimates.lean#L19-L118).

## Integer elimination and closure of bounded algebraic presentations

The rational-evaluation bound used in the following polynomial closure theorem is obtained by elimination, not by a bound on the heights of the evaluated elements.
The source distinguishes two statements both named w655437 in different namespaces.
The earlier one in [P.M19391 37–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19391.lean#L37-L40) concerns integer rational expressions over an independent tuple and a tuple of bounded algebraic elements.
The later statement in P.M01073 is a six-part closure theorem over the algebraic numbers.
Its proof is w930540.v784864 in P.M69567.
The earlier proof is w456828.B.v784864 in P.M70710.
Keep these names separate when following their applications.

Write $F=\overline{\mathbb Q}$.
An integer polynomial is bounded at $`g`$ when its total degree is at most $`g`$ and the sum of the absolute values of its coefficients is at most $2^g$.
Write $A_g(y,a)$ for w854558: there is a nonzero bounded integer polynomial $H(Z,Y)$ with $H(a,y)=0$.
The predicate w117227 additionally includes the parameter-tuple cardinality bound.
Write $Q_g(w,a)$ for w913216: two bounded integer polynomials $p,q$ satisfy $q(w)\ne0$ and $q(w)a=p(w)$.
No irreducibility or monicity is required of these certificates.
For the earlier statement the structural data w889322 require independence of $y$ over $\mathbb Q$, the combined cardinality bound $|\tau|+|\kappa|\le g$, and $A_g(y,w_l)$ for each $l$.
The final six-part statement instead assumes independence over $F$, separate cardinality bounds, and the bounded presentations w117227.
The distinction accounts for the larger intermediate parameter $2g$.

### Algebraicity and independence over the integers

The following arguments use a field $L$ of characteristic zero.
In [P.M47174 9–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L9-L18), w123946 of a set $S\subseteq L$ and an element $a$ means algebraicity of $a$ over the subalgebra $\mathbb Z[S]$.
The subalgebra need not itself be a field.
Every member of $`S`$ is algebraic over it by its inclusion.
The lemma w547770 proves that evaluation of an integer polynomial on a tuple of elements algebraic over $\mathbb Z[S]$ remains algebraic over it.
In the constant case use algebraicity of integer scalars.
For a sum use closure of algebraic elements under addition.
For multiplication by a variable use closure under multiplication and the hypothesis for the variable value.
The lemma w436465 identifies this predicate with membership in the closure of the algebraic-independence matroid.
Its closure transitivity gives w251559: if every member of $`S`$ is algebraic over $\mathbb Z[T]$, then any element algebraic over $\mathbb Z[S]$ is algebraic over $\mathbb Z[T]$.

For the option-variable equivalence of [P.M47174 19–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L19-L32), view $H$ as a polynomial in $Z$ with coefficients in $\mathbb Z[Y]$.
The evaluation identity w788286 is

$$
H(a,y)=\sum_j H_j(y)a^j.
$$

The proof uses polynomial induction, with the variable case split between the distinguished variable and the remaining variables.
Define an evaluation map from $\mathbb Z[Y]$ into $\mathbb Z[\operatorname{range}y]$ by taking the variables to the corresponding elements of that subalgebra.
Composing it with inclusion into $L$ recovers evaluation at $y$, by equality of the maps on the variables and integer constants.
Suppose $H(a,y)=0$ and some coefficient $H_j(y)\ne0$.
The polynomial in $Z$ obtained by the evaluation map into $\mathbb Z[\operatorname{range}y]$ is nonzero.
Indeed its $`j`$th coefficient maps to $H_j(y)$.
It has root $a$ by the preceding composition identity.
It therefore proves algebraicity over that subalgebra; this is w084747.
The nonzero evaluated coefficient need not be the leading coefficient of $H$.

A related coefficient extraction lemma v010477 is in [P.M47174 33–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L33-L42).
Suppose $y$ is independent over $\mathbb Z[\operatorname{range}u]$ and $\mu(y,u)=0$ for an integer polynomial on the two coordinate blocks.
Regard $\mu$ as a polynomial in the $y$ variables with coefficients in $\mathbb Z[U]$.
Evaluate the coefficient polynomials at $u$ in the subalgebra $\mathbb Z[\operatorname{range}u]$.
The resulting polynomial in the $y$ variables evaluates to zero by polynomial induction and compatibility of the coefficient evaluation.
Independence says that this entire polynomial is zero.
Taking any coefficient and then including into $L$ proves

$$
\mu_\alpha(u)=0.
$$

This extracts an integer relation on $u$ once a nonzero coefficient polynomial $\mu_\alpha$ has been selected before evaluation.
It does not assert that $\mu$ itself depends only on $u$.

The lemma w029846 in [P.M47174 49–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L49-L64) clears denominators of a rational multivariate polynomial $P$:
there are $`d\in\mathbb Z\setminus\{0\}`$ and $Q\in\mathbb Z[X]$ with $\iota_*Q=dP$.
For a rational constant take its denominator and numerator.
For a sum, multiply the two denominators and take the sum of the integer polynomials multiplied by the opposite denominators.
For multiplication by a variable keep the denominator and multiply the integer polynomial by that variable.
Thus the construction works for arbitrary variable type, not only a fixed finite box of monomials.
The implication from independence over $\mathbb Q$ to independence over $\mathbb Z$ is restriction of scalars.
For the reverse implication, a rational relation $P(u)=0$ would yield $Q(u)=0$ after clearing denominators.
Independence over $\mathbb Z$ forces $Q=0$.
Since $d\ne0$ in $\mathbb Q$, the equality $dP=\iota_*Q$ forces $P=0$.
This proves w390991.
The evaluation identity w468006 also shows that applying a ring homomorphism to a tuple transports any integer relation, keeping the identical integer polynomial and its size bound.

Two finite-rank consequences are needed in [P.M47174 43–48, 66–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L43-L81).
The matroid basis theorem v072991 selects a subfamily of a tuple that is independent over the given coefficient ring and over which every coordinate is algebraic.
It first chooses a basis of the range as a set, then an injectively indexed subfamily realizing that basis.
For w361913, if $y$ is independent over the integers and each $y_l$ lies in the algebraic closure of the range of $u$, its cardinality is at most the rank of that closure.
Closure preserves matroid rank, and the rank of the range of $u$ is at most its cardinality, itself at most $|\sigma|$.
Since independence makes $y$ injective, this proves $|\tau|\le|\sigma|$.
The conclusion concerns the lengths of the indexed tuples, even when $u$ has repeated entries.

For w604298 assume that $y$ is algebraically independent over $\mathbb Z$ and $u$ is algebraically dependent over $\mathbb Z$. We no longer assume that $y$ is algebraic over $\mathbb Z[u]$.
Choose a basis subfamily $u|_S$ over the integers and a basis subfamily $y|_T$ over $\mathbb Z[\operatorname{range}u]$.
Every $u_i$ is algebraic over the ring generated by $u|_S$.
Every $y_l$ is algebraic over the ring generated by all of $u$ and $y|_T$.
By transitivity and the identity for adjoining a union of two sets, every $y_l$ is algebraic over the ring generated by $u|_S$ and $y|_T$.
The preceding rank estimate gives $|\tau|\le |S|+|T|$.
The subfamily $`S`$ must be proper: otherwise independence of $u|_S$ would imply independence of $u$.
Thus $|S|<|\sigma|$, so that

$$
|\tau|<|T|+|\sigma|,\qquad
y|_T\text{ is independent over }\mathbb Z[\operatorname{range}u].
$$

Both properties will be used: the first for elimination of an augmented tuple and the second for extracting one of its coefficient polynomials.
See [reading algebraicity and independence](../../Edition/P/AdditionalResults/I/IntegralAlgebraicityAndIndependence.lean#L16-L88).

### Extracting a single relation from the uniform certificate theorem

The input v301926 called by rel is the uniform Nullstellensatz certificate, exported in the reading edition as
[degree_bound_of_annihilating_polynomials](../../Edition/P/AdditionalResults/S/SupplementaryPolynomialBoundExports.lean#L18-L19).
It is obtained from effective Nullstellensatz, Noether normalization and algebraic dependence degree bounds.
The certificate parameter w429958 is

$$
D(M,k)=(k+M+3)^{4(M+2)^3}.
$$

Consider a finite family of integer equations $Y_i(C,Z)$ of size $k$ with at most $M$ auxiliary variables $Z$. The parameter index type can be arbitrary. At a parameter tuple $c_0$ in an algebraically closed characteristic-zero field the theorem supplies an integer polynomial $\mu$ and a finite family $\mathcal R$ of integer polynomials on the parameter variables.
The bound on $\mu$ is $D(M,k)-1$, and on each $r\in\mathcal R$ it is $D(M,k)$.
It gives $\mu(c_0)\ne0$ and $r(c_0)=0$ for every $r\in\mathcal R$.
For any parameter tuple $c'$ in another algebraically closed characteristic-zero field satisfying the same nonzero and zero tests, the system $Y_i(c',Z)=0$ has a solution if and only if the system at $c_0$ does.
See [the exact uniform certificate statement](../../Edition/P/AdditionalResults/E/EffectiveNullstellensatzStatements.lean#L36-L41).
This input controls a constructible solvability test, rather than assuming that a projection of an algebraic set is closed.

In [P.M47174 175–185](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L175-L185), w884758 embeds a characteristic-zero domain into the algebraic closure of its fraction field.
Apply it to the integer polynomial ring on the parameter indices $\gamma$.
The images of the variables form an algebraically independent tuple $c_0$ over the integers because evaluation on the polynomial variables is the identity and the embedding is injective.
This is gen.
It is also independent over $\mathbb Q$ by w390991.
The lemma w576049 proves preservation of algebraic independence over $\mathbb Q$ by field embeddings using the integer evaluation identity and injectivity.

Now rel in [P.M70710 33–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L33-L44) assumes that in every characteristic-zero field, solvability of the auxiliary system at a tuple $c$ implies dependence of $c$ over $\mathbb Q$.
At the generic tuple $c_0$ this system cannot have a solution.
Apply the uniform certificate theorem there.
All members of $\mathcal R$ must be zero polynomials by independence of $c_0$ over the integers.
The nonzero evaluation $\mu(c_0)$ implies $\mu\ne0$.
Enlarge the size bound $D(M,k)-1$ to $D(M,k)$.
For any characteristic-zero field and any tuple $c$ admitting a solution, assume $\mu(c)\ne0$.
Embed that field into an algebraically closed extension using w884758.
The equations and the nonzero test survive under this embedding by the integer evaluation identity.
The tests from $\mathcal R$ all vanish because their polynomials are zero.
The uniform certificate therefore transfers solvability to $c_0$, contradicting independence.
Hence $\mu(c)=0$ for every such tuple, in every characteristic-zero field.
This is the full conclusion w243048; the output is a single nonzero integer polynomial uniform in the field.
See [reading rel](../../Edition/P/AdditionalResults/B/BoundedPolynomialExceptionalSets.lean#L39-L50).

### Encoding algebraic relations and rational expressions by equations

In [P.M47174 188–214](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M47174.lean#L188-L214), choose integer polynomials $H_l(Z,Y)$ for the intermediate algebraic coordinates and numerator-denominator pairs $p_i(Y,W),q_i(Y,W)$ for the output tuple $u$.
Let $L_l(Y)$ be the leading coefficient of $H_l$ in the distinguished variable.
The system v956908 has parameter variables $U$ and auxiliary variables $Y,W,V,D$, where $V$ and $D$ supply inverses.
It consists of the equations

$$
H_l(W_l,Y)=0,\qquad L_l(Y)V_l-1=0,
$$

$$
q_i(Y,W)U_i-p_i(Y,W)=0,\qquad q_i(Y,W)D_i-1=0.
$$

The inverse equations enforce the two nonvanishing conditions.
They are needed both to make the intermediate coordinates algebraic and to express the output as a rational expression.
The exact auxiliary-variable count is $|\tau|+|\kappa|+|\kappa|+|\sigma|$.
The proof of w917026 takes any solution and reads off its $Y,W$ blocks.
An equation $ab=1$ in a field implies $a\ne0$.
Conversely, given $y,w$ satisfying the original equations and nonvanishing conditions, set $V_l=L_l(y)^{-1}$ and $D_i=q_i(y,w)^{-1}$.
The resulting auxiliary tuple solves every equation.
These two directions justify the encoding without a denominator-clearing step that could introduce extraneous zeros.

The rank lemma w376738 assumes that the encoded system has a solution at a tuple $u$ algebraically independent over $\mathbb Q$.
Each coordinate of $y$ is algebraic over the ring generated by $y$.
Each $w_l$ is algebraic over that ring by w084747, since $L_l(y)\ne0$.
Consequently $p_i(y,w)$ and $q_i(y,w)$ are algebraic over the ring by w547770.
The relation $q_i(y,w)u_i=p_i(y,w)$ with $q_i(y,w)\ne0$ implies algebraicity of $u_i$ over the same ring, by the algebraicity lemma for a product with a nonzero factor.
The rank estimate w361913 with the roles of the tuples exchanged gives $|\sigma|\le|\tau|$.
Finally lead proves that $L_l(y)\ne0$ for the actual given independent parameters $y$: $H_l\ne0$ makes its leading coefficient nonzero as a polynomial, and independence prevents that polynomial from vanishing.
See [reading the encoded system and rank bound](../../Edition/P/AdditionalResults/I/IntegralAlgebraicityAndIndependence.lean#L194-L221).

The integer-size calculus used for this system is collected in [P.M70710 12–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L12-L30).
Renaming variables preserves size, and taking a coefficient in the option-variable presentation preserves size.
A variable has size one, and the constants zero and one have size zero.
The product of polynomials at sizes $g,g'$ has size $g+g'$.
Subtracting two polynomials of size $`g`$ has size at most $g+1$.
These are instances of the previously proved integer polynomial calculus w283160.
For a bounded exceptional relation on a subtuple, injective renaming keeps the polynomial nonzero and gives a relation on the entire tuple.
This is w336717.
For a rational expression on a subtuple, renaming both numerator and denominator transports the evaluation identity and nonzero denominator to the full tuple.
This is w179871; it does not require injectivity because nonvanishing is tested after evaluation.
A coordinate is itself a rational expression of size one, using its variable as numerator and one as denominator.

In w889322.v896483, [P.M70710 47–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L47-L58), assume structural data at $`g`$ and rational expressions for all $u_i$ in $(y,w)$ at $k\ge g$.
Assume $|\tau|<|\sigma|$ and the auxiliary-variable count is at most $M$.
Choose the $H_l$ from the structural data and the $p_i,q_i$ from the rational-expression hypotheses.
Each $H_l$ has size at most $k$.
The inverse equation for its leading coefficient has size at most $k+2$: taking a coefficient and renaming preserve size, multiplying by a new variable costs one, and subtracting one costs another.
The equation $q_iU_i-p_i$ has size at most $k+2$ by the same calculus.
So does the inverse equation for $q_i$.
Every system solution over a characteristic-zero field must have dependent parameter tuple $u$, because otherwise w376738 contradicts $|\tau|<|\sigma|$.
Apply rel with size $k+2$.
The actual tuple $u$ admits a solution by w917026 and lead, so the output polynomial vanishes at $u$.
Its nonvanishing and size certificate give

$$
\operatorname{Exceptional}_{D(M,k+2)}(u).
$$

The dependent-subtuple variant w889322.v616128 in [P.M70710 59–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L59-L70) assumes $Q_k(w,u_i)$ for all $i$, $g<k$, $|\sigma|\le g$, and dependence of $u$ over the integers.
Choose the subfamily $T$ given by w604298.
Apply the preceding lemma to the augmented output tuple $(y|_T,u)$.
Every $y|_T$ coordinate is a rational expression of size one in $(y,w)$.
The $u_i$ expressions are renamed from the $w$ variables.
The output length $|T|+|\sigma|$ exceeds $|\tau|$.
The number of auxiliary variables is

$$
|\tau|+2|\kappa|+|T|+|\sigma|\le3g,
$$

using $|T|\le|\tau|$, $|\tau|+|\kappa|\le g$, and $|\sigma|\le g$.
The lemma yields a nonzero integer polynomial $\mu$ of size $D(3g,k+2)$ vanishing on $(y|_T,u)$.
Use the two-block polynomial equivalence, with $y|_T$ as variables and coefficients in $\mathbb Z[U]$.
Some coefficient polynomial $C$ is nonzero because the equivalence is injective and $\mu\ne0$.
The coefficient extraction lemma v010477 gives $C(u)=0$ by independence of $y|_T$ over $\mathbb Z[\operatorname{range}u]$.
The integer polynomial calculus preserves the bound when taking this coefficient.
Thus the same bound holds for an exceptional relation on $u$ alone.
See [reading the two elimination lemmas](../../Edition/P/AdditionalResults/B/BoundedPolynomialExceptionalSets.lean#L53-L77).

For the earlier closure theorem w456828.B.v784864, [P.M70710 72–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70710.lean#L72-L81), take the output tuple $(a,y)$ indexed by $\operatorname{Option}(\tau)$.
Its distinguished entry $a$ has a size-$`g`$ rational expression in $w$ by hypothesis.
The remaining entries are coordinates of $y$, represented by their variables.
Apply w889322.v896483 at $k=g+1$ and $M=2g+1$.
Indeed the auxiliary-variable count is $2|\tau|+2|\kappa|+1\le2g+1$, and the output length is $|\tau|+1$.
The resulting relation on $(a,y)$ has size $D(2g+1,g+3)$.
The explicit tower comparison in lines 78–81 bounds this by $T(8,g)$: it expands $D$ into its base and its exponent and applies the indexed addition, multiplication and power rules.
This proves $A_{T(8,g)}(y,a)$ from the structural data and $Q_g(w,a)$.
See [reading the earlier closure theorem](../../Edition/P/AdditionalResults/B/BoundedPolynomialExceptionalSets.lean#L78-L87).

### Elimination of an element satisfying a specialized polynomial

The final input requires not only rational expressions, but roots of bounded polynomials with coefficients evaluated at $w$.
The auxiliary system w419095 in [P.M69567 23–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69567.lean#L23-L42) has parameter tuple $(a,y)$ and auxiliary variables $W_l$, inverse variables $V_l$ and one additional inverse variable $D$.
For a chosen coefficient index $`j`$ of the integer relation $R(Z,W)$, it consists of

$$
H_l(W_l,Y)=0,\quad L_l(Y)V_l-1=0,
$$

$$
R(a,W)=0,\quad R_j(W)D-1=0.
$$

The count of auxiliary variables is $|\kappa|+(|\kappa|+1)$.
The equivalence w606811 shows that solvability is exactly the existence of $w$ satisfying its coordinate equations and nonzero leading coefficients, the relation $R(a,w)=0$, and $R_j(w)\ne0$.
The inverse variables are chosen as in the earlier rational-expression system, now using $R_j(w)^{-1}$ in the last position.
The distinguished index $`j`$ need not be the index of the leading coefficient of $`R`$.

In v485831 of [P.M69567 43–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69567.lean#L43-L59), assume the given parameters $y$ are algebraically independent over $\mathbb Q$, each $w_l$ has $A_k(y,w_l)$, and $`R`$ has size $k$, vanishes at $(a,w)$, and has one nonzero evaluated coefficient.
For any solution of the encoded system, the $w_l$ are algebraic over the ring generated by $y$, and $a$ is algebraic over the ring generated by $w$ by w084747 applied to $`R`$.
Transitivity makes $a$ algebraic over the ring generated by $y$.
The entire parameter tuple $(a,y)$ is therefore algebraic over the ring generated by $y$.
If the parameter tuple were independent over $\mathbb Q$, the rank estimate would imply $|\tau|+1\le|\tau|$, a contradiction.
Hence rel applies at size $k+2$ and at any $M\ge2|\kappa|+1$.
The bound on the encoded equations follows from the same coefficient, renaming, product and subtraction rules.
The actual given tuple has a solution by w606811, with nonzero leading coefficients of all $H_l$ furnished by lead.
The conclusion is the nonzero integer presentation

$$
A_{D(M,k+2)}(y,a).
$$

See [reading auxiliary equations and root elimination](../../Edition/P/AdditionalResults/B/BoundedAlgebraicRelationElimination.lean#L28-L64).

### Assembly of the six closure clauses

In w930540.v784864, [P.M69567 62–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69567.lean#L62-L83), let the ambient field contain $F$, let $y$ be independent over $F$, let $|\tau|,|\kappa|\le g$, and let every $w_l$ have a bounded algebraic presentation at $`g`$.
Characteristic zero follows from the embedding of $F$.
Algebraic independence over $F$ implies algebraic independence over $\mathbb Q$ by restriction to the integers and w390991.
The structural data w889322 now hold at $2g$ by the combined cardinality bound and monotonicity of the witnesses.
The proof records an indexed estimate for $2g+1+2$ at level three over $T(0,g)$.
The certificate bound lemma v602622 in lines 10–12 bounds $D(M,k)$ at indexed level $j+4+2$ if both $M$ and $k$ are controlled at level $`j`$.
It follows by expanding the base $k+M+3$ and exponent $4(M+2)^3$ and applying the indexed rules.
The auxiliary implication w022064 in lines 69–72 uses $M=2g+1$ and size $2g+1$ for $`R`$.
The root-elimination lemma and the recorded indexed estimate enlarge its output bound to $T(20,g)$.
The original cardinality bound for $y$ is also enlarged, so the result is the full predicate w117227.

For the first clause, a bounded univariate polynomial $P$ over the integer polynomial ring in $w$ is assumed nonzero after coefficient specialization and vanishes at $a$.
Some evaluated coefficient is nonzero, since otherwise extensionality of the specialized polynomial would make it zero.
Use the inverse of the option-variable algebra equivalence to express $P$ as a multivariate integer polynomial $`R`$.
The integer polynomial calculus controls its size, and w788286 identifies the two evaluations.
Apply w022064 with that chosen coefficient index.
For the second clause, a size-$`g`$ rational expression in $w$ is also one at $2g$ by monotonicity.
The earlier w456828.B.v784864 gives a presentation at $T(8,2g)$, with the exact indexed comparison in the source enlarged to $T(20,g)$.
For the third clause, if $w$ is itself independent over $F$ and $a$ has a bounded presentation over $w$, take the polynomial $H$ of that presentation as $`R`$.
Its leading coefficient in the distinguished variable does not vanish at $w$ by algebraic independence over $\mathbb Q$ and lead.
Use the degree of $H$ in the distinguished variable as the coefficient index in w022064.
This produces the bounded presentation over $y$ at $T(20,g)$.

For the fourth clause suppose $w$ is dependent over $F$.
The source uses algebraicity of $F$ over the integers to extend independence from the integers to $F$; hence $w$ must already be dependent over the integers.
Use w889322.v616128 with structural size $2g$, rational-expression size $2g+1$, and output tuple $w$.
Its coordinate expressions are the variables themselves.
The required strict inequality $2g<2g+1$ holds even at $g=0$.
The parameter $3(2g)$ in the certificate is controlled by the indexed product rules used in line 77.
The output exceptional relation enlarges to $T(20,g)$ by v602622 and the tower comparison.
This is a relation on $w$ alone, not on the combined tuple.

For the fifth clause, when $1\le g$, the element $y_t$ has the relation $X_{\mathrm{none}}-X_{\mathrm{some}(t)}$.
The two variable indices are distinct, so injectivity of the variable map makes their difference nonzero.
The total degree is at most one and the coefficient sum at most two: this is the size-one estimate w884470.
Evaluation is zero by the definition of the tuple.
Enlarge the size to $`g`$, keeping the original bound on $|\tau|$.
For the sixth clause, an exceptional constant $c$ over $F$ has a one-variable nonzero integer relation of size $`g`$.
Transport that relation under the coefficient-field embedding by w461332 and rename its variable to the distinguished option index, which is an injective renaming.
It is still nonzero, vanishes at the image of $c$, and preserves the size bound.
Together with $|\tau|\le g$ this proves its presentation over $y$ without any increase of the parameter.
These last two clauses are sharper than the common $T(20,g)$ estimate.
This is the six-part closure theorem used in the following arithmetic coefficient-encoding argument.
See [reading curve_valuation_ratio_cases](../../Edition/P/AdditionalResults/B/BoundedAlgebraicRelationElimination.lean#L67-L88) and the [six-part statement](../../Edition/P/AdditionalResults/E/EffectiveAlgebraicBoundStatements.lean#L26-L31).

## Why bounded polynomial operations have a common quantitative bound

The framework input w316072 is defined in [P.M89610 24–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L24-L32) and proved as w827828 in [P.M27210 174–196](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L174-L196).
The assembly P.M69090 35 uses this theorem, not an unproved closure assumption.
Throughout this discussion put $F=\overline{\mathbb Q}$, let $K$ be a field extension of $F$, and let $\sigma,\kappa$ be finite index sets with $|\sigma|+|\kappa|\le g$.
Write $\mathcal B_g(P)$ for the predicate v071449 on polynomials over $F$.
It requires both

$$
\deg P\le g,\qquad P_\alpha\in E_g\quad\text{for every exponent }\alpha,
$$

where $E_g$ is the finite set of exceptional algebraic numbers of parameter $`g`$ described above.
In particular the coefficient condition includes zero coefficients outside the support.
For an integer polynomial $H$ the separate predicate v992012, denoted $\mathcal Z_g(H)$ here, requires

$$
\deg H\le g,\qquad \sum_{\alpha\in\operatorname{supp}H}|H_\alpha|\le 2^g.
$$

These are different predicates: the first concerns each coefficient's algebraic relation, the second concerns a sum of absolute values of integers.
Write $T(j,g)$ for the tower w456828.T, with $T(0,g)=g+65536$.
The tower composition estimate used in v594492 is

$$
T(j,T(k,g))\le T(n,g)\qquad(j+k+1\le n).
$$

Each bound $a\le T(j,g)$ with $j\le99$ implies $a\le U(1,g)$ by w753228.
The proof uses these intermediate bounds to obtain one common parameter $`U(1,g)`$ in the statement.

### Integer encodings and finite supports

The basic integer operations in [P.M27210 21–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L21-L34) are projections of the earlier integer-polynomial calculus w283160.
For $\mathcal Z_g(H)$ and a substitution $f$ with $\mathcal Z_{g'}(f_i)$ for all $i$, w156576 gives

$$
\mathcal Z_{g+gg'}(H(f)).
$$

The coefficient sum of a product is at most the product of the sums of the factors.
The total degree under the substitution is bounded by $gg'$.
These estimates explain why the parameter controls both the new degree and the coefficient sum.
For a finite tuple of integer polynomials $f_i$ satisfying $\mathcal Z_g$, w386072 gives

$$
\mathcal Z_{g+|\kappa|}\left(\sum_i f_i\right),
\qquad
\mathcal Z_{|\kappa|g}\left(\prod_i f_i\right).
$$

The empty sum and empty product are included.
The sum uses the size of the index set in the exponent bound, not the number of distinct monomials.
The product adds the degree and logarithmic coefficient-sum budgets.
When the variables split into $\sigma\sqcup\kappa$, the algebra equivalence regards an integer polynomial $`R`$ as a polynomial in the first block with coefficients in $\mathbb Z[X_\kappa]$.
The coefficient polynomial at an exponent $\alpha$ in the first block satisfies $\mathcal Z_g$ whenever $`R`$ does, by w220025.
The degree of that coefficient polynomial and its coefficient sum are bounded by those of $`R`$.
Finally w375114 gives $\mathcal Z_g(-H)$ and $\mathcal Z_{2g}(\partial_iH)$.
The sign does not change any absolute coefficient value.
The derivative introduces a nonnegative exponent factor bounded by $`g`$.

The finite-support estimate used by the encoding is proved in [P.M52341 12–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M52341.lean#L12-L25).
In v928440, if $\deg Q\le g$, every exponent in the support is at most $`g`$ in each coordinate.
The map from finitely supported exponent functions to their underlying functions is injective.
Thus the support injects into the product of $|\sigma|$ copies of $`\{0,\ldots,g\}`$, giving

$$
|\operatorname{supp}Q|\le(g+1)^{|\sigma|}.
$$

The box can contain exponents whose total degree exceeds $`g`$. The argument uses only that the support lies in this box.
In w221899 the monomial with exponent $\alpha$ and coefficient one is renamed and multiplied by one more variable.
If $\sum_i\alpha_i\le g$, this polynomial has integer size at most $g+1$.
The finite sum lemma w228578 combines a family of such polynomials of size $e$ over a finite set $`S`$ to give size $e+|S|$.
Its induction adds a new summand after enlarging its size bound to the induction parameter for the sum already constructed.
See [reading support and sum lemmas](../../Edition/P/AdditionalResults/M/MultivariatePolynomialSizeEstimates.lean#L17-L30).

The encoding in [P.M27210 39–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L39-L60) first notes that membership in $E_g$ implies $1\le g$.
Indeed the nonzero integer polynomial with the given algebraic root has positive degree, and its degree is at most $`g`$.
Taking the coefficient at the zero exponent shows that $\mathcal B_g(Q)$ implies $1\le g$ even for the zero polynomial.
The source chooses one finite set $E_g$ from the exceptional-number enumeration theorem, with

$$
|E_g|\le T(10,g).
$$

The bound for the augmented variable set is

$$
|\sigma\sqcup E_g|=|\sigma|+|E_g|\le T(11,g).
$$

The additional variables are indexed by the elements of this fixed finite set, not by a new independent choice of coefficient field for each polynomial.
For $Q=\sum_\alpha Q_\alpha X^\alpha$ define an integer polynomial

$$
\widetilde Q(X,Y)=\sum_{\alpha\in\operatorname{supp}Q}X^\alpha Y_{Q_\alpha}.
$$

Here the variable $Y_{Q_\alpha}$ exists by the coefficient predicate.
It is a variable, not an integer encoding of the numerical value of the algebraic coefficient.
Each summand has size at most $g+1$ by w221899.
Consequently the integer size of $\widetilde Q$ is at most $g+1+(g+1)^{|\sigma|}$ by the finite sum and support bounds.
The tower calculation in w505685 enlarges this to $T(4,g)$ using $|\sigma|\le g$.
For every commutative $F$-algebra $B$ and tuple $\xi\in B^\sigma$ the evaluation identity is

$$
\widetilde Q(\xi,(\iota_B(c))_{c\in E_g})=Q(\xi).
$$

It follows by expanding the finite sum and evaluating each monomial and coefficient variable.
The quantifier over $B$ matters: one can take $B=F[X_\kappa]$ to make this identity into a polynomial substitution identity.
There is no restriction that $\xi$ consist of algebraic numbers in this identity.
See [reading integer encoding](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L45-L66).

### Substitution over the algebraic numbers

The auxiliary evaluation theorem w466898 in [P.M27210 61–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L61-L64) takes an integer polynomial $H$ of size $`g`$ and at most $`g`$ algebraic arguments $c_i\in E_g$.
It obtains

$$
H(c)\in E_{T(20,g)}.
$$

The proof invokes the earlier arithmetic bound v784864 with the empty independent tuple, whose independence is automatic.
It uses $H/1$ as a rational expression, with denominator evaluation one.
Thus it proves bounded algebraic size, not merely algebraicity of the evaluation.

For w729032 in [P.M27210 65–73](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L65-L73), take an integer polynomial $H$ of size $`g`$ and a polynomial family $f_i\in F[X_\kappa]$ satisfying $\mathcal B_g(f_i)$.
The degree estimate for $H(f)$ follows from $\deg H\le g$ and $\deg f_i\le g$.
It is the coefficients that need additional arithmetic control.
For every $i$ choose the integer encoding $F_i(X,Y)$ of $f_i$ from w505685, of size at most $T(4,g)$.
Use the same variables $Y_c$ for all the encoded polynomials.
First form the integer polynomial $R(X,Y)=H(F_i(X,Y):i)$.
The integer substitution estimate gives size at most

$$
g+gT(4,g)\le T(6,g).
$$

The proof enlarges this to $T(10,g)$ so that the number of coefficient variables and their exceptional-number parameter are controlled by the same argument.
Regard $`R`$ as a polynomial in $X$ with integer polynomial coefficients in $Y$.
For each exponent $\alpha$, its coefficient $R_\alpha(Y)$ still has integer size at most $T(10,g)$.
The coefficient identity used in line 71 gives

$$
[ X^\alpha ]H(f)=R_\alpha((c)_{c\in E_g}).
$$

There are at most $T(10,g)$ entries of $E_g$, and each belongs to $E_{T(10,g)}$ by monotonicity.
The preceding evaluation theorem bounds the coefficient by the exceptional-number parameter

$$
T(20,T(10,g))\le T(31,g).
$$

Together with the degree estimate this gives $\mathcal B_{T(31,g)}(H(f))$.
The size of the original integer-polynomial variable set need not be bounded in this lemma; the target polynomial variable set and the finite set of coefficient variables are what the proof controls.

For two polynomials over $F$ the source uses one more encoding step, in v774573 at [P.M27210 74–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L74-L82).
Assume $|\sigma|,|\kappa|\le g$, $\mathcal B_g(P)$ and $\mathcal B_g(f_i)$.
Encode $P$ as an integer polynomial $\widetilde P$ of size $T(4,g)$.
In its first block substitute the given $f_i$.
In its second block substitute the constant polynomials $C(c)$ for $c\in E_g$.
Every such constant polynomial satisfies the algebraic coefficient predicate at the enlarged parameter, since $g\ge1$ and zero has that size bound.
Applying w729032 at $T(4,g)$ gives

$$
\mathcal B_{T(31,T(4,g))}(P(f)).
$$

The tower composition inequality then yields

$$
\mathcal B_{T(36,g)}(P(f)).
$$

This uses the algebraic evaluation identity of the encoding rather than assuming an integer coefficient bound for $P$.

In w880105 the endomorphism $f$ has the same variable set as $P$.
Write $A_0(x)=T(99,x)$ for w930540.A at level zero (P.M48547 12–14).
Here $`U(1,g)`$ is w930540.A at level three applied to $`g`$.
The local definition w756626.A shifts levels by five (P.M90883 7–8).
The lemma bounds every iterate of its substitution endomorphism by

$$
\mathcal B_{A_0^{[b]}(g)}((\operatorname{bind}_1 f)^{[b]}P).
$$

The zero-iterate case is the hypothesis.
For the successor step the preceding parameter is at least $`g`$, so both $f$ and the variable count satisfy the input bounds for v774573 at that parameter.
Its tower bound $T(36,-)$ is at most one application of $A_0$.
This proves the induction for all $b$.
Only at the final assembly does the extra restriction $b\le g$ give the common bound $`U(1,g)`$.
See [reading substitution and iteration](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L67-L96).

### Partial derivatives, integer coefficients and finiteness

For w983510 in [P.M27210 91–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L91-L98), the coefficient of a partial derivative is either zero or a product $n P_{\alpha'}$ with $n\le\deg P\le g$.
The zero branch uses the positive tower parameter to bound the algebraic number zero.
In the other branch represent multiplication by $n$ as the integer polynomial $nX$ in one variable.
Its integer size is at most $T(0,g)$: the degree is one and $n\le g$ gives the coefficient bound.
The single argument $P_{\alpha'}$ is exceptional at size $`g`$, hence also at $T(0,g)$.
Apply w466898 at this enlarged size.
The result has parameter

$$
T(20,T(0,g))\le T(21,g).
$$

The total degree of the derivative is bounded separately by that of the input.
This proves the polynomial derivative bound without asserting that multiplication of arbitrary exceptional algebraic numbers preserves the original parameter.

In w846476, [P.M27210 99–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L99-L101), start with an integer polynomial $H$ of integer size $`g`$.
Each coefficient $h_\alpha$ has $|h_\alpha|\le2^g$.
Its image in $F$ is a root of the nonzero integer polynomial $X-h_\alpha$.
That polynomial has degree one and coefficient sum at most $1+2^g\le 2^{g+2}$.
Thus every coefficient is exceptional at size $g+2$.
Mapping coefficients does not increase the degree, and the conclusion is $\mathcal B_{g+2}(\iota_*H)$.
In this clause the small bound $g+2$ is retained instead of enlarging it to $`U(1,g)`$.

For the count w066285 in [P.M27210 102–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L102-L107), the encoding gives a surjection onto the bounded polynomials from a suitable subset of the integer polynomials of size $T(4,g)$ on $\sigma\sqcup E_g$.
More precisely the whole bounded-polynomial set is contained in the image of that finite integer-polynomial set under evaluation of the coefficient variables.
One uses the extended-cardinality bound for an image; the encoding need not be unique.
The integer-polynomial count w074208 is applied at the augmented variable count.
The parameter sum is bounded by $T(12,g)$, since both $T(4,g)$ and the variable count at most $T(11,g)$ are bounded at level eleven before addition.
Its tower estimate therefore gives

```math
\operatorname{encard}\{P:\mathcal B_g(P)\}\le T(21,g),
```

using the composition of $T(8,-)$ with $T(12,g)$.
Every ideal generated by its size-$`g`$ elements is determined by a subset of this finite polynomial set.
The counting lemma used at the final assembly bounds the number of such ideals by the number of subsets, not by the number of individual polynomials.
The bound $2^{T(21,g)}$ is at most $T(23,g)$ in that assembly.
Both finite counts fit within $`U(1,g)`$.
See [reading derivative, integer map and count](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L97-L113).

### Bounded algebraic presentations over independent coordinates

For a finite algebraically independent tuple $y$ over $F$, the predicate w117227 on an element $a$ means that the length of $y$ is at most $`g`$ and there is a nonzero integer relation of size $`g`$ on $(a,y)$.
The tuple $y$ itself has no nonzero integer polynomial relation, by independence and injectivity of $\mathbb Z\to F$.
This is w092495 in [P.M27210 121–123](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L121-L123).
The theorem w884572 supplies the presentations of the coordinates $y_i$ when $1\le g$ and of the images of exceptional constants of size $`g`$.
The absence of an integer relation on $y$ is also needed to count the possible elements of bounded size.

In the direct prerequisite [P.M17483 14–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M17483.lean#L14-L42), separate the first variable of an integer relation $H(Z,Y)$.
Specializing the coefficients at $y$ gives

$$
h_y(Z)=\sum_j H_j(y)Z^j.
$$

The coefficient and degree estimate w517334 bounds the degree by $`g`$ and gives size-$`g`$ integer polynomial coefficients $H_j$ before specialization.
The evaluation identity ev gives $h_y(a)=H(a,y)$.
If $H\ne0$ and $h_y=0$, the leading coefficient of $H$ in the distinguished variable would be a nonzero size-$`g`$ relation on $y$.
This contradicts the hypothesis of nz.
Consequently each nonzero admissible $H$ produces at most $`g`$ distinct roots.
The proof takes the union of the root sets over the finite set of integer polynomials of size $`g`$, including the zero polynomial as an index whose Lean root finset is empty.
A witness $H\ne0$ ensures that membership in its root finset is equivalent to vanishing.
The union count in w361913 is

```math
T(8,g+|\operatorname{Option}(\kappa)|)\,g.
```

For $|\kappa|\le g$, w481141 of P.M27210 bounds the input $g+|\kappa|+1$ by $T(2,g)$.
The tower composition and multiplication then bound the count by $T(12,g)$.
This yields the finite size set in the framework, with no requirement that $K$ be algebraically closed.
Compare [reading specialized root sets](../../Edition/P/AdditionalResults/F/FiniteSpecializedAlgebraicRootSets.lean#L19-L47) and [reading count](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L142-L149).

For rational evaluation in w352420, take a tuple $w$ of at most $`g`$ elements with bounded presentations over $y$ and suppose

$$
q(w)\ne0,\qquad q(w)a=p(w),\qquad\mathcal B_g(p),\ \mathcal B_g(q).
$$

Encode both $p$ and $q$ as integer polynomials on $\sigma\sqcup E_g$.
The evaluation identities preserve the nonzero denominator and the equality.
The enlarged tuple consists of $w$ together with the images of the constants $E_g$.
Its cardinality is at most $T(11,g)$; the coordinates and the independent tuple have size bounds at this parameter by the earlier lemmas and monotonicity.
The integer encodings, of size at most $T(4,g)$, also fit into it.
The earlier rational-evaluation bound v784864 therefore applies at $T(11,g)$.
Its conclusion gives the presentation of $a$ at $T(20,T(11,g))$.
The source enlarges this to

$$
T(32,g).
$$

The argument is for a fraction with nonzero denominator, not a rational expression assigned a value at a pole.
See [reading subfield_param_main](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L132-L141).

### Deriving the bounded derivative relation

Let $\delta:K\to K$ be an $F$-derivation, and suppose $a$ and every $\delta(y_i)$ have bounded presentations of size $`g`$ over the independent tuple $y$.
The relation for $a$ cannot simply be differentiated and divided by its derivative in the distinguished variable: that derivative might vanish.
The source first uses the auxiliary theorem w051283 in [P.M19762 8–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19762.lean#L8-L43).
For a nonzero integer relation $H$ of size $`g`$, use the same specialization map $\phi:H\mapsto h_y(Z)$ as above.
It commutes with the distinguished partial derivative and the ordinary derivative in $Z$.
It also preserves evaluation at $a$.
The polynomial $h_y$ is nonzero by nonexceptionality of $y$.
The $`j`$-fold distinguished partial derivative of $H$ has integer size at most $2^jg$ by induction using the factor-two derivative bound.
If all derivatives through order $`g`$ vanished at $a$, the root multiplicity of $h_y$ at $a$ would be greater than $`g`$.
This contradicts its degree bound $`g`$, since the corresponding power of $Z-a$ divides $h_y$.
Characteristic zero is used in the root-multiplicity derivative criterion.
Choose the first nonvanishing derivative, of order $j+1\le g$; it has positive order because $H(a,y)=0$.
Then $\rho=(\partial_Z)^jH$ satisfies

$$
\rho(a,y)=0,\qquad \partial_Z\rho(a,y)\ne0,\qquad
\mathcal Z_{2^g g}(\rho).
$$

The last bound follows by $j\le g$ and monotonicity of the integer size predicate.
This is the precise relation supplied to w436514, rather than a minimal polynomial introduced with no integer size bound.
See [reading nonvanishing derivative theorem](../../Edition/P/AdditionalResults/N/NonvanishingPartialDerivativeRelation.lean#L13-L48).

Now apply the derivation chain rule to $\rho(a,y)=0$.
Since the coefficients are integers, $\delta$ annihilates them.
The chain rule gives

$$
\partial_Z\rho(a,y)\delta(a)+
\sum_i\partial_{Y_i}\rho(a,y)\delta(y_i)=0.
$$

By the nonzero denominator just established,

$$
\delta(a)=\frac{-\sum_i \partial_{Y_i}\rho(a,y)\delta(y_i)}
{\partial_Z\rho(a,y)}.
$$

The integer numerator is formed in the variables of $(a,y)$ and an extra block for $(\delta(y_i))$.
The denominator is the renamed distinguished partial derivative in the same variable set.
The cardinality of this enlarged set is $1+2|\kappa|$.
The integer derivative sizes start at $2(2^g g)$.
Multiplying each derivative by one extra variable, summing over $\kappa$ and taking the negative yields the numerator.
The tower arithmetic in [P.M27210 144–162](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L144-L162) bounds both integer polynomials by $T(6,g)$.
The enlarged variable count and the size of every coordinate also fit into $T(6,g)$, using the input bound on $a,\delta(y_i)$ and the earlier presentation of $y_i$.
The rational-evaluation input v784864 with this parameter yields

$$
T(20,T(6,g))\le T(27,g)
$$

as a presentation parameter for $\delta(a)$ over $y$.
The derivative clause of the framework follows by applying this argument separately to each member of $w$.
It does not require the derivatives of $w$ to be given in advance.
See [reading size_bound_derivation](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L150-L168).

### Converting algebraic-coefficient vanishing to an integer relation

The implication in w926371, [P.M27210 163–173](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L163-L173), starts with a nonzero polynomial $P$ over $F$ satisfying $\mathcal B_g(P)$ and $P(z)=0$.
Its conclusion is an integer relation on $z$ of size $T(33,g)$.
One cannot replace algebraic coefficients by integers while retaining the same equation.
Instead, the source embeds $F[X_\sigma]$ injectively into a field $L$ in which the images of the variables form an independent tuple $y$.
Write $\beta=P$ in the polynomial ring.
Its image $\phi(\beta)$ is nonzero.
By the earlier rational evaluation bound applied to $P/1$ at $T(0,g)$, the element $\phi(\beta)$ has a bounded integer relation with $y$.
To transfer that relation use the lemma pull in [P.M27210 108–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L108-L117).
In its general formulation, $A$ is an integral domain, $\phi:A\to L$ is injective, $\psi:A\to K$ is a ring homomorphism, and $\beta\ne0$ in $A$ satisfies $\psi(\beta)=0$.
The polynomial relation on $(\phi(\beta),\phi(t_i))$ pulls back to an identity $H(\beta,t)=0$ in $A$ by injectivity.
Separate the distinguished variable and take the first nonzero coefficient in its polynomial expansion:

$$
H(Z,T)=\sum_{j\ge j_0}H_j(T)Z^j,\qquad H_{j_0}\ne0.
$$

Since $\beta\ne0$ and $A$ is a domain, cancellation of $\beta^{j_0}$ in $H(\beta,t)=0$ gives

$$
H_{j_0}(t)\in\beta A.
$$

The source obtains this divisibility through w269268 and retains the size bound for the nonzero coefficient polynomial using w122795.
Applying $\psi$ yields $H_{j_0}(\psi(t))=0$.
Thus the specialization has a nonzero integer relation without the distinguished coordinate.
In the application $\psi$ is polynomial evaluation at $z$, and $t$ is the variable tuple $X$.
The rational-evaluation bound followed by the tower composition gives

$$
T(32,T(0,g))\le T(33,g).
$$

This is the claimed integer exceptional-tuple bound, without any assumption on the original tuple $z$ being independent.
See [reading pull](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L114-L123) and [reading exceptional_of_bounded_poly_zero](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L169-L179).

### Assembly of the polynomial closure properties

At [P.M27210 174–196](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27210.lean#L174-L196) the source gathers the preceding results into w316072.
For a homogeneous component, every coefficient is either the original coefficient or zero.
Its total degree is at most the original degree, so the original parameter $`g`$ suffices.
The derivative and substitution bounds use $T(21,g)$ and $T(36,g)$, respectively, both within $`U(1,g)`$.
The iterate bound uses $b\le g$ at this final stage, as explained above.
For arbitrary variable renaming, express renaming as substitution by coordinate polynomials.
At $T(0,g)$ these polynomials meet the algebraic coefficient bound; this also covers the possibility $g=1$.
The result is bounded by $T(36,T(0,g))\le T(37,g)$.
This proof allows repeated target variables in the renaming.
For evaluation at exceptional algebraic constants, substitute constant polynomials and read the coefficient at the zero exponent of the resulting constant.
For a sum of a bounded polynomial family, use the integer sum of coordinate variables as the outer polynomial in w729032.
Its size is bounded at $T(0,g)$, yielding $T(31,T(0,g))\le T(32,g)$.
For the product, the product of the coordinate variables already has integer size at most $`g`$, so w729032 can be applied at $`g`$.
The degree and arithmetic bounds are supplied by the same substitution theorem.
The integer-to-algebraic coefficient clause retains $g+2$ as above.
The polynomial and ideal counts use $T(21,g)$ and $T(23,g)$.
The integer relation for a vanishing tuple uses $T(33,g)$.
Finally the bounded presentation count, rational evaluation and derivation use $T(12,g)$, $T(32,g)$ and $T(27,g)$.
All of these tower indices are at most $99$, which permits the same common bound $`U(1,g)`$.
This proves the framework statement with all of its conjunctions, under the common cardinality hypothesis $|\sigma|+|\kappa|\le g$.
See [reading polynomial_closure_properties2](../../Edition/P/AdditionalResults/Q/QuantitativePolynomialClosure.lean#L180-L202) and [reading framework specification](../../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L30-L38).
The later ideal and fibre arguments can consequently use closure under these operations without introducing new arithmetic hypotheses.

## Extending bounded polynomial tests and choosing bounded points in fibres

The arithmetic framework uses agreement on bounded polynomial equations rather than equality of full evaluation kernels.
Its extension theorem w126738, specified in [P.M89610 36–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89610.lean#L36-L39), is proved by w444515 in P.M41905.
Write $F=\overline{\mathbb Q}$ and let $K/F$ be a field extension.
For a polynomial $P$ over $F$, use $\mathcal B_g(P)$ for the degree and exceptional-coefficient predicate v071449.
The equivalence of tuples $z,z'$ at size $`g`$, denoted here by $z\sim_g z'$, means

$$
P(z)=0\ \Longleftrightarrow\ P(z')=0
\quad\text{for every }P\text{ satisfying }\mathcal B_g(P).
$$

The tuples can lie in different extensions of $F$.
The equivalence is preserved by field embeddings, is symmetric and transitive, and can be weakened by reducing $`g`$.
A subset of a tuple space is invariant at size $`g`$ if membership passes from any member to every size-$`g`$ equivalent tuple in that space.
This is the predicate w673381.
The separate valuation equivalence w734571 compares the order of the values of every pair of bounded polynomials, not just their vanishing.
The conclusion of w126738 concerns finite index sets $\sigma,\kappa$ with $|\sigma|+|\kappa|\le g$.
The target field in the extension conclusion is algebraically closed, while the source field need not be.
See [reading framework statements](../../Edition/P/AdditionalResults/B/BoundedPolynomialAndFieldStatements.lean#L26-L43).

### Passing between the two arithmetic size predicates

The imported comparison framework has its own coefficient predicate, w399838.w123946.
A coefficient $c$ satisfies this predicate at $`R`$ when a nonzero polynomial $p\in\mathbb Z[X]$ satisfies

$$
p(c)=0,\qquad \deg p\le R,\qquad |p_j|\le R\quad\text{for all }j.
$$

The exceptional-number predicate w536022 instead requires a degree bound $`g`$ and a sum of absolute values of coefficients bounded by $2^g$.
These are not identical size conventions.
The first pair of lemmas in [P.M42425 11–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42425.lean#L11-L22) compares them in both directions.
For w637391, a polynomial witnessing the imported predicate at $`g`$ has at most $g+1$ coefficients, so its coefficient sum is at most $g(g+1)$.
The source uses the conversion theorem w324344 to put the resulting algebraic number in the exceptional set at $g+2$.
For w661304, start with the witnessing polynomial of an exceptional algebraic number at $`g`$.
Each coefficient in the support is bounded by the sum of absolute values of coefficients.
A coefficient outside the support is zero.
The estimate $2^g\le U(1,g)$ and $g\le U(1,g)$ therefore give the imported predicate at $`U(1,g)`$.
It is the very same integer polynomial that witnesses this implication.

The comparison of the polynomial predicates also needs descent of coefficients.
In [P.M41350 28–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41350.lean#L28-L42), evaluation of an integer polynomial commutes with a field embedding, so the imported coefficient predicate holds for a scalar exactly when it holds for its image.
Mapping coefficients preserves the support and total degree, since the field embedding is injective.
If $k$ is algebraically closed of characteristic zero, an element of an extension $K$ satisfying the imported predicate is in the image of $k$.
Indeed the nonzero witnessing polynomial over the integers remains nonzero over $k$ by characteristic zero.
It splits over $k$, and every root in $K$ comes from a root in $k$.
Applied coefficient by coefficient, this also shows that a polynomial satisfying the imported predicate over $K$ comes from a polynomial over $k$.
The proof uses membership in the range of coefficient mapping, not a choice of a ring homomorphism $K\to k$.

For differences of polynomials the imported bound in [P.M41350 18–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41350.lean#L18-L26) is $\operatorname{ack}(4,g+18)$.
The coefficient estimate is obtained by multiplication by $-1$ and addition in its own arithmetic calculus.
The polynomial's total degree is bounded by the maximum of the two input degrees.
The comparison w236842 in [P.M42425 23–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42425.lean#L23-L29) gives

$$
\operatorname{ack}(4,g+18)+2\le U(2,g).
$$

It uses two strict increases of the second argument, from $g+18$ to $g+19$ and then to $g+20$.
The value at $g+20$ is bounded by $\operatorname{ack}(6,U(1,g))$, which fits into $U(2,g)$.
The extra two in the inequality is needed for conversion back to the exceptional-number predicate.

The assembly w384329, [P.M42425 31–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42425.lean#L31-L54), supplies equality and valuation comparison extension in the imported framework.
For equality the comparison parameter has type Unit and the test on two values is equality.
For the valuation comparison the parameter is a proper valuation subring $O\ne\top$, and the test is $v_O(x)\le v_O(y)$.
The latter uses the valuation extension theorem with its hypotheses of properness for both subrings.
The bounded-fibre input for equality is supplied in an uncountable algebraically closed field.
Its one-variable ingredient w690790 in [P.M41350 10–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41350.lean#L10-L17) takes the complement of the finite union of roots of the nonzero polynomials in a finite test family.
All points of this complement agree on which polynomials of the family vanish: only zero polynomials do.
The complement is uncountable because the field is uncountable and the root union is finite.
It also contains a natural-number scalar among the first one more than the cardinality of the root union, since characteristic zero makes those scalars distinct.

For the conversion of set invariance, first assume a subset $`S`$ of $K^\sigma$ invariant under size-$`g`$ vanishing tests over $F$.
If two tuples agree on imported equality tests at $U(2,g)$, compare a polynomial $P$ of size $`g`$ over $F$ to zero.
The source enlarges the parameter to $g+1$ so that the zero polynomial also satisfies the coefficient bound.
It renames the coordinates through the finite-coordinate equivalence and maps coefficients into $K$.
The preceding comparison bounds these imported polynomials by $U(1,g+1)\le U(2,g)$.
Hence agreement on the imported tests gives agreement on the original vanishing tests and transfers membership of $`S`$.

Conversely assume $`S`$ invariant under imported equality tests at $`g`$.
For two imported size-$`g`$ polynomials $P,Q$ the equality of their values is vanishing of $P-Q$.
The difference bound and the coefficient-descent lemma lift $P-Q$ to a polynomial over $F$.
Its size in the exceptional-number convention is at most $\operatorname{ack}(4,g+18)+2$.
After renaming, it satisfies the bound $U(2,g)$.
Agreement on the original vanishing tests at this enlarged bound therefore gives agreement on every imported equality test at $`g`$.
This proves the other set-invariance implication.
Both comparisons retain the shift in parameter; they do not identify the two notions at the same size.
See [reading equality and valuation consequences](../../Edition/P/AdditionalResults/E/EqualityAndValuationFrameworkBounds.lean#L16-L59).

### A common field and the algebraic witnesses

The first two lemmas in [P.M41905 12–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L12-L28) construct a common field for two extensions $L,L'$ of a field $k$.
The tensor product $L\otimes_k L'$ is nontrivial by injectivity of the inclusion from $L$.
Take a maximal ideal $\mathfrak m$ of that tensor product and its quotient field.
The algebraic closure

$$
\Omega=\overline{(L\otimes_k L')/\mathfrak m}
$$

has algebra homomorphisms from both $L$ and $L'$ by composition with the tensor inclusions.
As homomorphisms of fields, they are injective.
The tensor product itself need not be a domain.
When $k=F$, apply the same construction once more, with the common field and $\mathbb C$.
The complex field has an $F$-algebra structure by algebraic closedness.
The composite embeds $\mathbb R$ as a set in the new field, so the common algebraically closed field is uncountable.
The two original embeddings are composed with its inclusion.
This construction is distinct from the common-field input w710439 that additionally realizes every prime evaluation kernel.

The eventual-boundedness facts w147368 and w351792 are in [P.M41905 30–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L30-L44).
Every $c\in F$ is algebraic over the integers, by passage from $\mathbb Q$ to its fraction-ring presentation.
Choose a nonzero integer polynomial with root $c$ and convert it to a one-variable multivariate polynomial.
Every sufficiently large $`R`$ bounds its degree and the sum of absolute coefficient values.
In particular that sum is at most $2^R$.
Thus $c$ is exceptional at every sufficiently large parameter.
For a polynomial over $F$, combine the degree bound, eventual boundedness of zero, and eventual boundedness of every coefficient in its finite support.
The resulting common eventual bound controls all coefficients, including those outside the support.
This assertion is eventual rather than a uniform quantitative bound for an arbitrary given polynomial.
It will be used only for a finite family of fixed coordinate equations below.

Define the bounded algebraic witness predicate w987681 in [P.M41905 46–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L46-L47).
For a parameter tuple $a$ and an element $b$, it asks for a polynomial $P(X,Z)$ over $F$ of size $`g`$ such that

$$
P(a,b)=0,\qquad \exists t\quad P(a,t)\ne0.
$$

The second requirement is essential: it says that the polynomial after specializing $X=a$ is not identically zero as a function of the last coordinate.
A relation that vanishes for every last coordinate would give no algebraicity of $b$ over the parameter field.

In w987681.v377363, let $j:E\to\Omega$ be an embedding of an algebraically closed extension $E/F$, and suppose the parameters are $j\circ z$ for $z\in E^\sigma$.
Map the polynomial $P$ to $E[Z]$ by evaluating the parameter variables at $z$ and keeping the last variable as the indeterminate.
Call the result $p$.
For every $t\in\Omega$, evaluation of $p$ along $`j`$ agrees with $P(j\circ z,t)$.
This is an equality of algebra homomorphisms proved on the two blocks of variables.
The witness $t$ makes $p$ nonzero, and the relation at $b$ makes $b$ algebraic over the embedded field $E$.
The minimal polynomial over the algebraically closed field $E$ has degree one.
Consequently there is $c\in E$ with $j(c)=b$.
No assumption that the ambient field $\Omega$ is algebraic over $E$ is used.

In the empty parameter case, w987681.small in [P.M41905 58–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L58-L69) applies the preceding descent with $E=F$.
Write $b=\iota(c)$.
Rename the single last variable of the witness polynomial to the Unit variable.
The witness of nonvanishing at another element implies this renamed polynomial is nonzero, since renaming is injective.
Its evaluation at $c$ is zero by compatibility with the embedding.
At $1\le g$ the renaming preserves the polynomial size.
The polynomial-closure theorem w316072 converts this nonzero algebraic-coefficient relation into an integer relation of size $`U(1,g)`$.
Thus $c$ is exceptional at $`U(1,g)`$.
The proof yields a quantitative bound on the descended scalar, not merely that $b$ is algebraic.
See [reading common fields, eventual bounds and witnesses](../../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L18-L75).

### Extending tests within a common field

The subtraction lemma v121055 in [P.M41905 71–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L71-L79) uses the polynomial-closure input, this time in the exceptional-coefficient convention.
Assume $|\sigma|+2\le g$ and $\mathcal B_g(P),\mathcal B_g(Q)$.
The constant polynomial $-1$ has the required coefficient bound at $`g`$.
Form $(-1)Q$ by the product clause for a two-entry family at $`g`$.
The result satisfies $\mathcal B_{U(1,g)}$.
Then form the sum $P+(-1)Q$ by the sum clause at the enlarged parameter.
The two applications of closure give $\mathcal B_{U(2,g)}(P-Q)$, using the hierarchy equality for the two successive applications.
The $+2$ in the cardinality bound counts the two indices in $`\mathrm{Fin}\,2`$ for each operation. The set of polynomial variables stays the same.

The next lemmas in [P.M41905 81–116](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L81-L116) transport the two comparison conventions for an algebraically closed ambient field $\Omega$.
The map up sends a polynomial of original size $`g`$ over $F$ to an imported-size-$`U(1,g)`$ polynomial over $\Omega$.
It preserves total degree and uses the coefficient conversion in w864303.
The map in v105279 works in the reverse direction.
For every coefficient of an imported-size-$`g`$ polynomial $P$ over $\Omega$, choose its preimage in $F$ exceptional at $g+2$ by w864303.
Reconstruct $Q$ from those chosen coefficients on the support of $P$.
The coefficient map takes $Q$ to $P$ by the support expansion formula.
Since the coefficient map is injective, equality of mapped coefficients proves that the reconstructed coefficients agree with the chosen ones even outside the support.
Total degree is preserved by the map.
The parameter $`U(1,g)`$ bounds $g+2$ and the original degree, so $\mathcal B_{U(1,g)}(Q)$ holds.

The evaluation identity w201548 commutes this coefficient map with evaluation in the imported finite-coordinate presentation.
For any imported comparison relation $r$ on the values of two polynomials, w607116 therefore takes imported equivalence at $`U(1,g)`$ and yields agreement of $r$ on every pair of original-size-$`g`$ polynomials.
The converse w416153 takes agreement of $r$ on every original-size-$`U(1,g)`$ pair and yields imported equivalence at $`g`$.
It uses the two coefficient descents just proved.
For the equality comparison specifically, w689211 starts with imported equivalence at $U(2,g)$.
Compare $P$ to zero after increasing its parameter to $`U(1,g)`$.
This gives $z\sim_g z'$.
The equivalence conclusion is only about vanishing of the original bounded polynomials.
See [reading transport of comparisons](../../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L77-L122).

The tuple type in the following extension lemmas is the function space $\sigma\to\Omega$ equipped with the identity finite-coordinate chart.
For valuation comparison, w914126 in [P.M41905 123–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L123-L129) starts with proper valuation subrings $O,O'$ and agreement of all size-$`U(3,g)`$ original valuation comparisons for $z,z'$.
The imported extension input is applied at $`U(1,g)`$, which is at least $65536$ and bounds the two index-set cardinalities.
Its required stronger imported equivalence is obtained by the reverse transport w416153 and the hierarchy comparison

$$
U(1,A_{\rm imp}(1,U(1,g)))\le U(3,g),
$$

where $A_{\rm imp}$ denotes the imported hierarchy.
The additional tuple $w$ can then be extended to a tuple $w'$ on the other side.
The imported agreement on the combined tuples transports by w607116 to agreement on original size-$`g`$ valuation comparisons.
The valuations are not required to have a common value group; only the truth values of their order comparisons are transported.

For equality extension, w389736 in [P.M41905 130–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L130-L139) starts with $z\sim_{U(6,g)}z'$.
Apply the imported equality extension at $U(2,g)$.
The reverse comparison transport requires agreement on pairs of original polynomials at a bound at most $U(4,g)$, since

$$
U(1,A_{\rm imp}(1,U(2,g)))\le U(4,g).
$$

For two such polynomials, equality of their values is equivalent to vanishing of their difference.
The subtraction lemma bounds the difference by $U(2,U(4,g))$, which is at most $U(6,g)$.
The size assumption on $z,z'$ consequently supplies the required comparison agreement.
The imported extension returns a tuple $w'$ with equality agreement on the enlarged coordinate space at its output parameter.
Apply w689211 to get

$$
(z,w)\sim_g(z',w').
$$

This lemma is initially within one algebraically closed field, not yet the cross-field conclusion of w126738.
See [reading valuation and equality extensions](../../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L129-L145).

### Invariant fibres and finite algebraic approximations

Let $\Omega$ now be uncountable and algebraically closed. Take a size-$`g`$ invariant set $`S`$ with $|\sigma|+|\kappa|\le g$ and suppose $(a,b)\in S$.
The fibre lemma w644784 in [P.M41905 141–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L141-L153) applies the imported bounded-fibre input at $U(2,g)$.
The same fixed parameter $a$ is used throughout the fibre.
Agreement of imported equality tests at the chosen parameter yields original vanishing agreement by w689211.
Therefore the original invariance assumption supplies the imported invariance hypothesis.
The first conclusion is a tuple $b'$ in the fibre with an imported bounded-algebraicity witness for each coordinate $b'_j$.
If the fibre is countable, each coordinate of the given $b$ has such a witness, and the theorem bounds the natural-number cardinality of the fibre.
In particular the second conclusion is not asserted for an arbitrary infinite uncountable fibre.

For each witness polynomial over $\Omega$ the reverse coefficient transport v105279 produces a polynomial over $F$.
The two evaluation conditions are preserved by mapping coefficients, so the relation and the nonzero test at another last coordinate survive.
The quantitative comparison bounds the resulting witness predicate w987681 at $U(5,g)$.
The imported count bound $A_{\rm imp}(2,U(2,g))$ is at most $U(4,g)$.
Hence

```math
\begin{gathered}
\exists b'\colon (a,b')\in S,\quad
\forall j\ w987681(U(5,g),a,b'_j),\\ S_a\text{ countable}\ \Longrightarrow\ \left(\forall j\ w987681(U(5,g),a,b_j)\right)
\ \land\ \operatorname{Set.ncard}(S_a)\le U(4,g).
\end{gathered}
```

Here $`S_a=\{v:(a,v)\in S\}`$.
Finiteness matters because `Set.ncard` returns zero on infinite sets.
In [P.M72662 63–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72662.lean#L63-L68) the proof embeds this countable fibre into tuples of roots drawn from a finite set.
The product estimate in [P.M92392 7–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M92392.lean#L7-L12) proves finiteness and bounds the cardinality of the whole fibre.

The auxiliary empty-block lemma w331618 in [P.M41905 155–157](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L155-L157) takes a size-$`g`$ invariant subset of $`\Omega^\sigma`$.
Its pullback to the tuple space indexed by $\varnothing\sqcup\sigma$ is invariant at $g+1$.
To transfer each bounded test, rename its variables by the second inclusion.
This inclusion is injective and preserves the coefficient bound at the enlarged positive parameter.
Evaluation after renaming agrees with evaluation on the original tuple.
The source keeps the extra one in the size.

For v749107 in [P.M41905 159–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L159-L168), take any tuple $z$ in an extension $\Omega/F$ with $|\sigma|\le g$.
Embed $\Omega$ into a common uncountable algebraically closed field $E$ by w641148.
In $E$, consider the set of tuples that are size-$`g`$ equivalent to $z$.
It is invariant by transitivity and contains the image of $z$.
Use the empty-block lemma and the existential part of w644784 at parameter $g+1$.
This yields a tuple $b$ of the same size-$`g`$ equivalence class, each of whose coordinates has a witness over the empty parameter tuple at $U(5,g+1)$.
Apply w987681.small to each coordinate.
The witnesses descend to $a_i\in F$ exceptional at

$$
U(1,U(5,g+1))\le U(7,g).
$$

The equality $b=\iota\circ a$ and preservation of equivalence under field embeddings give $z\sim_g a$.
Thus the bounded algebraic tuple need not realize the full evaluation kernel of $z$.
It realizes precisely the bounded equivalence required by the theorem.
See [reading invariant fibres and bounded points](../../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L147-L174).

### Assembly over different fields and the finite-set conclusion

The final theorem w444515, [P.M41905 170–205](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41905.lean#L170-L205), gathers four conclusions.
For the first, take an arbitrary source field $L/F$, an algebraically closed target field $K/F$, tuples $z,z'$ in these fields, respectively, and $w$ in the source field.
Assume $z\sim_{U(9,g)} z'$.
Embed both fields into a common uncountable algebraically closed field $\Omega$ using w641148.
Within that field apply w389736 at the weaker hypothesis $U(6,g)$.
The output is a combined tuple with the target parameter block and some additional tuple in $\Omega$ agreeing with $(z,w)$ at size $`g`$.
It is not yet an additional tuple in $K$.
Use the invariant set in $\Omega$ of tuples equivalent to the image of $(z,w)$.
In its fibre over the image of $z'$ the existential witness conclusion of w644784 gives another tuple with each additional coordinate bounded algebraic over that fixed parameter block.
Since $K$ is algebraically closed, the descent lemma w987681.v377363 places each of these coordinates in the image of $K$.
Choose their preimages $w'_j$ in $K$.
Compatibility with both embeddings and transitivity of bounded equivalence give $(z,w)\sim_g(z',w')$ in the original fields.

The second conclusion follows directly from v749107, enlarging the coefficient bound $U(7,g)$ to $U(9,g)$.
For the third, take a finite size-$`g`$ invariant subset $`S`$ of $F^\sigma$.
Embed $F$ in an uncountable algebraically closed field $\Omega$.
Let $`S^*`$ be the set of tuples in $`\Omega^\sigma`$ size-$`g`$ equivalent to at least one member of $`S`$.
The image of $`S`$ is contained in $`S^*`$.
For the reverse inclusion, fix $b\in S^*$.
Choose a common sufficiently large parameter $R\ge g$ bounding every polynomial

$$
X_i-c_i\qquad(c\in S,\ i\in\sigma)
$$

in the original coefficient convention.
Such a parameter exists by w351792 and finiteness of the family.
The theorem v749107 gives $a'\in F^\sigma$ with $a'\sim_R b$.
Since $b$ is equivalent at $`g`$ to some member of $`S`$ and $R\ge g$, invariance puts $a'$ in $`S`$.
Its own coordinate polynomials $X_i-a'_i$ thus belong to the chosen bounded family at $`R`$.
They vanish at $a'$, so they vanish at $b$ by the size-$`R`$ agreement.
Therefore $b_i=\iota(a'_i)$ for every $i$.
This proves $S^*=\iota(S)$, not just a bound on the number of representatives of equivalence classes.
The eventual parameter $`R`$ is eliminated from the final estimates.

Now $`S^*`$ is finite and hence countable, since the map from $`S`$ is injective.
Use w331618 and the countable-fibre part of w644784 with the empty parameter block at $g+1$.
For a nonempty $`S`$ choose any member to apply the countable-fibre conclusion; the empty case has cardinality zero.
The bound on the whole fibre is $U(4,g+1)$, which the source enlarges to $U(9,g)$.
By the image equality and injectivity this is also a bound on $|S|$.
For every member and each coordinate, the countable-fibre conclusion also gives an empty-parameter witness at $U(5,g+1)$.
The small-witness lemma puts its preimage in $F$ in the exceptional set at $U(1,U(5,g+1))$.
Enlarging to $U(9,g)$ proves the required coefficient bound for every member of $`S`$, not only some chosen representative.
Finally the fourth conclusion is w914126 with the stronger input valuation parameter $U(9,g)$ weakened to $`U(3,g)`$.
This completes all four clauses of w126738.
The framework assembly P.M69090 38 supplies the two previously proved inputs w864303 and w316072 to w444515.
See [reading equivalence_extension_of_closure](../../Edition/P/AdditionalResults/B/BoundedTupleEquivalenceExtension.lean#L176-L211).
The following ideal and bounded-linear-relation arguments use this extension theorem to transport vanishing conditions on finite tests across fibres.

---

Previous · [Taylor estimates and residue bases](TaylorCharts.md)

Next · [From heights to one equation](HeightDichotomy.md)
