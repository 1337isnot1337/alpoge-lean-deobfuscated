# General type in a tower of fields

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Descending a general-type certificate to a smaller coefficient field

The descent theorem w825979 in [P.M32657 79–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L79-L79) ([reading](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L85-L85)) is the following
statement for a characteristic-zero base $k$.
Let $j:K\to L$ be a $k$-embedding into an extension $L/F$.
The hypotheses are finite generation of $K/k$ and

$$
F(j(K))=L,\qquad
\operatorname{trdeg}_F L=\operatorname{trdeg}_k K.
$$

If $L/F$ is of general type, then $K/k$ is of general type.
Both conditions on the embedding are part of v810589 in [P.M32657 30–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L30-L31) ([reading](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L36-L37)).
The proof is not a descent by arbitrary specialization of coefficients.
It descends a finite certificate while retaining the field-generation
and transcendence-degree conditions.
The original assembly is w536210 in [P.M71796 36–66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71796.lean#L36-L66) ([reading](../../Edition/P/AdditionalResults/G/GeneralTypeDescentAlongEmbeddings.lean#L42-L72)).
Its direct helpers include a reduction to a finitely generated
coefficient field, a finite algebraic descent, and a reduction
from finite generation to the purely transcendental case.

The certificate used here is w558391, defined in [P.M69038 10–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L10-L21) ([reading](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L16-L27)).
For a frame $D$ dual to $y=(y_i)_{i\in\kappa}$ and a tuple $x$,
write $`V=\operatorname{span}_F\{x_i\}`$.
For $J:\operatorname{Option}(\kappa)\to\operatorname{Fin}(M)$,
put

```math
B_J=\det(A_J),\qquad B=\operatorname{span}_F\{B_J\},
\qquad
(A_J)_{ab}=
\begin{cases}
x_{J(b)} & a=\mathrm{none},\\ D_i(x_{J(b)}) & a=\mathrm{some}(i).
\end{cases}
```

The none row is the tuple of values; the some rows are derivatives.
The columns are all indexed by $\operatorname{Option}(\kappa)$,
including the distinguished index none.
The certificate has five fields:
the range of $x$ contains one and all $y_i$;
$F(x)=L$;
$\theta\ne0$;
$e>0$;
and the submodule inclusion

$$
F\theta\cdot V^{N+e(|\kappa|+1)+1}
\subseteq B^e V^N.
$$

Here products and powers are those of submodules in the field.
The final $+1$ in the exponent and the factor $|\kappa|+1$
are retained from the source.
The model input w811516 supplies such a certificate from general type,
and w870198 recovers general type from it, together with a further
section-bound conclusion.
Their statements are [P.M69038 46–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L46-L50) ([reading](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L52-L56)).
This passage uses the model and the first conclusion of the converse;
it does not replace either of the published certificate proofs.

### Moving generators and finite-dimensionality into an intermediate field

The first lemmas of [P.M27706 10–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27706.lean#L10-L24) ([reading](../../Edition/P/AdditionalResults/F/FinitelyGeneratedFieldDescent.lean#L16-L30)) allow a field to be considered
as an extension in its own right.
Let $W$ be an intermediate field of $L/F$ and
$x:\iota\to W$ a tuple.
If the image of the tuple generates a field containing $W$ in $L$,
then its internal field of generators in $W$ is top.
Indeed, lift the internal intermediate field $F(x)$ to $L$.
The lift of the generated field is precisely the field generated
by the images of $x$.
Membership of any element of $W$ in that lift is equivalent
to internal membership in $F(x)$.
The assumed inclusion therefore proves internal generation.
This is the lemma w413469, and it keeps track of which field is
the ambient type of the adjoin.

For a finite set $S\subseteq L$, take $W=F(S)$.
Every $s\in S$ has a canonical representative in $W$,
using its membership in the adjoin.
The image of this indexed tuple is exactly $S$.
By w413469 the tuple generates $W$ internally.
Its index set is finite.
Thus the finite-generation theorem for adjoining a finite range
proves finite generation of $W/F$.
This gives w225328, which is used when the field of coefficients
is chosen from a finite set later.

The next lemma v460242 assumes $L/F$ finitely generated
and $s$ a transcendence basis of $L/F$.
Put $U=F(s)$.
By the transcendence-basis property $L/U$ is algebraic.
The essential finite-type property of $L/F$ implies that of $L/U$
by the intermediate-base theorem.
An algebraic field extension of essential finite type is finite.
Hence $L$ is finite-dimensional over $U$.
No restriction on the degree of any individual generator is needed.

The lemma v343061 takes a transcendence basis indexed by the
elements of a finite set $t$.
Reindex it by $\operatorname{Fin}(|t|)$ via the finite-set equivalence.
Write $s$ for the resulting tuple in $L$ and $W=F(s)$.
Lift the coordinates of $s$ to $W$ using their membership
in the generated intermediate field.
The lifted tuple has the original tuple as its image under inclusion.
Its algebraic independence follows by reflecting independence
through that inclusion.
It generates $W$ by w413469, since the images generate $W$.
Finally v460242 gives $[L:W]<\infty$.
The output thus consists of a subfield $W$,
a natural number $n$, an independent tuple indexed by $\operatorname{Fin}(n)$
generating $W/F$, and finite-dimensionality of $L/W$.
The point of keeping the tuple in $W$ is that the pure transcendence
hypotheses later apply to this internal extension, not to all of $L/F$.

Another internalization lemma pull is [P.M27706 25–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27706.lean#L25-L31) ([reading](../../Edition/P/AdditionalResults/F/FinitelyGeneratedFieldDescent.lean#L31-L37)).
Let $x$ and $\theta$ be elements of $W$ as in a certificate,
and suppose a tuple $w$ in $W$ maps to a tuple $w'$ in $L$.
If the following inclusion holds in $L$,

$$
F\theta\cdot
 \operatorname{span}_F(\operatorname{range}(x))^n
 \subseteq
 \operatorname{span}_F(\operatorname{range}(w'))^e
 \operatorname{span}_F(\operatorname{range}(x))^N,
$$

with the elements on the left and the repeated $x$ understood
as their images, it also holds internally in $W$ with $w$.
The proof replaces $w'$ by the composition of $w$ with inclusion,
using pointwise equality of the tuple values.
The inclusion of $W$ into $L$ is an injective linear map.
Mapping spans gives spans of the images of their generators.
Mapping products and powers of submodules gives the products
and powers of their images, since the linear map is induced
by the field homomorphism.
Consequently the image of the desired internal inclusion
is exactly the supplied inclusion in $L$.
Injectivity reflects inclusion of submodules.
This is why the lemma can be used for the determinant span
without comparing dimensions of the spans.

### Finitely many coefficients suffice for a certificate

The coefficient reduction in [P.M27706 44–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27706.lean#L44-L65) ([reading](../../Edition/P/AdditionalResults/F/FinitelyGeneratedFieldDescent.lean#L50-L71)) is expressed
using the atTop filter of finite subsets of $F$, ordered by inclusion.
For $S\subseteq F$ finite let $F_S=k(S)$.
A property holds eventually if it holds for every sufficiently
large finite subset, that is, for every finite superset of some
fixed finite set.
In particular a finite conjunction of eventual properties
holds eventually.
The proofs use this filter to choose a single $S$ that works
for all the data of a certificate.

For any $c\in F$, the field $F_S$ contains $c$ eventually:
every finite set containing the singleton $`\{c\}`$ suffices.
This is w649606 in line 44.
The lemma w473680 extends the assertion to field generation.
If $a\in F(T)$ for a set $T\subseteq L$, then eventually

$$
a\in F_S(T).
$$

For a generator in $T$ there is no coefficient requirement.
For an element of the image of $F$, use the singleton property
to place its coefficient in $F_S$.
For the sum or product of two previously obtained elements,
take the conjunction of the two eventual properties and use
closure of the generated field under the corresponding operation.
For an inverse, one eventual property suffices.
These are all cases of the field-adjoin induction used in the source.
There is no requirement that $T$ itself be finite for this
single-element assertion.

Similarly, if $`a\in\operatorname{span}_F(T)`$,
then eventually $`a\in\operatorname{span}_{F_S}(T)`$.
The span induction has the generator and zero cases,
which are true for all $S$.
The addition case uses the conjunction of the two earlier properties.
For a scalar multiple $ca$, take the eventual membership of $a$
in the smaller span and the eventual membership of $c$ in $F_S$.
Their conjunction permits scalar multiplication in that smaller span.
This proves w481299.
In particular the field-adjoin and span lemmas reduce the coefficients
in different constructions; field inversion is not a span operation.

The finite-inclusion lemma w376445 applies to

```math
F\theta\,\operatorname{span}_F(\operatorname{range}(x))^n
\subseteq
\operatorname{span}_F(\operatorname{range}(w))^e
\operatorname{span}_F(\operatorname{range}(x))^N,
```

with $x$ a finite tuple and $w$ an arbitrary tuple.
It asserts that the same inclusion holds eventually over $F_S$.
First prove by induction on $n$ that the set
$(\operatorname{range}(x))^n$ of products of $n$ elements is finite.
For $n=0$ this set is $`\{1\}`$.
For $n+1$ it is the product of the previous finite set
and the finite range of $x$.
This argument includes the case of an empty tuple.
Using the span-product and span-power equalities, rewrite the left
submodule as the span of the set

```math
\{\theta\}(\operatorname{range}(x))^n.
```

Rewrite the right submodule as the span of
$(\operatorname{range}(w))^e(\operatorname{range}(x))^N$.
The original inclusion says that every generator of the first set
belongs to the second span over $F$.
By w481299 each such generator belongs to the smaller span eventually.
The set of left generators is finite by the preceding induction,
so the eventual membership assertions hold simultaneously.
Passing from generators to their span proves the full inclusion.
Only finiteness of the left generating set is needed at this step.
In particular the proof does not assume that the right span
has some chosen finite basis, or descend every element of an
infinite left span individually.

### Choosing the smaller field while retaining the transcendence degree

The remaining field-generation helpers are in [P.M27706 69–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27706.lean#L69-L88) ([reading](../../Edition/P/AdditionalResults/F/FinitelyGeneratedFieldDescent.lean#L75-L94)).
Suppose $T\subseteq K$ generates $K/k$, and $W$ is an intermediate field
of $L/F$ containing $j(T)$.
The field $W$, restricted to scalars $k$, pulls back under $j$
to a field containing $T$.
As $k(T)=K$, its comap is top.
Thus $W$ contains the whole image $j(K)$.
This is the lemma gen in lines 69–70.

If $F(j(K))=L$ and $K/k$ is finitely generated,
choose a finite generating set $T$ of $K/k$.
Apply gen to $W=F(j(T))$.
It follows that $F(j(T))$ contains $F(j(K))=L$,
so the finite image $j(T)$ generates $L/F$.
This proves w953822.
This direction of finite generation does not require
the equality of transcendence degrees.

The bound w933174 uses the same field-generation condition
without assuming finite generation of $K$.
Since the range of $j$ generates $L$ over $F$,
choose a transcendence basis of $L/F$ contained in that range.
For each basis element choose a preimage in $K$ under $j$.
The image tuple of preimages is the chosen basis.
Restrict its algebraic independence from $F$ to $k$ using the
injection $k\to F$.
Reflection of algebraic independence through $j$ proves independence
of the preimage tuple over $k$.
The cardinality of the chosen basis equals
$\operatorname{trdeg}_F L$, and the cardinality of its independent
preimage is at most $\operatorname{trdeg}_k K$.
Therefore

$$
\operatorname{trdeg}_F L\le\operatorname{trdeg}_k K.
$$

The argument is a cardinal inequality and does not need
to express these transcendence degrees as natural numbers.

The lemma v121055 now takes a transcendence basis $z$ of $K/k$
whose image is algebraically independent over $F$.
For an arbitrary intermediate field $F_0$ of $F/k$,
let $W=F_0(j(K))$ in $L$.
The map $j$ corestricts to an embedding $j_0:K\to W$
over $k$, and its composition with inclusion is $j$.
Because $W$ was defined by the adjoin of the full image,
w413469 gives $F_0(j_0(K))=W$ internally.
By w933174, applied with $j_0$, one has

$$
\operatorname{trdeg}_{F_0} W\le\operatorname{trdeg}_k K.
$$

For the opposite comparison, the image of $j_0(z)$ in $L$
is $j(z)$ and is algebraically independent over $F$.
Restrict scalars from $F$ to $F_0$ and reflect independence
through the inclusion $W\to L$.
Then the tuple $j_0(z)$ is independent over $F_0$.
Its cardinality is $\operatorname{trdeg}_k K$
by the source basis property.
This proves the reverse inequality and hence equality.
The result provides an internal embedding, a generation equality
and the exact transcendence-degree equality for any $F_0$
chosen in this manner.
It does not suppose that $F_0$ is relatively algebraically closed in $F$.

### A single primitive generator for a finite coefficient extension

For use in the finite-extension reduction, [P.M27706 34–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27706.lean#L34-L40) ([reading](../../Edition/P/AdditionalResults/F/FinitelyGeneratedFieldDescent.lean#L40-L46))
gives two elementary facts about coefficient fields.
If $[F:k]$ is finite and $L/F$ is finitely generated,
then $L/k$ is finitely generated by composition of essential finite type.
If $F/k$ is algebraic and a valuation ring $O$ of $L$
contains the image of $k$, it also contains the image of $F$.
For $c\in F$, its image satisfies a monic polynomial
obtained from its integral relation over the field $k$.
The coefficients lift to $O$ because $O$ contains $k$.
Thus the image of $c$ is integral over $O$.
Integral closedness of the valuation ring puts that image in $O$.
The latter proof applies also to the inverse of any nonzero element of $F$.
In particular the valuation has value one on nonzero elements
of the coefficient field $F$.
The source proves the membership statement w700363,
which is used both for the primitive generator and for relative places.

The primitive-generator lemma v418731 in [P.M27706 90–112](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27706.lean#L90-L112) ([reading](../../Edition/P/AdditionalResults/F/FinitelyGeneratedFieldDescent.lean#L96-L118))
assumes $[F:k]<\infty$, characteristic zero,
and a tower with $K$ embedded in $L$ such that $F(K)=L$.
Choose $\alpha$ primitive for $F/k$.
This is possible by separability in characteristic zero.
Set $\theta$ equal to the image of $\alpha$ in $L$.
The generated field $K(\theta)$ contains the image of $K$.
It also contains the image of $F$ because $\alpha$ generates $F/k$:
apply gen to the scalar-tower homomorphism and the singleton
$`\{\alpha\}`$.
More explicitly, field-adjoin induction on $F(K)$
checks the generators from $K$ and the coefficients from $F$;
closure under addition, multiplication and inversion handles
the remaining elements.
Therefore $K(\theta)=L$.

The element $\alpha$ is integral over $k$, so its image is
algebraic over $K$.
Since $\theta$ generates $L/K$, the entire extension is algebraic.
Take

$$
\chi=(\operatorname{minpoly}_k\alpha)
       \text{ with coefficients mapped to }K.
$$

The polynomial is monic and vanishes at $\theta$.
Its coefficients are images of elements of $k$, so for every $O$
containing $k$ they lie in $O$ after mapping to $L$.
The derivative at $\theta$ is the image of
$\operatorname{minpoly}_k(\alpha)'(\alpha)$,
by compatibility of derivative with the coefficient map and evaluation.
This element of $F$ is nonzero because the minimal polynomial
is separable.
Both the element and its inverse belong to $O$ by w700363.
Multiplicativity of the valuation therefore gives value one.
Consequently $\theta,\chi$ satisfy the unit-derivative condition
at every such valuation ring, without testing an auxiliary tuple.
They are chosen once for all of the valuation rings.
The lemma also returns algebraicity of $L/K$, required by
the algebraic descent input.
Notice that $\chi$ need not be the minimal polynomial of $\theta$
over $K$; its monicity and unit derivative are the required data.

### Reducing descent to a purely transcendental coefficient field

The proof fin in [P.M71796 13–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71796.lean#L13-L25) ([reading](../../Edition/P/AdditionalResults/G/GeneralTypeDescentAlongEmbeddings.lean#L19-L31)) assumes finite-dimensionality
of $F/k$, finite generation of $K/k$, the equality $F(K)=L$,
and the equality of relative transcendence degrees.
Given general type of $L/F$, choose a finite transcendence basis $t$
of $K/k$ from finite generation.
The published frame-transfer input v042171, using both conditions
on $F(K)$ and the transcendence degree, makes the image of $t$
a transcendence basis of $L/F$.
Choose a dual frame $D$ over $F$ for that image.
By the forward direction of w710439,
there is a nonzero element $a$ of degree $m>0$ satisfying

$$
v_O(a)\le H_O(t_L)^{-1}v_O(\Delta_D(u))^m
$$

with an integral witness $u$ at every relative discrete place of $L/F$,
where $t_L$ is the image of $t$ in $L$.
The tuple chosen for the height is this image,
not a separate generating tuple of $L$.

Use the primitive-generator lemma to obtain $L/K$ algebraic
and the single $\theta,\chi$ with unit derivative at every ring over $k$.
Apply the algebraic descent theorem w164138 with frame $D$
restricted to $k$, whose basis is $t_L$.
Since $L/K$ is algebraic, the image of $t$ is a basis also over $k$.
Duality remains true under restriction, as the derivative values
on its coordinates do not change.
Finite generation of $L/k$ follows from that of $L/F$ by w844369.
Thus the restricted frame satisfies its required frame predicate.
For the tuple $x$ in the descent theorem take $t$ in $K$,
and for its $`m`$ auxiliary chart tuples take the empty tuple
at every index.
For each chart the same generator and polynomial work:
there are no coordinate-integrality tests in the empty tuple,
and the primitive-generator lemma works over $k$.
The height of an empty tuple equals one, so the product
of the $`m`$ auxiliary height factors is one.
Every relative discrete valuation ring over $k$ contains $F$
by w700363.
The weighted bound above therefore supplies exactly the
remaining hypothesis of w164138.
The conclusion is general type of $K/k$.
The empty tuple and the constant product of heights are why
the finite coefficient-field reduction can invoke the more general
chart-dependent algebraic descent theorem without constructing charts.

Next w103669 in [P.M71796 27–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71796.lean#L27-L34) ([reading](../../Edition/P/AdditionalResults/G/GeneralTypeDescentAlongEmbeddings.lean#L33-L40)) assumes $F/k$ merely finitely generated.
Choose a finite transcendence basis of $F/k$.
The lemma v343061 supplies an intermediate field $F_1\subseteq F$
generated by an independent finite tuple $s$ over $k$,
with $F/F_1$ finite.
Choose also a finite transcendence basis of $K/k$.
The given embedding and equality of transcendence degrees
make its image a basis of $L/F$.
Apply v121055 to $F_1$ to obtain
$W=F_1(j(K))$ and $j_0:K\to W$.
The resulting internal generation and degree equalities are

$$
F_1(j_0(K))=W,\qquad
\operatorname{trdeg}_{F_1}W=\operatorname{trdeg}_kK.
$$

Since the image of $j(K)$ lies in $W$, and $F(j(K))=L$,
the field generated over $F$ by the image of $W$ in $L$ is $L$.
Also
$`\operatorname{trdeg}_F L=\operatorname{trdeg}_{F_1}W`$
by the two degree equalities.
The extension $W/F_1$ is finitely generated by w953822
and the given finite generation of $K/k$.
Apply fin to $F/F_1$ and the tower through $W$:
it yields general type of $W/F_1$.
Now apply the published pure transcendental descent w969590 to
$j_0$, using the independence of $s$ and generation $k(s)=F_1$.
Its conclusion is general type of $K/k$.
The two descent steps use distinct hypotheses, finite algebraic
extension in the first and pure transcendence in the second;
they do not assume $F/k$ itself has either special form.

### Completing descent for an arbitrary coefficient field

Return to w536210 in [P.M71796 36–66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71796.lean#L36-L66) ([reading](../../Edition/P/AdditionalResults/G/GeneralTypeDescentAlongEmbeddings.lean#L42-L72)).
Take $k,F,L,K,j$ with the hypotheses stated at the start of the passage.
Choose a finite basis $u$ of $K/k$ and transport it to a basis
$j(u)$ of $L/F$ using v042171.
Choose the dual derivations $D$ over $F$ for that basis.
By the model theorem w811516, general type of $L/F$ supplies
a certificate $(M,x,\theta,e,N)$ in this frame.

Take a finite field-generating set $T$ of $K/k$.
The field $F(j(K))$ is $L$, so the eventual field-adjoin lemma
w473680 applies to every $x_i$ and to $\theta$.
It puts those elements in $F_S(j(K))$ eventually.
The certificate says $F(x)=L$, so for each $t\in T$ the same lemma,
this time with generating set $\operatorname{range}(x)$,
puts $j(t)$ in $F_S(x)$ eventually.
The finite-inclusion lemma w376445 applies to the certificate,
with the right determinant tuple computed using $D$ in $L$.
Thus the certificate's submodule inclusion holds over $F_S$ eventually.
Use a finite conjunction over the $M$ coordinates,
the singleton $\theta$, the finite set $T$, and this inclusion.
Choose one finite $S\subseteq F$ at which all those assertions hold.
This is the conjunction-and-existence step of lines 45–46.
In particular the determinant span is descended along with the
generators, not recomputed after choosing a smaller field
without any comparison to the original certificate.

Write $F_0=k(S)$ and take $W=F_0(j(K))$ as in v121055,
with embedding $j_0$ and inclusion $W\to L$.
The finite generation of $F_0/k$ is w225328.
The certificate coordinates and $\theta$ have representatives in $W$
because of their eventual field-adjoin memberships.
Lift them there by the subtype constructor.
The field $W/F_0$ is finitely generated by w953822,
and $j_0(u)$ is a transcendence basis over $F_0$ by v042171,
using the generation and degree conclusions of v121055.
Choose the dual derivation frame $D_0$ in $W$.
The original frame on $L$, restricted to $F_0$,
is dual to the images of the same basis.
These images agree with $j(u)$ by the defining equality of $j_0$.

The dual-frame restriction identity v163401 of P.M50603
now gives for every $b\in W$,

$$
D_a(b\text{ in }L)=(D_{0,a}b)\text{ in }L.
$$

In this application $L/W$ need not be algebraic;
the identity uses algebraicity of $W$ over its own
transcendence-basis field and the prescribed duality on the image basis.
Consequently it identifies every derivative value of a certificate
coordinate, and not merely the derivative values of $u$.
For each $J$ the determinant made with $D_0$ maps to that made with $D$.
To check this, commute the field inclusion with the determinant
and compare entries of the matrices.
For the row none both entries are the same coordinate value.
For a row some $a$ the equality is the derivation identity.
The source explicitly splits on these two kinds of rows
in lines 61–66.
Thus the original determinant tuple over $L$ is the image
of the new determinant tuple over $W$.

Check the five fields of the internal certificate in order.
For the first, any element of $`\{1\}\cup\operatorname{range}(j_0(u))`$
maps into $`\{1\}\cup\operatorname{range}(j(u))`$.
The original certificate makes its image an $x_i$.
Injectivity of the inclusion gives the required equality in $W$.
This is the membership proof in lines 59–60.
For field generation, the choice of $S$ puts the image of every
$t\in T$ in $F_0(x)$ inside $L$.
By gen that field contains the entire image $j(K)$.
It therefore contains $W=F_0(j(K))$.
The helper w413469 gives internal generation by the lifted $x$.
For nonvanishing, if the lifted $\theta$ were zero,
its image would be zero contrary to the original certificate.
The positive integer $e$ is unchanged.
For the final submodule inclusion apply pull to the eventual inclusion
chosen over $F_0$, using the determinant-tuple compatibility
proved above.
It gives exactly the certificate with the same $N$ and $e$
and the same exponents over $W$.

The certificate converse w870198 supplies general type of $W/F_0$.
Only its first conclusion is used here.
All the hypotheses for w103669 are now present:
$F_0/k$ is finitely generated,
$K/k$ is finitely generated,
the embedding $j_0$ has both generation and degree properties,
and its target $W/F_0$ is of general type.
That theorem gives general type of $K/k$.
This proves w141199, the implication collecting the six inputs
for w825979 in [P.M69038 50–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L50-L50) ([reading](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L56-L56)).
The original top-level package applies the certificate construction,
certificate converse, frame theorem, witness criterion, algebraic
descent and purely transcendental descent in exactly that order
at [P.M30292 line 81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L81).
This is an ordinary coefficient-field reduction;
it has not asserted that all choices of coefficients preserve general type.

## Reducing the tower theorem to the relatively algebraically closed case over a finite type base

The companion statement w444992 in [P.M91941 17–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91941.lean#L17-L17) ([reading](../../Edition/P/AdditionalResults/G/GeneralTypeAndUniformPointBounds.lean#L23-L23)) asserts
transitivity of general type in a characteristic-zero tower:
if $\Omega/k$ and $R/\Omega$ are of general type, then so is $R/k$.
The assembly v878926 in [P.M08753 8–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08753.lean#L8-L18) ([reading](../../Edition/P/AdditionalResults/C/CombinedPoleBoundAssembly.lean#L14-L24)) separates the algebraic
reductions from the argument for a relatively algebraically closed
coefficient field.
It uses the descent just proved and its ascent companion,
as well as the two published inputs for the finite-type base
and the final transitivity criterion.
The proof of this reduction is deliberately stated for an abstract
property $P$ in P.M84149; it does not use the specific local
valuation inequalities inside the reduction.

### Finite coefficient sets for polynomial algebra and algebraicity

The descent helpers in [P.M84149 10–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L10-L25) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L16-L31)) distinguish algebraicity
from finite generation.
If an intermediate field $B$ of $L/F$ equals top, then every element
of $L$ is algebraic over $B$: it is the image of an element of $B$.
If a set $S$ is finite, the extension $F(S)/F$ is finitely generated.
These are w735673 and w726947, used repeatedly to check
the generation and algebraicity hypotheses of ascent and descent.

The basis-reflection lemma w533037 concerns a $k$-embedding
$f:K\to L$ and a tuple $y$ in $K$.
Assume $f(y)$ algebraically independent over $k$ and every $f(a)$,
for $a\in K$, algebraic over the polynomial algebra $k[f(y)]$.
Independence reflects through $f$.
The map of the polynomial algebra $k[y]$ under $f$
equals the polynomial algebra $k[f(y)]$ by the adjoin-image theorem.
Corestrict $f$ to a ring homomorphism between those two algebras.
It is surjective: an element of the image algebra has a preimage
by the algebra-image equality.
The ambient map on fields is injective.
The reflection theorem for algebraicity along such maps transfers
the polynomial relations of $f(a)$ to those of $a$ over $k[y]$.
Thus every $a$ is algebraic over that algebra.
The basis criterion combines this with independence of $y$.
The resulting statement is that $y$ is a transcendence basis of $K/k$,
without needing the image of $K$ to be all of $L$.

For a set $S\subseteq L$ over a field $F$, the lemma v010477 in
[P.M84149 56–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L56-L68) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L62-L74)) gives finite coefficient support for a single
element $c\in F[S]$.
There exists a finite set $s\subseteq F$ such that any subring $T$ of $L$
which contains the image of $s$ and contains $S$ also contains $c$.
Use induction on membership in the algebra adjoin.
For an element of $S$ choose the empty coefficient set.
For a scalar $a$ choose the singleton $`\{a\}`$.
For a sum of two elements, choose the union of their coefficient sets.
It is finite and its containment in $T$ gives both earlier memberships;
closure of $T$ under addition finishes the case.
For a product use the same union construction and closure under multiplication.
These are the algebra-adjoin cases; an inverse case is not required.
In particular $T$ need not contain all of the field $F$,
nor does it need to be closed under inversion.

The algebraicity version w797561 in [P.M84149 70–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L70-L85) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L76-L91))
assumes $x$ algebraic over $F[S]$.
Take a nonzero polynomial $p$ with coefficients in this algebra
and with $x$ as a root.
For each coefficient of $p$, the preceding lemma supplies
a finite set of scalars from $F$.
Take the union of those finite sets over the finite support of $p$.
Only indices in the support contribute to this union.
If the subring $T$ contains the selected scalars and $S$,
every coefficient in the support maps to an element of $T$.
A coefficient outside the support is zero and also lifts to $T$.
Therefore the coefficient-lifting criterion for polynomials
supplies a polynomial $q$ over $T$ whose image in $L[X]$
equals the image of $p$.
The polynomial $q$ is nonzero: if it were zero,
the image of $p$ would be zero, contradicting injectivity
of the inclusion of its coefficient algebra into $L$.
Evaluation at $x$ agrees with evaluation of $p$ after the two
coefficient maps, so $q(x)=0$.
Thus $x$ is algebraic over $T$.
This is an assertion about a polynomial relation, not a monic relation;
the proof does not claim integrality over $T$.

### Simultaneously descending a finite family with the same transcendence degree

The lemma v467982 in [P.M84149 87–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L87-L106) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L93-L112)) assumes $L/F$ finitely generated
and a finite set $A\subseteq L$ that must be included in the generators.
It produces finite sets $s\subseteq F$, $g\subseteq L$
such that $A\subseteq g$ and $F(g)=L$.
Moreover for every field $k$ in a compatible tower $k\subseteq F\subseteq L$
whose image in $F$ contains $s$, it ensures

$$
\operatorname{trdeg}_k k(g)=\operatorname{trdeg}_F L.
$$

The condition is on the finite coefficient set $s$,
not on all coefficients of every element of $L$.

Choose a finite field-generating set $G$ of $L/F$.
Choose a transcendence basis indexed by a subset $t\subseteq G$,
using algebraicity over the generated field and the subset-basis theorem.
Every element of $L$ is algebraic over the polynomial algebra $F[t]$
by the basis property.
Apply w797561 with $S=t$ to each element of $G\cup A$.
For every such element $x$ obtain a finite coefficient set $s_x$.
Take $g=G\cup A$ and $s=\bigcup_{x\in g}s_x$.
Both sets are finite.
The set $g$ contains the prescribed $A$ and generates $L/F$
because it contains $G$.

Fix a compatible smaller field $k$ containing the selected coefficients.
Consider the polynomial algebra $k[t]$ inside $L$.
For each $x\in g$, it contains the image of $s_x$:
an element of $s_x$ belongs to $s$, hence comes from $k$,
and its image under the tower map belongs to $k[t]$.
It also contains $t$.
Thus w797561 puts each $x$ algebraic over $k[t]$.
The generated field $k(g)$ is therefore contained in the relative
algebraic closure of $k(t)$ in $L$.
The tuple $t$ lies in $k(g)$ because $t\subseteq G\subseteq g$.
Its image in $L$ is independent over $F$,
so it is independent over $k$ by restriction of scalars.
Reflecting independence through the inclusion of $k(g)$
gives independence of the internal tuple.
Every internal element of $k(g)$ is algebraic over $k[t]$ in $L$
by the relative algebraic-closure inclusion and the equivalence
of algebraicity over the polynomial algebra and its generated field.
The basis-reflection lemma w533037 then makes the internal tuple
a transcendence basis of $k(g)/k$.
Since the very same index type is a basis of $L/F$,
their transcendence degrees agree.
This proves the required equality for each compatible smaller $k$.
It neither requires $k$ to be relatively algebraically closed in $F$
nor changes the finite generating set when $k$ is chosen.

### Abstract properties stable under extension and descent

The auxiliary generation lemmas of [P.M84149 110–134](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L110-L134) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L116-L140))
are used to control the composita in the tower reduction.
Finite generation composes along a tower by the essential finite-type
composition theorem (w069797).
If a field $B\subseteq L$ over $k$ contains the images of a generating
set $\omega$ of $F/k$ and a generating set $\rho$ of $L/F$,
then $B=L$.
Indeed its comap to $F$ contains $\omega$, hence all of $F$.
Equip $B$ with the resulting intermediate-field structure over $F$.
Since it also contains $\rho$, it contains $F(\rho)=L$.
This proves w072668.
The two generation steps cannot in general be replaced by
generation by the fibre tuple alone.

The lemma w823946 takes an embedding $f:K\to L$ over $k$
with $K/k$ finitely generated and corestricts it to $F(f(K))$.
Its image generates this field internally over $F$.
This follows by lifting the adjoin to the ambient field and
using injectivity of the lift map on intermediate fields.
Choose a finite generating set $G$ for $K/k$.
The comap of $F(f(G))$ contains $G$, so contains $K$.
Therefore $F(f(K))=F(f(G))$ by the two adjoin inclusions,
and the latter is generated by a finite set.
The conclusion includes finite generation of the internal field
over $F$ and pointwise equality of the corestricted map with $f$
after inclusion.
This auxiliary result is used without a transcendence-degree equality.

The structure w976848 in [P.M84149 140–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L140-L147) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L146-L153)) collects three assumptions
about a property $P(k,K)$ of field extensions:
$P$ implies finite generation;
it ascends along embeddings when the target is finitely generated
and algebraic over the compositum;
it descends when the source is finitely generated, the compositum
is the entire target, and the relative transcendence degrees agree.
The last two assumptions are quantified over characteristic-zero
starting fields and compatible towers.
The abstract transitivity statement w691908 in lines 149–150
says that $P(k,\Omega)$ and $P(\Omega,R)$ imply $P(k,R)$.
The next three reductions establish that statement from more
restricted versions, independently of the definition of $P$.

First w204339 in [P.M84149 154–170](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L154-L170) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L160-L176)) assumes a proof of transitivity
for every tower over a fixed $k$ in which the intermediate coefficient
field is relatively algebraically closed in the top field.
Given $P(k,\Omega)$ and $P(\Omega,R)$, take
$C$ to be the relative algebraic closure of $\Omega$ in $R$.
It is a finite extension of $\Omega$, by the finite algebraic-closure
lemma w440264 (P.M84149 28–54), applied to finite generation of $R/\Omega$.
This lemma is the same published input used in the Taylor-order
dimension argument; its proof is not repeated here.
The relative algebraic closure of $C$ in $R$ is $C$ itself.
Thus any element of $R$ algebraic over $C$ lies in the image of $C$.

The ascent property transports $P(k,\Omega)$ to $P(k,C)$:
finite generation follows by composition with the finite extension
$C/\Omega$ and algebraicity holds over the generated image of $\Omega$.
More explicitly the embedding of $\Omega$ in $C$ is corestricted
to the intermediate field generated by its image over $k$,
and the polynomial relations for $C/\Omega$ transport along
that coefficient map.
The ascent property also transports $P(\Omega,R)$ to $P(C,R)$
via the identity embedding of $R$.
Finite generation over $C$ follows from finite generation over $\Omega$;
the compositum of $C$ and the identity image of $R$ is all of $R$,
so the algebraicity assumption is automatic.
Apply the assumed transitivity for the relatively algebraically closed
intermediate field $C$.
It gives $P(k,R)$.
In particular the reduction does not need a descent from $C$ back to $\Omega$
at the final step, since the bottom field remains $k$.

### Reducing transitivity to finitely generated coefficient fields

The theorem w789401 in [P.M84149 172–187](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L172-L187) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L178-L193)) assumes transitivity over
every finitely generated extension of a fixed field $Q$.
It proves transitivity over a characteristic-zero field $k$
equipped with an algebra structure over $Q$.
Let $P(k,\Omega)$ and $P(\Omega,R)$ be given.
Apply v467982 first to the finitely generated extension $R/\Omega$,
with the prescribed extra set empty.
Obtain finite coefficients $s'\subseteq\Omega$
and finite generators $\rho\subseteq R$ such that $\Omega(\rho)=R$
and the degree equality holds for every smaller base containing $s'$.
Apply v467982 again to $\Omega/k$,
now with the prescribed extra set $s'$.
Obtain finite coefficients $s\subseteq k$ and generators
$\omega\subseteq\Omega$ containing $s'$.
Then $k(\omega)=\Omega$,
and the second degree equality holds over any smaller field
containing the image of $s$.

Set $k_0=Q(s)$ inside $k$,
$\Omega_0=k_0(\omega)$ inside $\Omega$,
and $R_0=\Omega_0(\rho)$ inside $R$.
The base $k_0/Q$ is finitely generated since $s$ is finite.
The two smaller extensions $\Omega_0/k_0$ and $R_0/\Omega_0$
are finitely generated for the same reason.
The coefficients $s$ are contained in $k_0$ by its construction.
The coefficients $s'$ are contained in $\Omega_0$ because $s'\subseteq\omega$.
Thus the two degree equalities supplied by v467982 give

```math
\operatorname{trdeg}_{k_0}\Omega_0=\operatorname{trdeg}_k\Omega,
\qquad
\operatorname{trdeg}_{\Omega_0}R_0=\operatorname{trdeg}_\Omega R.
```

Also $k(\Omega_0)=\Omega$ because $\omega$ generates over $k$,
and $\Omega(R_0)=R$ because $\rho$ generates over $\Omega$.
The descent property applies to each inclusion:
from $P(k,\Omega)$ obtain $P(k_0,\Omega_0)$,
and from $P(\Omega,R)$ obtain $P(\Omega_0,R_0)$.
Invoke the assumed transitivity over $k_0$, which is of finite type over $Q$,
to obtain $P(k_0,R_0)$.
The goal is $P(k,R)$.
The ascent property applies to the inclusion $R_0\to R$
with new base $k$.
The target extension $R/k$ is finitely generated by composition.
The image of $R_0$ contains both the image of $\omega$
and the elements of $\rho$ because $\Omega_0$ is its coefficient field.
Consequently $k(R_0)=R$ by the two-stage generator lemma w072668.
Algebraicity over this compositum follows from the equality.
Ascent gives the goal.
It is essential that the two finite coefficient reductions are
performed in this order, since the smaller intermediate field
must contain the selected coefficients of the upper extension.

### Transporting the tower property through algebraic extensions

The next theorem w457537 in [P.M84149 189–217](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L189-L217) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L195-L223))
has a compatible system of fields $k,F,\Omega,R,E$.
In addition to the tower $k\subseteq\Omega\subseteq R$,
the fields $F$ and $R$ both map into $E$ with compatible scalar towers.
The extension $F/k$ is algebraic and $E/R$ is algebraic.
Assume transitivity over $F$ and suppose the two original properties
$P(k,\Omega)$ and $P(\Omega,R)$ hold.
The aim is transitivity for this original tower over $k$.

Use w823946 on the map of $\Omega$ into $E$,
with coefficient field $F$.
It gives $\Omega'=F(\Omega)$ inside $E$,
an embedding $i:\Omega\to\Omega'$ over $k$,
the equality of the compositum over $F$ with $\Omega'$ internally,
and finite generation of $\Omega'/F$.
By ascent, $P(F,\Omega')$ holds.
The pointwise compatibility of $i$ with the map to $E$
supplies the scalar tower $\Omega\subseteq\Omega'\subseteq E$,
using $i$ as its field map.
Use w823946 a second time on the embedding of $R$ into $E$
over $\Omega$, with new coefficient field $\Omega'$.
The resulting field is $R'=\Omega'(R)$,
with an $\Omega$-embedding $j:R\to R'$.
Its finite generation over $\Omega'$ and the internal generation
equality permit ascent of $P(\Omega,R)$ to $P(\Omega',R')$.
Transitivity over $F$ now gives $P(F,R')$.

To use descent back to $R/k$, first equip $R'$ with the
$k$-algebra structure induced by $k\to F\to R'$.
The map $j$, originally an $\Omega$-embedding,
is a $k$-embedding for this structure:
after mapping into $E$ its scalar compatibility is the
compatibility of the original scalar towers.
Thus injectivity of inclusion into $E$ proves the required
equality already in $R'$.
Call this $k$-embedding $j'$.

Choose a transcendence basis $y$ of $R/k$.
As $E/R$ is algebraic its image in $E$ is a transcendence basis
over $k$.
Since $F/k$ is algebraic, the algebraic-base invariance of
transcendence bases makes that same image a basis over $F$.
The tuple $j'(y)$ in $R'$ has this image under inclusion into $E$.
By w533037 its basis property reflects to $R'/F$:
independence and algebraicity over the image polynomial algebra
are provided by the basis in $E$.
It follows that

$$
\operatorname{trdeg}_F R'=\operatorname{trdeg}_k R.
$$

The image of $R$ under $j'$ generates $R'$ over $F$.
To prove it, use the generation of $\Omega'$ by the image of $\Omega$
over $F$, and the generation of $R'$ by the image of $R$ over $\Omega'$.
The image of each $\Omega$ element in $R'$ is also the image
of its image in $R$ under $j'$:
both agree after mapping into $E$ by the scalar-tower identities.
Hence the field generated by $j'(R)$ over $F$ contains the
necessary coefficient generators as well as the fibre generators.
The two-stage generation lemma w072668 proves the equality.
The finite generation of $R/k$ follows by composition of
the two original finite-generation properties.
The abstract descent hypothesis with $j'$ and the two conditions
just verified gives $P(k,R)$ from $P(F,R')$.
The proof uses the algebraicity of both auxiliary extensions
to transfer the basis, not an equality of total degrees
asserted independently of those hypotheses.

### Choosing an algebraically closed auxiliary base and applying the reduction

Finally w077243 in [P.M84149 219–227](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84149.lean#L219-L227) ([reading](../../Edition/P/AdditionalResults/T/TowerTransitivityReduction.lean#L225-L233)) assumes transitivity
over every finitely generated extension of $\overline{\mathbb Q}$.
For a characteristic-zero tower $k\subseteq\Omega\subseteq R$,
choose $E=\overline R$ and let $F$ be the relative algebraic closure
of $k$ in $E$.
The field $F$ is algebraic over $k$ by its definition
and algebraically closed because $E$ is algebraically closed.
Characteristic zero passes from $k$ to $F$.
The field $\overline{\mathbb Q}$ embeds in $F$ over $\mathbb Q$
by the algebraically closed field lifting theorem.
Use this embedding as the coefficient structure on $F$.
The finite-generation reduction w789401 with $Q=\overline{\mathbb Q}$
gives transitivity over $F$ from the assumed finite-type case.
Since $E/R$ is algebraic as well, w457537 transports this
transitivity to the original tower over $k$.
No finite generation of the original coefficient field $k$
over $\mathbb Q$ is required.
The two auxiliary extensions are chosen for the reduction,
rather than assuming that the original fields contain
an algebraic closure of $\mathbb Q$.

The original assembly v878926 in [P.M08753 8–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08753.lean#L8-L18) ([reading](../../Edition/P/AdditionalResults/C/CombinedPoleBoundAssembly.lean#L14-L24))
instantiates $P$ with the general-type predicate w909576.
Its finite-generation clause is the first projection of that predicate.
The ascent and descent properties are exactly w456900 and w825979.
Together they supply the structure w976848.
Apply w077243 to reduce the goal to a base $F$ of finite type
over $\overline{\mathbb Q}$.
Such a field has characteristic zero by injectivity of its
coefficient map.
Apply w204339 over $F$ to reduce to towers
$F\subseteq\Omega\subseteq R$ with $\Omega$ relatively algebraically
closed in $R$.

Unpack the general-type hypothesis of $\Omega/F$
to get finite generation and a transcendence basis $t$ with
finite index $\operatorname{Fin}(n)$.
Unpack the general-type hypothesis of $R/\Omega$
to get finite generation, a basis $y$ with index $\operatorname{Fin}(n')$
and its dual frame $D$.
The matrix-equals-identity clause of that definition
becomes pointwise duality by evaluating its entries.
Thus it supplies the precise frame predicate on $R/\Omega$.
The finite-type base input in w322361 provides v959244 for $F$.
Apply the remaining transitivity criterion w066221 ([P.M69038 80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L80), [reading line 86](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L86))
with that input, the two basis data, the dual frame,
the relative algebraic-closedness property, and both original
general-type hypotheses.
This gives general type of $R/F$ and closes the relatively
algebraically closed case.
The abstract reductions then yield w444992 for every
characteristic-zero base.
The implication w322361 is stated in [P.M69038 81–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L81-L81) ([reading](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L87-L87));
the source applies it in the top-level theorem at
[P.M30292 84 and 105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L84-L105).
The published transitivity criterion is a separate mathematical input,
not a consequence of the abstract ascent/descent reductions alone.

## Transporting adapted valuations and evaluating a tensor expression on the diagonal

The finite-type tower criterion w066221 uses a local statement w534052 about the diagonal of a family of independent copies.
Its first assertion is an integrality implication for a finite sum of products.
Its second assertion controls the dual derivations when a distinguished coordinate is a uniformizer.
The proof of these assertions in P.M85421 uses P.M05169.
The latter first develops valuation transport for an adapted tuple, then proves an integrality criterion that allows simultaneous specialization of the copies.
These steps do not assert that the field of independent copies admits a field homomorphism to the original field identifying the copies.
The diagonal evaluation is instead made on a tensor-product algebra.

### Two integrality preliminaries

Let $V$ be a valuation subring of $L$ and $f:R\to L$ a field homomorphism.
The valuation of $V$ restricted along $f$ need not have the same value-group type as the valuation attached to $f^{-1}(V)$.
The lemma v387518 asserts equivalence of these two valuations.
The equivalence is proved by comparing the inequalities with one:

$$
v_{f^{-1}(V)}(a)\le1\quad\Longleftrightarrow\quad
f(a)\in V\quad\Longleftrightarrow\quad v_V(f(a))\le1.
$$

This is the equivalence criterion for valuations used in the source.
Consequently the later arguments can transport equalities and strict inequalities with one between the two rings.
They do not identify the value groups literally.

The lemma int uses the integral closedness of valuation rings.
Let $A$ be a commutative ring, $f:A\to L$ a ring homomorphism, and assume its entire image is contained in $V$.
If $z\in L$ is integral with respect to $f$, choose a monic polynomial over $A$ witnessing this fact.
The image condition factors $f$ through the valuation ring, so the polynomial can be mapped to a monic polynomial with coefficients in $V$.
Its evaluation at $z$ is still zero, by compatibility of polynomial evaluation with coefficient maps.
Thus $z$ is integral over $V$.
Since $V$ is integrally closed in its fraction field $L$, $z$ is the image of an element of $V$.
This proves $z\in V$.
The condition that the *whole* coefficient ring maps into $V$ is used here.

See [P.M05169 9–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L9-L14) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L15-L20).

The next lemma w857491 turns a bound on small values of the coefficient field into a bound on the value of a fixed algebraic element.
Let $h\in R$ be nonzero and algebraic over a field $F$.
The conclusion is that there exists a natural number $d$ with the following property.
For every valuation subring $V$ of $R$ and value $\gamma$, assume

$$
v_V(c)<1\ \Longrightarrow\ v_V(c)\le\gamma
\qquad(c\in F),
$$

where the inclusion $F\to R$ is understood.
If $v_V(h)<1$, then

$$
v_V(h)^d\le\gamma.
$$

The exponent is chosen independently of the valuation and of $\gamma$.

Choose a nonzero polynomial $p$ over $F$ with $p(h)=0$ and set $d=\deg p$.
Write $\eta=v_V(h)$.
The nonzero element $h$ has $\eta>0$, and the premise gives $\eta<1$.
Suppose, towards a contradiction, that $\eta^d\not\le\gamma$.
For any two distinct indices $i<j$ with $j$ in the support of $p$, consider the terms $p_i h^i$ and $p_j h^j$.
If their values were equal, cancellation of the nonzero factors would give

$$
v_V(p_i/p_j)=\eta^{j-i}.
$$

The value on the right is strictly less than one since $j-i>0$.
Therefore it is at most $\gamma$ by the coefficient-field assumption.
Also $j-i\le j\le d$, so $\eta^d\le\eta^{j-i}$.
This contradicts the supposed failure of the bound.
In particular, the values of distinct nonzero support terms are pairwise distinct.

The support of $p$ is nonempty because $p$ is nonzero.
Choose an index at which the value of a support term is maximal.
The preceding inequality makes that maximum unique.
The nonarchimedean valuation identity for a sum with a unique largest-valued term then gives

$$
v_V\left(\sum_{j\in\operatorname{supp}p}p_jh^j\right)
=v_V(p_{j_0}h^{j_0}).
$$

The sum is zero, whereas its selected term has nonzero value since both factors are nonzero.
This contradiction proves the desired bound.
The proof uses no fixed choice of a uniformizer in $V$.
The exponent is the degree of the chosen annihilating polynomial for $h$, not the degree of a valuation-dependent relation.

See [P.M05169 15–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L15-L30) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L21-L36).

### Removing a power of a prime from an integrality witness

The lemma w225675 is a separate algebraic argument.
Let $A$ be an integrally closed domain embedded in a field $L$, and let $\pi$ be a prime element of $A$.
Suppose that $\pi^r z$ is integral over $A$.
Assume also that $z$ lies in every valuation ring $V$ of $L$ satisfying both

$$
v_V(a)=1\quad\text{if }\pi\nmid a,\qquad
v_V(\pi)<1.
$$

Here and below values on $A$ are taken after its given map to $L$.
The claim is integrality of $z$ itself over $A$.

The source localizes $A$ at the prime ideal $(\pi)$.
Call this localization $A_{(\pi)}$.
The prime element is nonzero and the original algebra map is injective.
Thus every element of the complement of $(\pi)$ maps to a nonzero element of the field $L$.
The localization map to $L$ exists and is compatible with the map from $A$.
The source first proves that $z$ is integral over $A_{(\pi)}$.
Assume this is false.
The integral closure of $A_{(\pi)}$ inside $L$ is an integrally closed subring of $L$.
The valuation separation theorem supplies a valuation subring $V$ containing this integral closure but not $z$.
In particular it contains the images of both $A_{(\pi)}$ and $A$.
Since $\pi\in A$, its value is at most one.

There are two cases for this value.
If it equals one, apply the lemma int to the element $\pi^r z$.
It belongs to $V$ since it is integral over $A$.
Its value is $v_V(\pi)^r v_V(z)=v_V(z)$.
Hence $z$ itself belongs to $V$, a contradiction.
If instead the value of $\pi$ is strictly less than one, consider any $a\in A$ not divisible by $\pi$.
It is a unit of the localization.
Its image in $V$ is a unit since both the element and its inverse come from the localization.
Consequently its value is one.
The assumed valuation test for $z$ applies to this $V$.
It again gives $z\in V$, a contradiction.
Thus $z$ is integral over $A_{(\pi)}$.

The localization integrality theorem now gives an element $s$ in the complement of $(\pi)$ for which $sz$ is integral over $A$.
The proof has produced two integral multiples:

$$
\pi^r z,\qquad sz,\quad \pi\nmid s.
$$

The source does not assume that the two multipliers generate the unit ideal of $A$.
The remaining step uses the coefficients of the minimal polynomial and primality rather than a Bézout identity.

See [P.M05169 31–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L31-L48) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L37-L54).

Write $Q(A)$ for the fraction field of $A$.
The embedding of $A$ in $L$ extends to an algebra structure over $Q(A)$.
Since $\pi^r$ is nonzero, the given integrality of $\pi^rz$ implies that $z$ is integral over $Q(A)$.
Indeed one can multiply by the inverse of $\pi^r$ in that field.
Let $P$ be the monic minimal polynomial of $z$ over $Q(A)$.

For any nonzero $a\in A$ for which $az$ is integral over $A$, use the coefficient relation for scaling the roots of the minimal polynomial.
The source combines it with the fact that $A$ is integrally closed.
If $l$ is a coefficient index and $m=\deg P-l$ (with natural-number subtraction), it produces $b\in A$ such that

$$
b=P_l a^m
$$

in the fraction field.
Here $b$ is taken to be the $l$-th coefficient of the minimal polynomial of $az$ over $A$.
Apply this relation with $a=\pi^r$ and with $a=s$.
For each $l$ it yields $b,b'\in A$ with

$$
b=P_l\pi^{rm},\qquad b'=P_l s^{m'}
$$

in the fraction field (the proof only needs the stated coefficient exponents).
Eliminating $P_l$ gives an equality in $A$ by injectivity of the fraction-field map:

$$
bs^{m'}=b'\pi^{rm}.
$$

Since $\pi$ is prime and $\pi\nmid s$, it does not divide $s^{m'}$.
The prime-power divisibility lemma therefore gives $\pi^{rm}\mid b$.
Write $b=\pi^{rm}c$ with $c\in A$.
Cancellation in the fraction field, justified by $\pi\ne0$, now gives $P_l=c$.
Thus every coefficient of $P$ lifts to $A$.

The coefficient-lifting result for polynomials produces a monic polynomial over $A$ whose image is $P$.
Evaluation at $z$ vanishes because $P(z)=0$.
This is exactly an integrality witness for $z$ over $A$.
Notice the roles of the assumptions: the integrally closed domain permits descent of the minimal-polynomial coefficients, while the prime element permits cancellation of its powers from the second multiple.
No factorial or uniform exponent is chosen in this argument.

See [P.M05169 49–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L49-L65) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L55-L71).

### The adapted-coordinate predicate for polynomial evaluations

Now fix a field extension $R/k$, a tuple $u:\sigma\to R$ and a distinguished index $o$.
For a valuation subring $V$ of $R$, the predicate w950745 is

$$
v_V(u_o)<1,\qquad
v_V(Q(u))=1\quad\text{if }X_o\nmid Q,
$$

for multivariate polynomials $Q$ over $k$.
This form of the adaptedness condition differs slightly from the one stated using polynomials whose variable sets avoid $o$.
The source establishes the implication from the latter condition to w950745.

The lemma v253188 first observes that if a polynomial $P$ is nonzero and $o$ is not among its variables, then $X_o$ does not divide $P$.
If $P=X_oQ$, nonvanishing of $P$ implies nonvanishing of $Q$.
A nonzero coefficient of $Q$ gives a nonzero coefficient of $X_oQ$ with positive exponent of the distinguished variable.
Thus $o$ occurs in the variable set of $P$, contrary to the premise.
This uses support of a polynomial, not just the appearance of the variable in a chosen expression.

Suppose $v_V(u_o)<1$ and every nonzero polynomial avoiding $o$ evaluates with value one.
The lemma w455305 proves that every polynomial evaluates to an element of $V$.
In fact a nonzero coefficient is the evaluation of a nonzero constant polynomial, hence has value one.
The distinguished coordinate has value less than one and is integral.
For any other coordinate, the polynomial $X_j$ is nonzero and avoids $o$, so its value is one.
Therefore all coordinates are integral.
The polynomial-evaluation closure lemma puts the evaluation of every polynomial in $V$.

For v413562, take a polynomial $Q$ not divisible by $X_o$.
Divide off the terms containing $X_o$ to write

$$
Q=X_o P+Q_0,
$$

where $Q_0$ is the remainder modulo the distinguished monomial.
The remainder is nonzero because $X_o$ does not divide $Q$.
Its variable set avoids $o$, by the coefficient formula for this remainder.
Consequently $v_V(Q_0(u))=1$.
On the other hand $P(u)$ is integral by w455305.
Since the distinguished coordinate has value less than one,

$$
v_V(u_o P(u))<1.
$$

The two summands have distinct values, and the larger value is one.
The nonarchimedean sum formula gives $v_V(Q(u))=1$.
This proves w950745 from the original variable-avoidance condition.

Conversely, for a ring satisfying w950745 the lemma v509008 shows that every polynomial evaluation is integral.
The nonzero polynomials avoiding $o$ are not divisible by $X_o$, by v253188.
Their evaluations have value one by the defining condition.
Thus w455305 applies again.
This consequence will be used for many polynomial factors without any separate nonvanishing requirement for those factors.

See [P.M05169 69–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L69-L84) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L75-L90).

### Fractions with a unit denominator

Suppose $u_o\ne0$ and $V$ satisfies w950745.
For an element $a$ in the field $k(u)$ generated by the tuple, assume $a\in V$.
The lemma w865992 produces polynomials $P,Q$ with

$$
X_o\nmid Q,\qquad a Q(u)=P(u).
$$

In particular $Q(u)$ is a unit of $V$.

Membership in the field generated by $u$ gives a representation $a=A(u)/B(u)$ by polynomials.
The source handles $A=0$ or $B=0$ separately, using the zero element and the denominator one.
These cases are present because Lean's field division is total.
In the remaining case both polynomials are nonzero.
Factor their maximal powers of the prime element $X_o$:

$$
A=X_o^p A_0,\qquad B=X_o^q B_0,
$$

with $X_o\nmid A_0$ and $X_o\nmid B_0$.
The valuations of $A_0(u)$ and $B_0(u)$ are both one.
Write $\eta=v_V(u_o)$, which satisfies $0<\eta<1$.
The inequality expressing integrality of $a$ becomes

$$
\eta^p/\eta^q\le1.
$$

Equivalently $\eta^p\le\eta^q$.
For positive $\eta<1$, this gives $q\le p$.
Choose $r$ with $p=q+r$.
Take $P=X_o^r A_0$ and $Q=B_0$.
The evaluation of $B_0$ is nonzero because its value is one.
The original fraction identity and cancellation of powers of the nonzero $u_o$ now yield $aQ(u)=P(u)$.
This establishes the unit-denominator representation.

If $aQ(u)=P(u)$ with $X_o\nmid Q$, the helper val gives

$$
v_V(a)=v_V(P(u)),
$$

since the multiplier $Q(u)$ has value one.
The equality holds for the particular representation, and it does not require choosing a canonical polynomial numerator.

The theorem v121055 compares two valuation rings $O,V$ of the same field $R$.
Assume both satisfy w950745 for the same tuple and distinguished index.
For $a\in k(u)\cap O$, use w865992 in $O$ to obtain a unit-denominator representation.
The denominator remains a unit in $V$, because w950745 is satisfied in $V$ as well.
The numerator evaluation belongs to $V$ by v509008.
The value equality in $V$ now gives $a\in V$.
Thus integral elements of the basis field for one adapted valuation ring are also integral for the other.
This statement is only about elements of the generated field, not all of $R$.

The related bound w908866 assumes $v_V(a)<1$ for $a\in k(u)$.
Use the unit-denominator representation in $V$ and the value equality.
The numerator then has value strictly less than one.
If it were not divisible by $X_o$, its value would be one by w950745.
Thus $P=X_o P_1$.
The evaluation of $P_1$ is integral, so

$$
v_V(a)=v_V(u_o)v_V(P_1(u))\le v_V(u_o).
$$

This is the local small-value bound on the basis field.
The statement does not assert that $u_o$ is a uniformizer of the whole field $R$.

See [P.M05169 85–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L85-L109) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L91-L115).

### Derivations preserving the adapted basis field

For w107538, keep $u_o\ne0$ and assume $V$ satisfies w950745. Let $\delta$ be a $k$-derivation on $R$ and suppose $\delta(u_j)\in V$ for every coordinate.
The conclusion is that $\delta(a)\in V$ for $a\in k(u)\cap V$.
First prove integrality of $\delta(P(u))$ for every polynomial $P$.
The derivative of a constant coefficient vanishes.
In the addition case integrality follows by addition of the two derivative evaluations.
In the multiplication-by-a-variable step, the Leibniz formula gives

$$
\delta(P(u)u_j)=P(u)\delta(u_j)+u_j\delta(P(u)).
$$

The polynomial evaluations and the coordinate values are integral.
The coordinate derivative is integral by assumption, and the other derivative is integral by induction.
Both products and their sum are therefore integral.

For the given $a$, take a unit-denominator representation $aQ(u)=P(u)$.
Apply the product rule to this equality:

$$
Q(u)\delta(a)=\delta(P(u))-a\delta(Q(u)).
$$

The right side belongs to $V$ since $a\in V$ and both polynomial derivatives are integral.
The factor $Q(u)$ has value one.
Its multiplication does not change the valuation of $\delta(a)$.
Consequently $\delta(a)\in V$.
This proves preservation on the basis field without assuming preservation on the full algebraic extension.

The transport lemma v888293 considers a $k$-algebra embedding $f:R\to L$ and an injective map of indices $e:\sigma\to\sigma'$.
Suppose a larger tuple $U:\sigma'\to L$ satisfies $U_{e(j)}=f(u_j)$.
If a valuation ring $W$ of $L$ is adapted in the sense w950745 to $U$ at $e(o)$, its preimage under $f$ satisfies w950745 for $u$ at $o$.
The equivalence of valuations from v387518 transfers the strict inequality at the distinguished coordinate.
For a nonzero polynomial in the smaller tuple avoiding $o$, rename its variables along $e$.
Injectivity of the renaming map preserves nonvanishing.
If the renamed polynomial used $e(o)$, its variable support would contain the image of some original variable that maps to $e(o)$.
Injectivity would make that variable $o$, contrary to the avoidance assumption.
The renamed polynomial therefore has value one upon evaluation in $U$.
Compatibility of the tuples identifies this evaluation with $f(P(u))$.
The valuation equivalence transports the equality with one to the preimage ring.
Apply v413562 to recover the full w950745 condition.
This is the mechanism by which the adaptedness of a valuation on the compositum implies adaptedness on each copy.

See [P.M05169 110–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L110-L129) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L116-L135).

### Diagonal evaluation: the two maps and the separating element

The main lemma v122109 of P.M05169 uses two tuples, a smaller tuple $u$ in $R$ and a tuple $U$ in $L$ that is algebraically independent over $k$.
The former is a transcendence basis over $k$.
For each member $i$ of a finite indexing type $I$, there is a $k$-algebra embedding $\iota_i:R\to L$.
There are coordinate maps $e_i$ into the index type of $U$ and a map $\phi$ back to the index type of $u$ satisfying

$$
e_i(o)=o',\qquad U_{e_i(j)}=\iota_i(u_j),\qquad \phi(e_i(j))=j.
$$

Thus all copies of the distinguished coordinate have the same index $o'$ in the larger tuple.
The left-inverse condition implies injectivity of each $e_i$.
It also permits diagonal evaluation of a polynomial in $U$ by replacing its variables with the tuple $u\circ\phi$.

There is a commutative ring $A$ with maps

$$
s_i:R\to A,\qquad \Phi:A\to L,\qquad M:A\to R.
$$

Here $\Phi$ and $M$ are ring homomorphisms. The hypotheses say $\Phi$ is injective, $\Phi(s_i(a))=\iota_i(a)$ and $M(s_i(a))=a$.
There is also a ring homomorphism $\rho:k[X_{\sigma'}]\to A$.
Its compositions with the two maps are prescribed:

$$
\Phi(\rho(P))=P(U),\qquad M(\rho(P))=P(u\circ\phi).
$$

The proof needs both identities, one to test integrality in the independent-copy field and the other to descend a monic equation to $R$.
The diagonal map $M$ is a ring homomorphism from $A$, not from $L$.

Let $O$ be adapted to $u$ at $o$ in the sense w950745.
A separating element $h\in R$ is supplied with three properties.
It is integral over the restriction of $O$ to the basis field $k(u)$.
It has value one at $O$.
At any other valuation ring $V$ adapted to $u$ at $o$, its value is strictly less than one, unless $V=O$.
The last condition is a disjunction including the selected ring, not a bound on $h$ at arbitrary places.

Suppose $x$ belongs to the subring generated by all images $s_i(R)$ in $A$.
The hypothesis on $\Phi(x)$ is that it is integral at every adapted valuation $W$ of $L$ at $o'$ for which every preimage $\iota_i^{-1}(W)$ equals $O$.
The conclusion of v122109 is $M(x)\in O$.
In particular, the integrality test in the hypothesis is restricted to the valuations with the specified preimages.
The separating element will be used to handle all other adapted valuations of $L$.

See [P.M05169 131–136](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L131-L136) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L137-L142).

### A common integral multiple with diagonal-unit coefficient

The proof first equips $L$ with its algebra structure over the polynomial ring in the variables of $U$ via evaluation at $U$.
Algebraic independence of $U$ makes this map injective.
This supplies the faithful scalar action needed to apply the prime-removal lemma w225675 with $X_{o'}$.
Algebraic independence of the smaller transcendence basis gives $u_o\ne0$.

For every $x$ in the indicated generated subring, the source proves the existence of a polynomial $D$ and natural number $r$ such that

$$
v_O(M(\rho(D)))=1,\qquad
X_{o'}^r D\cdot\Phi(x)
\text{ is integral over }k[X_{\sigma'}].
$$

In the second condition the polynomial factor acts through the prescribed evaluation at $U$.
The unit condition is on the *diagonal evaluation* of $D$ at $u\circ\phi$.
It does not require $D(U)$ to have value one at every adapted valuation on $L$.
This distinction explains why the proof retains $D$ through the subsequent argument.

Use induction on membership in the generated subring.
For a generator $x=s_i(a)$, the transcendence-basis property of $u$ implies that $a$ is algebraic over the $k$-subalgebra generated by $u$.
Via the evaluation isomorphism from the polynomial ring onto this subalgebra, the source obtains a nonzero polynomial $Q$ such that $Q(u)a$ is integral over the polynomial ring.
Factor out the largest power of the distinguished prime:

$$
Q=X_o^r Q_0,\qquad X_o\nmid Q_0.
$$

Take $D=\operatorname{rename}_{e_i}(Q_0)$.
The diagonal evaluation of $D$ is $Q_0(u)$ because $\phi\circ e_i$ is the identity.
It has value one by the adaptedness predicate.
The relation $U\circ e_i=\iota_i\circ u$ gives

$$
(\operatorname{rename}_{e_i}P)(U)=\iota_i(P(u))
$$

for every polynomial $P$.
Since the renamed distinguished variable is $X_{o'}$, the integral multiple of $a$ maps to precisely $X_{o'}^rD\cdot\Phi(s_i(a))$.
Transport the monic polynomial witnessing integrality along the same renaming and the field embedding $\iota_i$.
Compatibility of the two evaluation maps proves the desired integrality in $L$.

For the constants zero and one take $D=1$ and $r=0$.
Their diagonal coefficient has value one and both elements are integral.
In the addition case suppose $x$ has witnesses $(D,r)$ and $y$ has witnesses $(D',r')$.
Take $(DD',r+r')$ for their sum.
Its diagonal value is still one by multiplicativity.
Its integral multiple expands as the sum of

```math
(X_{o'}^{r'}D')(X_{o'}^rD\,\Phi(x)),\qquad
(X_{o'}^rD)(X_{o'}^{r'}D'\,\Phi(y)).
```

Each original integral element is multiplied by a coefficient of the polynomial ring, so each summand is integral.
Their sum is integral as well.
In the negation case use the same polynomial and exponent and negate the integral element.
For the product case use $(DD',r+r')$ again.
The new integral multiple is the product of the two original integral multiples.
This gives closure under multiplication.
The induction proves the existence of a witness for every $x$ in the subring, including the products of separating elements that will be used below.

See [P.M05169 137–164](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L137-L164) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L143-L170).

### The correction for valuation rings with a wrong preimage

Apply w857491 to $h$ over the basis field $k(u)$.
It supplies a natural exponent $d$ such that a small valuation of $h$ can be compared to the small-value bound for the basis field.
The premise $h\ne0$ follows from its value one at $O$.
Choose $(D,r)$ from the preceding induction for the given $x$.
Choose another witness $(D',r')$ for the subring element

$$
H_A=\left(\prod_{i\in I}s_i(h)\right)^{dr}.
$$

This is in the subring because each factor belongs to one of its generating images.
All exponents are natural and the case $r=0$ is allowed.
Define

```math
z=\Phi(\rho(D)x\,\rho(D')H_A).
```

The product of the two integral-multiple witnesses shows that $X_{o'}^{r+r'}z$ is integral over the polynomial ring.
The proof now applies w225675 to remove that power of the prime $X_{o'}$.

For the valuation test of w225675, let $W$ be any valuation ring of $L$ such that $X_{o'}$ has small value and every polynomial not divisible by it has value one.
These conditions say exactly that $W$ satisfies w950745 for $U$ at $o'$.
For each $i$ let $V_i=\iota_i^{-1}(W)$.
The valuation-transport lemma v888293 makes $V_i$ adapted to $u$ at $o$.
Here injectivity of $e_i$ comes from its specified left inverse $\phi$.

The integrality assumption on $h$ over the restriction of $O$ to $k(u)$ gives

$$
\iota_i(h)\in W\quad(i\in I).
$$

Indeed, by v121055 every coefficient of its monic equation, lying in $O\cap k(u)$, belongs also to $V_i$.
Apply int to this equation in $R$ with the valuation ring $V_i$.
This gives $h\in V_i$, hence its image belongs to $W$.
No small-value inequality for $h$ is needed for this preliminary containment.

There are two cases.
If $V_i=O$ for every $i$, then $\Phi(x)\in W$ by the hypothesis of the diagonal lemma.
The polynomial evaluations $D(U)$ and $D'(U)$ belong to $W$ by v509008.
Every factor $\iota_i(h)$ belongs to $W$ as just proved.
All factors in

$$
z=D(U)\Phi(x)D'(U)\left(\prod_i\iota_i(h)\right)^{dr}
$$

are therefore integral at $W$.
It follows directly that $z\in W$.

Otherwise choose an index $i$ with $V_i\ne O$.
The separating hypothesis gives $v_{V_i}(h)<1$.
Every element of the basis field with small value at $V_i$ has value at most $v_{V_i}(u_o)$ by w908866.
The choice of $d$ through w857491 therefore gives

$$
v_{V_i}(h)^d\le v_{V_i}(u_o).
$$

The denominator $u_o$ is nonzero.
The inequality implies $h^d/u_o\in V_i$.
Transporting through the embedding yields

$$
\frac{\iota_i(h)^d}{U_{o'}}=\iota_i(h^d/u_o)\in W.
$$

The first integral multiple $U_{o'}^r D(U)\Phi(x)$ belongs to $W$ by int, since all polynomial evaluations at $U$ are integral at $W$.
The remaining factor $D'(U)$ belongs to $W$ as well.
For all other indices $j\ne i$, the elements $\iota_j(h)$ are integral.
Consequently the following expression is in $W$:

$$
\big(U_{o'}^r D(U)\Phi(x)\big)
\left(\frac{\iota_i(h)^d}{U_{o'}}\right)^r
D'(U)\prod_{j\ne i}\iota_j(h)^{dr}.
$$

Algebraic independence of $U$ makes the distinguished denominator nonzero.
Cancel its powers and restore the missing factor at $i$ in the finite product.
The resulting expression is exactly $z$.
Thus $z$ is integral at $W$ also in the case of a wrong preimage.
The exponent $dr$ compensates for the precise power $r$ of the distinguished prime in the first integral witness.
This is why the correction does not require assuming the original integrality test for such a $W$.

The hypothesis of w225675 now holds for every relevant valuation ring of $L$.
It concludes that $z$ itself is integral over the polynomial ring, without the factor $X_{o'}^{r+r'}$.

See [P.M05169 165–186](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L165-L186) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L171-L192).

### Descending the resulting monic equation

The integrality of $z$ supplies a monic polynomial $q$ over $k[X_{\sigma'}]$ whose evaluation at $z$ is zero.
Write

```math
x_A=\rho(D)x\,\rho(D')H_A\in A,
\qquad z=\Phi(x_A).
```

Transport the coefficients of $q$ through $\rho$.
Compatibility of $\Phi\circ\rho$ with evaluation at $U$ identifies the image of this polynomial equation under $\Phi$ with the equation for $z$.
Injectivity of $\Phi$ then gives the equation in $A$ itself.
Now apply the diagonal map $M$ to it.
The resulting monic equation shows that $M(x_A)$ is integral with respect to $M\circ\rho$.
The images of all coefficients of that polynomial ring lie in $O$.
Indeed they are evaluations at $u\circ\phi$, equivalently evaluations of renamed polynomials at $u$.
Every such evaluation is integral by v509008.
The lemma int therefore gives $M(x_A)\in O$.

By the defining property of $M$ on the copies,

```math
M(x_A)=M(\rho(D))\,M(x)\,M(\rho(D'))
\left(\prod_{i\in I}h\right)^{dr}.
```

Both polynomial factors have value one by the chosen integral-multiple witnesses.
Every occurrence of $h$ has value one at $O$ by hypothesis.
Thus the value of the displayed expression equals the value of $M(x)$.
The integrality of $M(x_A)$ implies $v_O(M(x))\le1$.
Hence $M(x)\in O$, which finishes v122109.
The proof uses injectivity of $\Phi$ for descending a polynomial equation, not injectivity of the diagonal map.
In fact the diagonal map can identify many distinct elements of the tensor algebra.

See [P.M05169 187–189](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L187-L189) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L193-L195).

### Obtaining the tensor algebra from independent products

The maps required in v122109 are supplied by w401430 of P.M05169.
Let $\iota_i:R\to L$ be $\Omega$-embeddings with the independent-product property.
For every $\Omega$-linearly independent family $\psi:\kappa\to R$, this property says that the family indexed by $J:I\to\kappa$ with entries

$$
\prod_{i\in I}\iota_i(\psi_{J(i)})
$$

is $\Omega$-linearly independent in $L$.
The construction uses the finite tensor product over $\Omega$ of copies of $R$ indexed by $I$.
Write $A$ for this tensor-product algebra.
The multiplication map from a pure tensor to the product of its embedded factors defines a map $\Phi:A\to L$.
The analogous product of the factors themselves defines $M:A\to R$:

$$
\Phi(\bigotimes_i a_i)=\prod_i\iota_i(a_i),\qquad
M(\bigotimes_i a_i)=\prod_i a_i.
$$

The source constructs these as algebra homomorphisms by the multilinear lift and checks multiplication on pure tensors using the finite-product distributivity identity.
They are then used as ring homomorphisms.

For injectivity of $\Phi$, choose an $\Omega$-basis of $R$ as a vector space.
The tensor-product basis of $A$ is indexed by families of indices of that basis, one index for each $i\in I$.
The pure tensor basis elements map under $\Phi$ to the corresponding independent products in $L$.
Their linear independence is exactly the assumed product-independence property, applied to the chosen basis of $R$.
Since the tensor basis spans $A$, the underlying linear map of $\Phi$ is injective.

For each index $i$, the single-factor inclusion $s_i:R\to A$ inserts $a$ at $i$ and $1$ at every other tensor factor.
The formulas on pure tensors give

$$
\Phi(s_i(a))=\iota_i(a),\qquad M(s_i(a))=a.
$$

For the first equality use $\iota_j(1)=1$ on all other factors.
For the second equality use the finite product of the single-coordinate family.
This proves precisely the map conditions of the diagonal lemma, without requiring that $A$ be a field or that $M$ extend to its fraction field.

See [P.M05169 191–203](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L191-L203) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L197-L209).

### Two field-generation helpers for the derivative assertion

The lemma tow concerns a predicate $p$ on elements of a field $L$.
Suppose it holds for all elements of the intermediate field $k(S)$ generated by a set $S$.
Suppose also that adjoining any one element $\theta_i$ of a finite indexed family preserves the assertion that all elements of the field satisfy $p$, provided the starting field contains $k(S)$.
Then $p$ holds throughout $`k(S\cup\{\theta_i:i\in I\})`$.
The proof first asserts this for every finite subset of indices.
For the empty subset the field is $k(S)$.
For inserting an index $i$, the identity for consecutive adjunctions identifies the new field with the result of adjoining $\theta_i$ to the previous field.
The previous field contains $k(S)$ and satisfies $p$ by induction.
The one-element extension hypothesis gives the conclusion.
Taking the finite subset to be all indices proves tow.
The predicate need not itself be a ring or field closure property; the closure on adjoining a generator is a separate hypothesis.

The helper all checks when the field generated by the copied coordinates and primitive elements is the full ambient field.
Suppose the supremum of the field ranges of the embeddings $\iota_i:R\to L$ is the top intermediate field over $\Omega$.
Suppose $R=k(u)(\theta)$, and an intermediate field $E$ of $L/k$ contains every $\iota_i(u_j)$ and $\iota_i(\theta)$.
For a fixed $i$, the inverse image of $E$ under $\iota_i:R\to L$, viewed as a $k$-algebra homomorphism by restriction of scalars, is an intermediate field of $R/k$.
It contains the coordinates and $\theta$, hence it is all of $R$ by the generation hypothesis and the identity for nested adjunctions.
Thus every $\iota_i(a)$ belongs to $E$.
The existence of a specified index $i_0$ lets the source use one field range to see that the image of $\Omega$ is contained in $E$.
The field $E$ can therefore be regarded as an intermediate field over $\Omega$.
It contains the supremum of all the ranges, which is top.
Hence every $z\in L$ belongs to $E$.
This proves the helper used to close the subsequent induction adjoining primitive elements.

See [P.M05169 205–219](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05169.lean#L205-L219) and [the reading edition](../../Edition/P/AdditionalResults/A/AdaptedValuationTransport.lean#L211-L225).

### Applying the diagonal lemma to the field tower

The theorem v930599 proves w534052 in the characteristic-zero tower $k\subseteq\Omega\subseteq R$.
The chosen base tuple $t$ is a transcendence basis of $\Omega/k$ and the fibre tuple $y$ is a transcendence basis of $R/\Omega$ with its specified dual derivations.
The tower inputs include finite generation, relative algebraic closedness and general type as in w671555. See [P.M69038 38–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L38-L41) and [`ForAllTranscendenceBases`](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L44-L47).
Fix an adapted valuation $O$ of $R/k$ for the combined tuple $(t,y)$, with distinguished index on the base side, say $o$.
For a compositum of $n+1$ independent copies of $R/\Omega$, denote its embeddings by $\iota_i$ and its field by $L$.
The combined basis of $L/k$ is

$$
Z(t,y,\iota)=\big(t,(\iota_i(y_a))_{(i,a)}\big).
$$

The independent-compositum input w896348 supplies the transcendence-basis property of the copied fibre coordinates over $\Omega$ and their product independence.
The tower-basis theorem joins the base tuple to the copied fibre basis.
The source reorders the resulting sum index type to put the base coordinates first.
The resulting tuple $Z$ is a transcendence basis of $L/k$.

For each copy define the index map $e_i$ by leaving the base indices fixed and sending a fibre index $a$ to $(i,a)$.
Because $\iota_i$ is an $\Omega$-algebra embedding, the common base entries agree with their images under every $\iota_i$.
The fibre entries agree by definition.
The index map sends the distinguished base index to the same distinguished index in $Z$ for all copies.
Its left inverse on each copy is the map that keeps base indices and forgets the copy index on fibre indices.
These are precisely the coordinate maps required by the diagonal integrality lemma.
The finite generation assumptions on $R/\Omega$ and $\Omega/k$ imply finite generation of $R/k$.
Thus the input w494866 can be applied to $O$ and the combined basis.
It supplies the separating element $h$ with the properties used in v122109.
It also supplies, conditionally on the distinguished coordinate being a uniformizer, a primitive element and its monic polynomial with unit derivative.
These are two distinct outputs of w494866.

See [P.M85421 8–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85421.lean#L8-L23) and [the reading edition](../../Edition/P/AdditionalResults/D/DiagonalStatementAssembly.lean#L14-L29).

The first part of w534052 is the implication

$$
\left(\forall W\in T,\quad \sum_{a\in A_0}\prod_i\iota_i(f_{ai})\in W\right)
\quad\Longrightarrow\quad
\sum_{a\in A_0}\prod_i f_{ai}\in O,
$$

where $A_0$ is a finite index type, $f_{ai}\in R$, and $T$ consists of the valuations adapted to $Z$ at the common distinguished index with every preimage under $\iota_i$ equal to $O$.
To prove it, use w401430 with product independence to obtain the tensor algebra and the maps $\Phi,M,s_i$.
Let

$$
x=\sum_{a\in A_0}\prod_i s_i(f_{ai}).
$$

This belongs to the subring generated by the images of the $s_i$, since it is a finite sum of finite products of those images.
Its $\Phi$-image is the sum of products in the hypothesis.
Its $M$-image is the sum of products in the conclusion.

For the polynomial map $\rho$ into this tensor algebra, take the coefficients from the base field via $s_0$.
Use the base coordinate from the same map $s_0$.
For a fibre coordinate $(i,a)$ use $s_i(y_a)$.
Under $\Phi$, these evaluations become the given coefficients in $L$ and the coordinates of $Z$.
For the base coordinates this uses the fact that the embedding $\iota_0$ fixes $\Omega$.
Under $M$, the coefficients and all base coordinates are the original ones, and every copy of a fibre coordinate becomes $y_a$.
Compatibility with polynomial evaluation follows by comparing the two coefficient homomorphisms and all variables.
The predicate w950745 for $O$ follows from adaptedness by v413562.
For any other valuation ring satisfying w950745 on the combined tuple, the implication v253188 gives the variable-avoidance form needed to invoke the separating property of $h$.
Likewise a ring on the large field satisfying w950745 and the preimage equalities belongs to $T$, since $Z$ is a transcendence basis.
All hypotheses of v122109 are now present.
That lemma gives $M(x)\in O$, and expansion under $M$ gives the first assertion of w534052.

See [P.M85421 24–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85421.lean#L24-L36) and [the reading edition](../../Edition/P/AdditionalResults/D/DiagonalStatementAssembly.lean#L30-L42).

### The uniformizer case: preservation under adjoining primitive elements

For the second assertion assume the distinguished coordinate of $(t,y)$ is a uniformizer of $O$.
Fix $W\in T$, a dual derivation family $D$ of $Z$ over $k$, and an index $a$ of this family.
We must show that the derivation $D_a$ preserves $W$ on all elements of $L$.
The second output of w494866 provides $\theta$ and a polynomial $\chi$ over $k(t,y)$.
The field $R$ is generated over $k(t,y)$ by $\theta$.
The polynomial is monic, vanishes at $\theta$, has integral coefficients at $O$, and its derivative evaluated at $\theta$ has value one at $O$.
The source uses these four conditions as the input w862183 to w584885. See [P.M32657 26–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L26-L27) and [`IsEtaleGenerator`](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L32-L33).

First consider the field $k(Z)$.
Every coordinate derivative $D_a(Z_j)$ is either zero or one by duality.
These values belong to $W$.
The ring $W$ is adapted to $Z$, so w107538 applies to the basis field and shows that $D_a$ preserves its integral elements.
Thus the predicate

$$
p(z):\quad z\in W\ \Longrightarrow\ D_a(z)\in W
$$

holds on $k(Z)$.

Now suppose the predicate holds on an intermediate field $E$ containing $k(Z)$.
Fix a copy index $i$ and consider the extension obtained by adjoining $\iota_i(\theta)$ to $E$.
The map $\iota_i$ carries $k(t,y)$ into $E$, because the images of all the generating coordinates belong to $k(Z)$.
Restrict its codomain to $E$ on this basis field.
This gives a ring homomorphism $g:k(t,y)\to E$.
Map the coefficients of $\chi$ along $g$ to obtain a polynomial $\chi^g$.
Evaluation of this polynomial at $\iota_i(\theta)$ is the image under $\iota_i$ of the original evaluation.
This identity also applies to the derivative polynomial.

The new polynomial is monic because coefficient maps preserve the leading coefficient of a monic polynomial.
Its evaluation is zero.
Its coefficients belong to $W$, because the preimage of $W$ under $\iota_i$ is $O$ and the original coefficients were integral at $O$.
The value of its derivative at $\iota_i(\theta)$ is one by equivalence of the pulled-back valuation with the valuation of $O$.
Thus $\iota_i(\theta)$ and $\chi^g$ satisfy w862183 for $E\subseteq L$ and $W$.
Since the predicate holds throughout $E$, $D_a$ preserves integral elements in the image of $E$.
View $D_a$ as a derivation over $\mathbb Z$ by restriction of scalars and apply w584885 with coefficient field $E$.
The conclusion is preservation on $E(\iota_i(\theta))$.

The induction lemma tow now gives preservation on the field generated by $Z$ and all the copied primitive elements.
By all, that field is all of $L$: it contains each copied coordinate and primitive element, hence each entire field range, whose supremum is top.
The existence of the index $0$ is ensured by the number of copies being $n+1$.
It follows that $D_a$ preserves $W$ everywhere in $L$.
The choice of $a$ and of the dual family was arbitrary.
This proves the second part of w534052.
The proof does not assume that the original primitive element is a uniformizer; the uniformizer condition is on the distinguished basis coordinate, and is used to obtain the monic polynomial with unit derivative.

See [P.M85421 37–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M85421.lean#L37-L48) and [the reading edition](../../Edition/P/AdditionalResults/D/DiagonalStatementAssembly.lean#L43-L54).

### Separating the coefficient-field and fibre cases of an adapted place

The split-coordinate assertion w872263 is proved by w410916 in P.M30669.
Let $t$ be a finite transcendence basis of $\Omega/k$.
Let $u$ be an adapted basis of $R/k$ indexed by the sum of the base and fibre index types, and let $O$ be the adapted ring.
There are two alternatives.
Either the entire image of $\Omega$ is contained in $O$, or the adapted basis can be changed to one of the form $(u_0,w)$ with distinguished coordinate in $u_0$.
In the latter alternative $u_0$ is adapted for the preimage of $O$ on $\Omega$, its distinguished coordinate is a uniformizer in that preimage ring, and $w$ is a transcendence basis of $R/\Omega$.
The combined basis is adapted for $O$ itself.
The conclusion does not require the image of that uniformizer to be a uniformizer of $O$.

The proof first uses w866873 on the given adapted tuple to obtain that $O$ is a discrete valuation ring.
If $\Omega$ is not contained in $O$, choose $s\in\Omega$ whose image is not integral at $O$.
Apply the earlier split-basis theorem w791147 of P.M58644 with this $s$, the given basis $t$, the given adapted tuple $u$ and the preimage valuation ring on $\Omega$.
Its output is exactly the second alternative above.
The implication from failure of the first alternative proves the disjunction.
This short assembly does not repeat the proof of w791147; the latter is the original input supplying the changed basis.

See [P.M30669 7–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30669.lean#L7-L12) and [the reading edition](../../Edition/P/AdditionalResults/S/SplitCoordinateWeightTransfer.lean#L12-L17).

## Comparing Jacobian bounds in the tower

The preceding diagonal integrality theorem is used with fractions built from Jacobian determinants.
P.M06740 supplies the identities and elementary valuation inequalities needed to construct those fractions.
Write $J_D(u)$ for the original determinant w707046.
Write $H_O(b)$ for the height ht of a finite tuple, the maximum of one and the coordinate valuations.
Use $P_O(D,m,g,\gamma)$ to denote the original predicate w588642: there exists an integral tuple $u$ with

$$
v_O(g)\le\gamma v_O(J_D(u))^m.
$$

The global predicate w161820 requires this local predicate at each discrete valuation over the coefficient field.
In this notation the weight belongs to the particular valuation's value group; no common value-group identification is assumed.

### Transport of inequalities and a product identity

For $b\ne0$ the equivalence w093269 is

$$
a/b\in O\quad\Longleftrightarrow\quad v_O(a)\le v_O(b).
$$

It follows by expressing membership as valuation at most one and using positivity of the value of $b$.
The lemma v888293 transports an inequality under a homomorphism $f:K\to L$ when $O$ is the preimage of $O'$.
The condition $v_O(a)\le v_O(b)$ means there is a coefficient $c\in O$ with $a=bc$.
Apply $f$ to this equality; the image $f(c)$ belongs to $O'$ by the preimage condition.
This supplies the corresponding witness for $v_{O'}(f(a))\le v_{O'}(f(b))$.
In particular, the argument also covers the case $b=0$ without dividing by it.

The height comparison w373444 follows by applying this inequality transport to each coordinate.
Suppose $H_O(b)\le v_O(\beta)$.
Because $1\le H_O(b)$, the value of $f(\beta)$ at $O'$ is at least one.
For each $b_i$, its value at $O$ is at most $H_O(b)$ and hence at most the value of $\beta$.
Transport gives the analogous bound on $f(b_i)$.
Taking the maximum with one yields

$$
H_{O'}(f\circ b)\le v_{O'}(f(\beta)).
$$

The proof does not compare values in different value groups directly.

See [P.M06740 9–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06740.lean#L9-L18) and [the reading edition](../../Edition/P/AdditionalResults/J/JacobianHeightValuationBounds.lean#L15-L24).

In w883369, use a family of $\Omega$-embeddings $j_i:R\to K$ for $i\in\operatorname{Fin}(n+1)$.
Let $a_J\in\Omega$ and $\varphi_{Ji}\in R$ be finite families, and let $p,\beta,s\in\Omega$, $d\in R$.
The source expresses the fraction

$$
\frac{(\sum_J a_J\prod_i j_i(\varphi_{Ji}))p^m}
{\beta^c(s\prod_i j_i(d))^m}
$$

as a sum of products of elements from the separate copies.
The maps from $\Omega$ into the relevant fields are implicit in this formula.
For the $J$-th product, the factor from the $i$-th copy is the image of

$$
\frac{\lambda_{Ji}\varphi_{Ji}}{d^m},
\qquad
\lambda_{Ji}=
\begin{cases}
a_Jp^m/(\beta^c s^m)&i=0,\\
1&i\ne0.
\end{cases}
$$

Thus the common coefficient and the base-field part of the denominator are placed in the single factor with index zero.
All copies contribute their own factor $d^m$ in the denominator.
The proof expands the homomorphisms across products, powers and divisions.
It distributes the products over the fractions and uses the finite product of the indicator family $\lambda_{Ji}$.
That product is the distinguished coefficient because the index zero belongs to $\operatorname{Fin}(n+1)$.
The remaining identity is obtained by rearranging the field operations and the powers.
This is a purely algebraic rewriting; the nonzero assumptions needed in the later valuation proof are established there.
The same identity can be used with every $j_i$ equal to the identity of $R$ to express the diagonal fraction.

See [P.M06740 19–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06740.lean#L19-L28) and [the reading edition](../../Edition/P/AdditionalResults/J/JacobianHeightValuationBounds.lean#L25-L34).

### Keeping track of the exponents in a product of integral fractions

The local inequality w075181 combines three integral fractions and an inverse factor.
Use the notation of its statement: $\mu,s,\beta,p,j_0,j_1,J$ are elements of $K$, and $m,m_1,c,n,N$ are natural numbers.
Assume $\beta,p,j_0,j_1,J$ are nonzero.
Suppose all of

$$
A=\frac{\mu p^m}{\beta^c(j_0j_1^{n+1})^m},
\qquad B=\frac{\beta s}{j_0^{m_1}},
\qquad C=\frac{(j_0j_1)^{n+1}}{J^{n+1}p},
\qquad\beta^{-1}
$$

belong to $O$.
Assume also $cm_1+N\le nm$.
Choose $r$ with $nm=cm_1+N+r$.
The required integral element is

$$
\frac{\mu^{m_1}s^{nm}\beta^N}{J^{m_1(n+1)m}}.
$$

The source forms the product

$$
A^{m_1}B^{nm}C^{mm_1}(\beta^{-1})^r.
$$

Each factor is in $O$ by the hypotheses and closure under natural powers.
The product is in $O$ by multiplication.
Expanding the factors gives exponent $mm_1$ of $p$ in the numerator of the first and the denominator of the third, so those factors cancel.
The exponent of $j_1$ in the denominator of the first is $(n+1)mm_1$, the same as its numerator exponent in the third.
For $j_0$, the denominator contributions are $mm_1$ and $nmm_1$, and the numerator contribution is $(n+1)mm_1$.
These cancel as well.
The remaining exponent of $\beta$ is $nm-cm_1-r=N$ by the chosen equality.
The only uncancelled denominator is the stated power of $J$.
The nonzero assumptions justify each cancellation, and neither $\mu$ nor $s$ needs to be nonzero.
The result gives the exact exponent bookkeeping needed when the diagonal fraction, a base witness and a changed Jacobian are multiplied.

See [P.M06740 29–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06740.lean#L29-L38) and [the reading edition](../../Edition/P/AdditionalResults/J/JacobianHeightValuationBounds.lean#L35-L44).

### Reindexing and elementary operations on the local predicate

The theorem w854504 reindexes a basis and its dual derivations along a bijection of finite index types.
Finite generation is unchanged.
The transcendence-basis property is preserved by the bijection.
The Kronecker-delta relation of the dual basis is preserved because the bijection is injective.
Thus the new tuple and derivations still satisfy w387038.

For w909141, suppose $P_O(D\circ e,m,g,\gamma)$ is witnessed by a tuple $u$ indexed by the new type.
Use $u\circ e^{-1}$ on the original type.
Every entry remains in $O$.
The determinant for the original derivations and this tuple equals the determinant of the reindexed derivations and $u$.
Indeed both rows and columns of the matrix are simultaneously permuted by the same bijection.
The determinant is unchanged by simultaneous row and column reindexing, not merely up to an unknown scalar.
The original local bound now gives $P_O(D,m,g,\gamma)$.

The lemma w213669 treats the first alternative of w999701.
Suppose $P_O(D,1,a,1)$ holds for every $a$.
For $m>0$, write $m=r+1$.
The local power rule applied to $P_O(D,1,1,1)$ yields $P_O(D,r,1,1)$.
Multiplication with $P_O(D,1,g,1)$ gives $P_O(D,m,g,1)$.
Thus this alternative supplies all positive-degree local estimates without the adapted-coordinate calculations.

The lemma w714484 removes a known factor using its valuation.
Suppose $P_O(D,m,g\beta,1)$ and $0<\gamma\le v_O(\beta)$.
The last inequalities imply $\beta\ne0$.
Multiply the element of the predicate by $\beta^{-1}$.
Its value is at most $\gamma^{-1}$ since inversion reverses inequalities on positive values.
The scalar-multiplication rule for w588642 therefore gives

$$
P_O(D,m,g,\gamma^{-1}).
$$

This operation is used to remove powers of the height-realizing coefficient.
It is a consequence of the local scalar rule, not division by a potentially zero height.

Finally, w373776 takes an integral tuple $u$ with nonzero $J_D(u)$.
If $g/J_D(u)^m$ belongs to $O$, the quotient criterion w093269 gives

$$
v_O(g)\le v_O(J_D(u))^m.
$$

Hence $u$ is a witness for $P_O(D,m,g,1)$.
This allows the later argument to establish the local predicate by showing one explicit fraction lies in the valuation ring.

See [P.M06740 40–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06740.lean#L40-L59) and [the reading edition](../../Edition/P/AdditionalResults/J/JacobianHeightValuationBounds.lean#L46-L65).

### Changing an adapted coordinate to a uniformizer

In characteristic zero the helper v099498 obtains dual derivations from w846000 for a given finite transcendence basis in a finitely generated extension.
The companion w874362 says that for two such frames $z',D$ and $z,D'$, the determinant $J_D(z)$ is nonzero and

$$
J_D(v)=J_D(z)J_{D'}(v)
$$

for every tuple $v$.
These are direct uses of the two parts of w846000.

The lemma w444202 applies when $u$ is an adapted basis of $O$ but its distinguished coordinate $u_i$ is not a uniformizer of $O$.
The given frame $z,D$ satisfies w387038.
For every natural $n$, the lemma supplies an integral tuple $u'$ with $J_D(u')\ne0$ and

$$
\frac{J_D(u)^{n+2}}{J_D(u')^{n+2}u_i}\in O.
$$

The extra factor $u_i$ in the denominator is important in the subsequent diagonal fraction.

Use w866873 to choose a uniformizer $\pi$ of $O$ and replace the distinguished coordinate by $\pi$.
Call the resulting basis $u'$.
The replacement remains adapted, and all its coordinates are integral.
Use v099498 to choose its dual family $D_2$.
The change-of-frame identity gives $J_D(u')\ne0$ and

$$
J_D(u)=J_D(u')J_{D_2}(u).
$$

The distinguished coordinate $u_i$ is nonzero because it belongs to a transcendence basis; the uniformizer is nonzero by definition.

Apply the first determinant bound of w866873 to the frame for $u'$ and the tuple $u$.
It bounds the value of $J_{D_2}(u)\pi$ by the product of the coordinate values of $u$.
All factors other than $u_i$ have value at most one, so

$$
v_O(J_{D_2}(u)\pi)\le v_O(u_i).
$$

The quotient criterion therefore gives

$$
J_{D_2}(u)\pi/u_i\in O.
$$

Next, $v_O(u_i)<1$ by adaptedness.
The maximality property of the uniformizer gives $v_O(u_i)\le v_O(\pi)$.
Equality would make $u_i$ a uniformizer as well: it is nonzero, small, and would bound the value of every small element.
This contradicts the stated non-uniformizer hypothesis.
Consequently $v_O(u_i/\pi)<1$.
Apply the same maximality property to $u_i/\pi$ to obtain $v_O(u_i/\pi)\le v_O(\pi)$.
Thus $u_i/\pi^2\in O$.
Also $\pi\in O$.

The desired fraction is obtained from the product

$$
(J_{D_2}(u)\pi/u_i)^{n+2}
(u_i/\pi^2)^{n+1}\pi^n.
$$

All three factors are integral.
The exponent of $\pi$ in the product is $(n+2)-2(n+1)+n=0$.
The exponent of $u_i$ is $-(n+2)+(n+1)=-1$.
The product equals $J_{D_2}(u)^{n+2}/u_i$.
Using the change-of-frame identity gives exactly the claimed fraction with $J_D(u)$ and $J_D(u')$.
This is the origin of the extra power in the changed-coordinate bound.

See [P.M06740 60–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06740.lean#L60-L85) and [the reading edition](../../Edition/P/AdditionalResults/J/JacobianHeightValuationBounds.lean#L66-L91).

### Jacobians of independent copies and Jacobians in a tower

The theorem w857491 in P.M06740 compares the determinant for the combined family of embeddings with the determinant in the source field.
Let $z,D$ be a frame over $k$ in $K$.
Let $j_i:K\to L$ be a finite family of $k$-embeddings.
Suppose the tuple $(j_i(z_a))_{(i,a)}$ in $L$ has a dual derivation family $E$ satisfying w387038.
For any tuple $w$ in $K$, the conclusion is

$$
J_E((j_i(w_a))_{(i,a)})=\prod_i j_i(J_D(w)).
$$

To see the matrix identity, apply the chain rule for the source frame to $E_{i,p}$ along $j_{i'}$.
On the image of the basis $z_q$, its value is the Kronecker delta for equality of the pair indices $(i,p)$ and $(i',q)$.
If $i=i'$, only the source basis index $p$ survives the chain-rule sum.
The result is $j_i(D_p(w_q))$.
If $i\ne i'$, every summand vanishes.
After reindexing the pairs to group the copies, the Jacobian matrix is block diagonal with the matrices $j_i((D_p(w_q))_{p,q})$ as blocks.
The determinant of this block diagonal matrix is the product of the block determinants.
Since each $j_i$ commutes with determinant evaluation, this yields the claimed product.
The proof uses characteristic zero through separability of the source extension over its basis field in the chain rule.

See [P.M06740 86–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06740.lean#L86-L99) and [the reading edition](../../Edition/P/AdditionalResults/J/JacobianHeightValuationBounds.lean#L92-L105).

In a tower $k\subseteq\Omega\subseteq K$, suppose the fibre tuple $z$ has a dual frame $E$ over $\Omega$, and $(t,z)$ has a dual frame $E'$ over $k$.
The theorem w072722 is the application of the frame-restriction input w243048 to the inclusion of the fibre indices.
Every omitted coordinate is one of the base coordinates, coming from $\Omega$.
The theorem gives $E'_{\mathrm{inr}(i)}(a)=E_i(a)$ for every $a\in K$.
It also gives, for any discrete valuation $O$ over $\Omega$,

$$
P_O(E',m,g,\gamma)\quad\Longleftrightarrow\quad P_O(E,m,g,\gamma).
$$

The restriction on the valuation is used for this equivalence.

For w683382, additionally take a dual base frame $D_0$ for $t$ in $\Omega$ over $k$.
For any base tuple $u$ and fibre tuple $w$, the claimed determinant factorization is

$$
J_{E'}((u,w))=J_{D_0}(u)J_E(w),
$$

where the first determinant on the right is mapped into $K$.
The derivation restriction on the coefficient field gives the upper-left block of the matrix as the image of the base Jacobian matrix.
The same restriction says that each fibre derivation vanishes on all base-field elements, so the lower-left block is zero.
The lower-right block is the fibre Jacobian matrix by w072722.
The upper-right block may be nonzero, and the proof makes no assumption about it.
The matrix is block upper triangular.
The determinant of a block upper triangular matrix with square diagonal blocks is the product of their determinants.
Compatibility of the scalar map with the determinant gives the displayed formula.
This separates the base determinant from the fibre determinant with no factor involving the upper-right block.

See [P.M06740 100–112](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06740.lean#L100-L112) and [the reading edition](../../Edition/P/AdditionalResults/J/JacobianHeightValuationBounds.lean#L106-L118).

## Combining the base and fibre witnesses of general type

The proof in P.M87220 uses the preceding diagonal and Jacobian lemmas to construct a certificate for the tower $k\subseteq\Omega\subseteq R$.
The source proves w066221: in characteristic zero, given v959244 for $k$, general type of $\Omega/k$ and the data in w671555, general type of $R/k$ follows.
The data in w671555 include finite generation of the base field and fibre field, the specified transcendence basis and dual fibre derivations, relative algebraic closedness of $\Omega$ in $R$, and general type of $R/\Omega$.
The proof does not assume that a general-type certificate over $\Omega$ is already a certificate over $k$.
It constructs a nonzero element with an inverse-height bound and then combines it with a separate positive-degree bound for the joined transcendence basis. The latter estimate tests $1$ and the fibre coordinates $y$, with the base coordinates $t$ included in $b'$.

### The diagonal fraction at an adapted valuation

Use the tower data and the notation of w596958.
Let $u$ be a transcendence basis of $\Omega/k$, $w$ a transcendence basis of $R/\Omega$, and suppose their combined tuple is adapted to $O$ at a base index $i_0$.
In particular $u_{i_0}$ has small value in $O$.
The dual frames for the original base and fibre tuples $t,y$ are $D_0,D$.
Put $j_0=J_{D_0}(u)$ and $j_1=J_D(w)$, viewing base-field elements in the larger fields by their structure maps.
Both determinants are nonzero by the frame-change theorem w874362.
Let $\iota_i:R\to L$ be $n+1$ independent copies, and suppose

$$
g_L=\sum_J a_J\prod_i\iota_i(\varphi_{Ji})
$$

satisfies w767388 for degree $`m`$, weight exponent $c$ and base coefficient tuple $b$.
Here $a_J\in\Omega$ and $\varphi_{Ji}\in R$.
Let $\beta\in\Omega$ satisfy

$$
H_{O|_\Omega}(b)\le v_{O|_\Omega}(\beta).
$$

Choose $p=u_{i_0}$, or choose $p=1$ if the image of $u_{i_0}$ is a uniformizer of $O$.
The assertion is

$$
\frac{(\sum_J a_J\prod_i\varphi_{Ji})p^m}
{\beta^c(j_0j_1^{n+1})^m}\in O.
$$

The proof will test a sum of products in $L$ at the valuation rings specified by the diagonal theorem w534052.

First choose dual derivations for $u$ and $w$ by w846000.
The determinant comparisons with $D_0,D$ give the stated nonvanishing of $j_0,j_1$.
Use w896348 to obtain finite generation of $L/\Omega$ and a transcendence basis consisting of the images of the original fibre basis $y$ in all the copies.
Its basis property is available also for the copied basis $w$.
Join the original base basis $t$ to the copied $y$ basis.
Choose dual derivations $E$ for the copied $y$ basis over $\Omega$ and $\widetilde D$ for the joined basis over $k$.
Join the new base basis $u$ to the copied $w$ basis and choose its dual frame $D_1$ over $k$.
Finite generation of $L/k$ used in these choices follows by composition of finite generation in the tower.

Apply w534052 with the adapted combined basis $(u,w)$ and the chosen family of copies.
Let $T$ be the valuation rings of $L$ adapted to the corresponding joined basis $(u,(\iota_i(w_a)))$ at the common distinguished coordinate, with every preimage on a copy equal to $O$.
Use w883369, first with all embeddings equal to the identity of $R$, to express the desired diagonal fraction as a sum of products of fractions from $R$.
It suffices by the first assertion of w534052 to establish that the same sum of products after applying the independent embeddings belongs to every $W\in T$.
This is the exact role of the algebraic sum-of-products identity.
The proof does not specialize arbitrary elements of $L$ to $R$.

See [P.M87220 11–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87220.lean#L11-L32) and [the reading edition](../../Edition/P/AdditionalResults/S/SchemeBoundsAndCoefficientVanishing.lean#L16-L37).

Fix $W\in T$.
It is a discrete valuation over $k$ by w866873 applied to its adapted basis.
The predicate w767388 for $g_L$ applied to the original joined frame $\widetilde D$ gives an integral tuple $x$ satisfying

```math
v_W(g_L)\le H_W(b)^c\,v_W(J_{\widetilde D}(x))^m.
```

The preimage of $W$ on $\Omega$ is the preimage of $O$ on $\Omega$.
Indeed, for the copy with index zero the preimage is $O$, and that embedding fixes the coefficient field.
Consequently w373444 transports the assumption on $\beta$ to

$$
H_W(b)\le v_W(\beta).
$$

Since the left side is at least one, $\beta$ is nonzero in $L$.

The next bound is

$$
v_W(J_{D_1}(x)p)\le1.
$$

If $p=u_{i_0}$, it follows from the adapted-coordinate determinant estimate in w866873, since every coordinate of $x$ is integral at $W$.
If $p=1$, the premise says that the distinguished coordinate is a uniformizer of $O$.
The second assertion of w534052 says that every member of the frame $D_1$ preserves integral elements at $W$.
Thus all entries of the Jacobian matrix of $x$ lie in $W$.
The determinant also belongs to $W$, because it is a sum of signed products of these entries.
This proves the bound in both cases.
In particular, the second case is not obtained by applying the adapted-coordinate inequality without its distinguished-coordinate factor.

The determinant comparisons w874362, w683382 and w857491 give

$$
J_{\widetilde D}(x)
=j_0\left(\prod_i\iota_i(j_1)\right)J_{D_1}(x).
$$

Here the frame change is from the old joined basis to the new joined basis.
The tower factorization separates the base determinant, and the block-diagonal determinant identity separates the copied fibre determinants.
All factors of $j_0\prod_i\iota_i(j_1)$ are nonzero.
Substitution into the original bound for $g_L$, followed by the inequalities for $\beta$ and $J_{D_1}(x)p$, gives

$$
v_W(g_Lp^m)\le
v_W\left(\beta^c(j_0\prod_i\iota_i(j_1))^m\right).
$$

By w093269 the fraction on the independent-copy side is integral at $W$.
The identity w883369 identifies it with the required sum of products of the embedded fractions.
The first assertion of w534052 now concludes integrality of the corresponding diagonal fraction in $O$.
This proves w596958.

See [P.M87220 33–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87220.lean#L33-L50) and [the reading edition](../../Edition/P/AdditionalResults/S/SchemeBoundsAndCoefficientVanishing.lean#L38-L55).

### Constructing the inverse-height witness

The theorem w684590 fixes a finite coefficient tuple $b'$ in $\Omega$ and a natural exponent $N$.
It aims to produce a nonzero $G\in R$ and a degree $M$ such that

$$
w161820(D',M,O\mapsto H_O(b')^{-N},G)
$$

holds for the joined frame $D'$ on $R/k$.
All the coefficient maps into $R$ are understood in the height.
The exponent $N$ is prescribed and the degree $M$ is constructed.

Apply v959244 to the given tower.
It supplies $m>0$, an exponent $c$, a finite base coefficient tuple $b$ and a finite family $\psi$ in $R$.
Every member of $\psi$ satisfies the global degree-$`m`$ bound with weight one over $\Omega$.
For every number of independent copies the predicate supplies coefficients giving a sum of products with global weight $H(b)^c$ over $k$, and with nonzero diagonal sum.
Apply the forward implication of w710439 to the general-type field $\Omega/k$, using the joined tuple of base coefficients $b,b'$.
Obtain $m_1>0$ and $s\ne0$ in $\Omega$ such that

$$
w161820(D_0,m_1,O_0\mapsto H_{O_0}(b,b')^{-1},s).
$$

The two certificates are obtained before a local valuation on $R$ is chosen.
Choose a natural number $n$ with

$$
cm_1+N\le(n+1)m.
$$

This is possible because $m>0$.
Use the existence part of w896348 to obtain $n+2$ independent copies of $R$.
Equip their compositum with the induced $k$-algebra structure through $\Omega$.
The defining property of v959244 gives coefficients $a_J$ for which

$$
g_L=\sum_J a_J\prod_i\iota_i(\psi_{J(i)})
$$

has the required global bound, and

$$
\mu=\sum_J a_J\prod_i\psi_{J(i)}\ne0.
$$

The nonvanishing is asserted for the diagonal sum, not just for the sum in the independent-copy field.
Set

$$
M=m_1(n+2)m,\qquad
G=\mu^{m_1}s^{(n+1)m}.
$$

The image of $s$ in $R$ is nonzero, so $G\ne0$.
These choices do not depend on a valuation of $R$.

See [P.M87220 52–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87220.lean#L52-L64) and [the reading edition](../../Edition/P/AdditionalResults/S/SchemeBoundsAndCoefficientVanishing.lean#L57-L69).

Now fix any discrete valuation $O$ of $R$ over $k$.
Choose $\beta$ in the set consisting of $1$ and the entries of $(b,b')$ that realizes the height at the preimage $O|_\Omega$.
Existence and nonvanishing of this element follow from w549013.
Using range inclusion of the tuple $b'$ into $(b,b')$ and inequality transport w373444 gives

$$
H_O(b')\le v_O(\beta).
$$

To prove the local assertion with weight $H_O(b')^{-N}$, it is enough by w714484 to prove the local bound with weight one for $G\beta^N$.
The value $H_O(b')^N$ is positive, and its upper bound by $v_O(\beta^N)$ justifies the use of w714484.

Apply the valuation alternative w999701 to the frame $D'$ and $O$.
If every element has a degree-one local bound of weight one, w213669 gives the required bound at degree $M$.
Here $M>0$ follows from positivity of $m,m_1$ and the number of copies.
This case uses none of the adapted-basis constructions.
Otherwise obtain an adapted basis with a distinguished uniformizer.
The split-coordinate theorem w872263 gives two further alternatives, depending on whether $O$ contains the image of $\Omega$.

See [P.M87220 65–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87220.lean#L65-L72) and [the reading edition](../../Edition/P/AdditionalResults/S/SchemeBoundsAndCoefficientVanishing.lean#L70-L77).

Suppose first that $O$ contains the image of $\Omega$.
It is then a discrete valuation over $\Omega$.
The restriction identity w072722 reduces the local predicate for $D'$ to the one for the fibre frame $D$.
Each $\psi_j$ satisfies the degree-$`m`$ bound of weight one for that frame by the first part of v959244.
The finite-product rule w611169 gives the degree-$`(n+2)m`$ bound for each diagonal product of $n+2$ factors.
Since the predicate at fixed degree and weight is an $\Omega$-submodule when $O$ contains $\Omega$, the sum with coefficients $a_J$ has the same bound.
Thus $\mu$ has a local bound of degree $`(n+2)m`$ and weight one.
Raising this bound to the power $m_1$ gives degree $M$.
The additional coefficient $s^{(n+1)m}\beta^N$ lies in the image of $\Omega$, so its value is at most one.
The scalar rule therefore gives the bound for $G\beta^N$ with weight one.
This completes the first alternative of w872263.

See [P.M87220 73–78](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87220.lean#L73-L78) and [the reading edition](../../Edition/P/AdditionalResults/S/SchemeBoundsAndCoefficientVanishing.lean#L78-L83).

In the remaining alternative, the split-coordinate theorem supplies a combined adapted basis $(u,w)$ for $O$ with distinguished base index $i_0$.
The base tuple $u$ is adapted for the preimage on $\Omega$, and its distinguished entry is a uniformizer there.
The fibre tuple $w$ is a transcendence basis over $\Omega$.
Take their dual frames and use the determinant comparisons to obtain nonzero

$$
j_0=J_{D_0}(u),\qquad j_1=J_D(w).
$$

As before base quantities are mapped into $R$.

The base witness for $s$ can now be evaluated using w931621, since the distinguished coordinate is a uniformizer of the preimage valuation ring on $\Omega$.
Its adapted-basis form of the local predicate gives

$$
v_{O|_\Omega}(s)\le H_{O|_\Omega}(b,b')^{-1}v_{O|_\Omega}(j_0)^{m_1}.
$$

The selected $\beta$ realizes the height on the right.
Multiplying by its value and transporting the inequality from $\Omega$ to $R$ by v888293 gives

$$
\beta s/j_0^{m_1}\in O.
$$

The quotient criterion applies because $j_0\ne0$.
Also $1/\beta\in O$: its value in $O$ is at most one, by the height comparison and $H_O(b')\ge1$.
These are the second and fourth integral factors needed for w075181.

The first integral factor comes from w596958 applied to the chosen $n+2$ copies and to the diagonal sum $\mu$.
Its height assumption on $b$ follows from the height realization on the enlarged tuple $(b,b')$.
After replacing the parameter $n$ in that lemma by $n+1$, it gives

$$
\frac{\mu p^m}{\beta^c(j_0j_1^{n+2})^m}\in O
$$

for either of the admissible choices of $p$.
The tower determinant factorization w683382 in the joined field gives $J_{D'}((u,w))=j_0j_1$.
There are two cases for the image of $u_{i_0}$ in $R$.
If it is a uniformizer of $O$, choose $p=1$ and $J=J_{D'}((u,w))$.
The third integral factor for w075181, with its parameter $n$ replaced by $n+1$, becomes

$$
(j_0j_1)^{n+2}/J^{n+2}=1.
$$

The tuple $(u,w)$ is integral and its determinant is nonzero.
If it is not a uniformizer of $O$, choose $p=u_{i_0}$.
Apply w444202 to $(u,w)$ with the original parameter $n$.
It supplies an integral tuple $u'$ with determinant $J=J_{D'}(u')\ne0$ and

$$
(j_0j_1)^{n+2}/(J^{n+2}p)\in O.
$$

This is precisely the third factor required in that case.
The element $p$ is nonzero by independence of the combined adapted basis.
The two cases distinguish uniformizer status in $O$ from uniformizer status in its preimage on $\Omega$; the latter alone would not justify choosing $p=1$.

In both cases apply w075181 with parameter $n+1$ in place of $n$.
Its exponent inequality is the previously chosen $cm_1+N\le(n+1)m$.
The resulting integral fraction is

$$
\frac{\mu^{m_1}s^{(n+1)m}\beta^N}{J^{m_1(n+2)m}}
=\frac{G\beta^N}{J^M}\in O.
$$

The tuple defining $J$ is integral and $J\ne0$.
The lemma w373776 makes this an instance of the local predicate for $G\beta^N$ at degree $M$ with weight one.
Applying w714484 removes the factor $\beta^N$ as explained above.
This proves the prescribed inverse-height bound at every discrete valuation over $k$ and finishes w684590.

See [P.M87220 79–99](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87220.lean#L79-L99) and [the reading edition](../../Edition/P/AdditionalResults/S/SchemeBoundsAndCoefficientVanishing.lean#L84-L104).

### A common positive-degree certificate for the basis coordinates

The next theorem v122109 in P.M87220 is a different declaration from v122109 in P.M05169.
Here the source needs a finite tuple $b'$ in $\Omega$ containing the base transcendence-basis entries, numbers $e>0,c$, and a nonzero element $\theta\in R$ such that

```math
w161820(D',e,O\mapsto H_O(b')^c,\theta f)
\qquad(f\in\{1\}\cup\operatorname{range}(y)).
```

It is a positive-height estimate, complementary to the inverse-height witness just constructed.

Apply the model certificate theorem w811516 to $R/\Omega$ with its fibre frame.
Obtain the family $x$ of model generators, the nonzero $\theta$, a positive degree $e$, and the additional certificate parameter.
The model certificate includes every element of $`\{1\}\cup\operatorname{range}(y)`$ in the range of $x$.
Apply the initialization theorem w230445 to this certificate with parameters $a=1$ and $w=0$, and with the full submodule w467740 at these parameters.
At $a=1,w=0$ this submodule is the product of the span of $\theta$ and the span of the model generators $x_j$.
It contains $\theta x_j$ for every $j$.
The initialization theorem provides a finite family $g_i$ spanning that submodule and a finite coefficient tuple $b$ containing the base basis $t$.
It also supplies the copied-product predicate for any finite index type, at degree $e$.

Choose the index type Unit and use the identity embedding $R\to R$ as its only copy.
Its independent-compositum condition holds: the field range of the identity is top, and the transcendence-degree equality uses cardinality one.
For this one-copy family the initialization theorem supplies an exponent $c$ and the global bounds for every $g_i$ after identifying the joined index type with the original sum type of the base and fibre coordinates.
The equivalence $\tau\oplus(\mathrm{Unit}\times\kappa)\simeq\tau\oplus\kappa$ transports the original frame by w854504.
Then w909141 transports the local predicate back to $D'$.
The single-factor product under the identity embedding is $g_i$ itself.
Thus every $g_i$ has degree $e$ and weight $H_O(b)^c$ at every discrete valuation over $k$.

For each $j$, express $\theta x_j$ as

$$
\theta x_j=\sum_i a_{ji}g_i,\qquad a_{ji}\in\Omega.
$$

The coefficients exist because the span of the $g_i$ equals the stated submodule and $\theta x_j$ belongs to it.
Choose such coefficients for every model generator.
Define the enlarged tuple $b'$ to be the concatenation of $b$ and all coefficients $a_{ji}$ indexed by the finite product of the two generator index types.
It still contains the base basis entries $t$.
The output exponent is $c+1$.
For $`f\in\{1\}\cup\operatorname{range}(y)`$ choose $j$ with $f=x_j$ from the model certificate.
At any discrete valuation over $k$, the bound for $g_i$ may be multiplied by $a_{ji}$ using the scalar rule.
The value of each coefficient is at most $H_O(b')$, and $H_O(b)\le H_O(b')$ by range inclusion.
Consequently the new weight is bounded above by $H_O(b')^{c+1}$.
All the summands have the same degree $e$ and the enlarged weight.
The local submodule of w404386 over $k$ is closed under finite sums.
The expansion for $\theta x_j$ therefore gives the asserted common bound.
The output element $\theta$ and the positive degree $e$ are inherited from the model certificate.
The proof needs no new general-type hypothesis over $k$ for this construction.

See [P.M87220 101–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87220.lean#L101-L129) and [the reading edition](../../Edition/P/AdditionalResults/S/SchemeBoundsAndCoefficientVanishing.lean#L106-L134).

### The final cancellation of the height

The theorem w636031 assembles w066221.
Choose a dual frame $D_0$ for the base basis $t$ and a dual frame $D'$ for the joined basis $(t,y)$, using w846000 and finite generation in the tower.
From the preceding positive-degree certificate obtain $b',e,c,\theta$, with $t$ contained in the range of $b'$, $e>0$ and $\theta\ne0$.
Use w684590 with the same tuple $b'$ and prescribed exponent $N=c+1$.
It gives $M,G$ with $G\ne0$ and the inverse-height bound of exponent $c+1$.
The desired final element is $G\theta$, which is nonzero, and the final degree is $M+e>0$.
The joined basis is a transcendence basis of $R/k$.
In particular $R$ is algebraic over the field it generates.
The reverse implication of the witness criterion w710439 can therefore be applied once the final global inverse-height estimate for the joined tuple has been verified.

Fix a discrete valuation $O$ over $k$.
Choose $\beta$ realizing the height of the joined basis $(t,y)$, with $\beta$ equal either to one or to an entry of that basis.
Write $H=H_O(b')$.
The positive and negative certificates combine by the multiplication rule to show, for each $`f\in\{1\}\cup\operatorname{range}(y)`$,

$$
P_O(D',M+e,G\theta f,H^{-1}).
$$

Indeed the product of the weights is $(H^{c+1})^{-1}H^c=H^{-1}$.
For any $a\in R$ with $v_O(a)\le H$, multiply this predicate by $a$.
Since $H>0$, its resulting weight is at most one.
Thus

$$
P_O(D',M+e,G\theta (af),1)
$$

holds for such $a$ and $f$.

The proof applies this last assertion to the chosen height-realizing $\beta$.
If $\beta=1$, take $a=1$ and $f=1$.
If $\beta$ is a base-basis entry, it belongs to the range of $b'$ and hence has value at most $H$.
Take $a=\beta$ and $f=1$.
If $\beta$ is a fibre-basis entry, take $a=1$ and $f=\beta$.
In every case $v_O(1)\le H$ and the indicated $f$ belongs to the required set.
Therefore $G\theta\beta$ has a degree-$`(M+e)`$ bound with weight one.
The value of $\beta$ is the height of $(t,y)$, which is positive.
Use w714484 to remove $\beta$ and obtain the local weight equal to the inverse of that height.

Since the valuation $O$ was arbitrary, this is the global predicate w161820 for $G\theta$ with the joined-basis inverse-height weight.
The hypotheses of the reverse implication in w710439 have all been met.
It yields general type of $R/k$.
This is the conclusion of w066221, used as an input to the earlier abstract tower reduction in P.M08753.
The construction of the two nonzero witnesses precedes the choice of valuation; only the local height-realizing coefficient and the integral tuple witnessing the local determinant inequality vary with the valuation.
Thus the proof establishes the uniform global certificate required by the original criterion.

See [P.M87220 131–150](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87220.lean#L131-L150) and [the reading edition](../../Edition/P/AdditionalResults/S/SchemeBoundsAndCoefficientVanishing.lean#L136-L155).

---

Previous · [From heights to one equation](HeightDichotomy.md)

Next · [Field embeddings and specialization](Specialization.md)
