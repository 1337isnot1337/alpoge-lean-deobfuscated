# The local Jacobian estimate

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## The local Jacobian bound: separation, a unit derivative, and integral derivations

The local comparison used below is w931621, stated at [P.M32657 56–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L56-L59) ([reading](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L62-L65)).
It is a theorem about the determinant of a derivation frame at an arbitrary
relative discrete valuation, not a claim that the entries of the original
frame are integral at every place.
In the adapted uniformizer case it identifies the existential determinant
bound with a single determinant of an adapted tuple.
It also supplies the sum, product and scalar rules for that bound.
The proof in [P.M07799 9–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07799.lean#L9-L69) ([reading](../../Edition/P/AdditionalResults/D/DerivationValuationBoundAssembly.lean#L14-L74)) uses the derivation extension theorem w951829,
assembled at [P.M70540 8–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70540.lean#L8-L17) ([reading](../../Edition/P/AdditionalResults/S/ShiftDerivationAssembly.lean#L14-L23)), which in turn uses local separation and
monogenicity w494866 from [P.M97045 8–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97045.lean#L8-L35) ([reading](../../Edition/P/AdditionalResults/D/DerivationExtensionFromCoordinates.lean#L14-L41)) and the simple étale-type
derivation theorem w584885.
The four inputs are assembled in P.M30292 lines 66–68 and 74.
We trace the local statements first; the previously discussed
adapted-basis theorem w866873 remains an input.

Write $v$ for the multiplicative valuation of a valuation subring $O$ of $K$.
The inequality $v(a)\le 1$ expresses membership in $O$,
and $v(a)=1$ means that $a$ is a unit there.
For an adapted tuple $u$ over $k$ with distinguished index $i$,
the hypotheses include $v(u_i)<1$ and
$v(P(u))=1$ for every nonzero polynomial $P$ over $k$
not involving $X_i$.
The uniformizer hypothesis w369767 additionally requires $u_i\ne0$
and $v(a)\le v(u_i)$ for all $a$ with $v(a)<1$.
The latter hypothesis is used only where the proof needs a generator
of the least positive additive order.
See [P.M32657 22–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L22-L27) ([reading](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L28-L33)) for these definitions, including the precise
unit-derivative and preservation predicates.

### A valuation on the rational coordinate field

The preliminary polynomial arguments are in [P.M58644 16–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58644.lean#L16-L55) ([reading](../../Edition/P/AdditionalResults/A/AdaptedBasisValuations.lean#L22-L61)).
A constant $c=0$ maps into $O$ automatically.
If $c\ne0$, the constant polynomial $C(c)$ does not involve $X_i$,
so its value has valuation one.
For $j=i$ the distinguished-coordinate inequality puts $u_j$ in $O$.
For $j\ne i$ the nonzero polynomial $X_j$ avoids $X_i$,
giving valuation one at $u_j$.
Thus all coefficients from $k$ and all coordinates lie in the ring.
The induction on multivariate polynomials uses the constant case,
closure under addition and multiplication by a variable.
It proves $P(u)\in O$ for every $P$, not just the polynomials
in the adaptedness hypothesis.
In particular

$$
v(u_iP(u))\le v(u_i)<1.
$$

This is the lemma small in lines 38–41.

For a polynomial not divisible by $X_i$, the remainder after removing
all monomials divisible by $X_i$ is nonzero.
It has no $i$ in its variable support: a monomial with positive $i$-exponent
has coefficient zero in that remainder.
Writing $P=X_iQ+R$ accordingly gives $v(R(u))=1$ and
$v(u_iQ(u))<1$.
The strict ultrametric comparison implies $v(P(u))=1$
(lines 42–47, original v791575).
This conclusion applies even when $P$ involves $X_i$,
provided it is not divisible by $X_i$.

For a nonzero polynomial $P$, factor out the largest power of $X_i$,
writing $P=X_i^m Q$ with $X_i\nmid Q$.
If $u_i\ne0$, then $u_i^mQ(u)\ne0$ by the preceding unit calculation.
Consequently no nonzero polynomial relation holds on the tuple.
This proves algebraic independence in lines 49–55.
It does not use algebraic independence as an extra hypothesis
of that preliminary lemma.

The related lemma v121985 in [P.M24944 170–179](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L170-L179) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L176-L185)) makes the exponent
independent of the valuation ring.
Given $P\ne0$, take the maximal power of $X_i$ dividing the polynomial
before choosing $O$.
For any $O$ satisfying coefficient membership, coordinate membership
and the two adapted evaluation conditions, the same decomposition gives

$$
v(P(u))=v(u_i)^m.
$$

Indeed, the remainder of $Q$ is nonzero and avoids $X_i$.
Its value is a unit; the divisible part has valuation strictly less
than one because all polynomial evaluations lie in $O$.
The strict sum formula and multiplicativity give the asserted equality.
No nonzero condition on $u_i$ is needed to state this last polynomial
identity; it is needed later when the values are compared through division.

Put $F=k(u_j:j\in\sigma)$, the intermediate field generated by the tuple.
If $O'$ has the same adapted tuple and distinguished index,
the restriction of $O$ to $F$ is contained in the restriction of $O'$.
Here is the comparison in [P.M97045 21–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97045.lean#L21-L35) ([reading](../../Edition/P/AdditionalResults/D/DerivationExtensionFromCoordinates.lean#L27-L41)).
For an element of $F$ lying in $O$, choose polynomials $A,B$ so that
it is the evaluation of $A$ divided by the evaluation of $B$.
The proof treats $A=0$ and $B=0$ separately.
In Lean division by zero is zero, so these cases require no
comparison of positive values.
In the other cases choose the exponents $p,q$ in the polynomial lemma
for $A$ and $B$, respectively.
They depend on the polynomials, not on the ring.
Since $u$ is a transcendence basis, $u_i\ne0$.
For the valuation $v$ the membership inequality is

$$
v(u_i)^p/v(u_i)^q\le1.
$$

The base is strictly between zero and one, so this implies $q\le p$.
At $O'$ the polynomial equalities have the very same exponents,
and $v'(u_i)<1$.
Therefore $v'(u_i)^p\le v'(u_i)^q$ and the rational expression
belongs to $O'$.
Only the inclusion is needed in the assembly.
The argument does not compare values belonging to different value groups.

### Residue primitive elements and the derivative criterion

The local separation result uses a finite algebra over a valuation ring.
First take commutative rings $R,B$, with $B$ finite as an $R$-module,
and a maximal ideal $P$ of $B$ such that no nonzero natural integer
has image in $P$.
For $h\notin P$, original v418731 in [P.M24944 9–34](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L9-L34) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L15-L40))
constructs $\beta\in B$ with the following property.
Every $\theta$ congruent to $h\beta$ modulo $P$ is nonzero modulo $P$,
its residue generates the residue field over $R/(P\cap R)$,
and there is a polynomial $G\in R[X]$ such that

$$
G(\theta)\in P,\qquad G'(\theta)\notin P.
$$

More precisely the generation clause is
$\forall b\in B\ \exists g\in R[X]\ (b-g(\theta)\in P)$.
This formulation matters when the congruence is changed later.

The contraction $P\cap R$ is maximal because of finiteness.
Both quotient fields have characteristic zero.
For the first quotient this follows by applying the integer hypothesis
to the kernel of the quotient map; for the smaller field it follows
from the injection into the first.
The finite extension is therefore separable and has a primitive element.
If the primitive element chosen by the theorem is zero, the extension
is already trivial and one can replace it by one.
Write $\alpha$ for the resulting nonzero primitive element of $B/P$.
Lift $\alpha/\bar h$ along the surjective quotient map to obtain $\beta$.
If $\theta-h\beta\in P$, then $\bar\theta=\alpha$,
as $\bar h\ne0$.
For any polynomial $g$ over $R$, the evaluation followed by reduction
equals evaluation at $\alpha$ of the polynomial with reduced coefficients.
In particular evaluation and formal differentiation can both be
computed with the lifted polynomial because coefficient reduction
commutes with differentiation.

The minimal polynomial of $\alpha$ over the smaller residue field
has a root at $\alpha$ and its derivative there is nonzero by separability.
Lift that polynomial coefficientwise to $R[X]$.
The two residue conditions give the required $G$.
For any $b$, the residue $\bar b$ belongs to the field generated by $\alpha$.
As $\alpha$ is algebraic, this field is also the polynomial algebra
generated by $\alpha$.
Choose a polynomial representing $\bar b$ and lift its coefficients.
The resulting $b-g(\theta)$ lies in $P$.
This completes the three assertions without assuming that $\theta$
already generates the fraction field of $B$.

The next lemma, w453116 in [P.M24944 36–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L36-L56) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L42-L62)), turns the derivative condition
for a polynomial vanishing only modulo $P$ into the corresponding
condition for a polynomial $\chi$ generating the exact evaluation kernel.
Here $P$ need only be prime.
Its hypotheses include $\theta\notin P$, the image of $u\in R$ in $P$,
and the divisibility condition

$$
u\mid\theta b\qquad(b\in P).
$$

In divisibilities and evaluations here the image of $R$ in $B$ is understood.
Every $b\in B$ must be congruent modulo $P$ to a polynomial in $\theta$;
a single exponent $r$ must satisfy $u^r b\in R[\theta]$
for every $b\in B$.
Finally the exact kernel of evaluation is the set of multiples of $\chi$,
and a polynomial $G$ with the two residue conditions is supplied.

The proof first shows, for every $j$ and every $b$, that

$$
\theta^j b=q(\theta)+u^j b'
$$

for some polynomial $q$ and some $b'\in B$.
For $j=0$ take $q=0,b'=b$.
At the successor stage choose $w$ with $b'-w(\theta)\in P$.
Divisibility gives $\theta(b'-w(\theta))=u y$.
Multiplying the induction equality by $\theta$ now gives the same
statement at $j+1$ with the polynomial
$Xq+C(u)^j Xw$ and the remaining coefficient $y$.
This proves the iteration independently of the conductor exponent.

Apply divisibility to $G(\theta)\in P$ to write
$\theta G(\theta)=u y$.
Use the iteration at $j=r$ on $y$.
Replace $u^r b'$ by $q'(\theta)$ using the single conductor exponent.
Combining the equalities gives

$$
\theta^{r+1}G(\theta)=u(q(\theta)+q'(\theta)).
$$

Therefore

$$
X^{r+1}G-C(u)(q+q')=\chi W
$$

for some $W\in R[X]$, by the exact kernel hypothesis.
Differentiate the identity and evaluate at $\theta$.
The term containing $\chi(\theta)$ is zero,
and the terms containing $u$ or $G(\theta)$ lie in $P$.
If $\chi'(\theta)$ belonged to $P$, the equality would then give
$\theta^{r+1}G'(\theta)\in P$.
Primality and $\theta\notin P$ would force $G'(\theta)\in P$,
contrary to the hypothesis.
Thus $\chi'(\theta)\notin P$.
The argument proves this for the exact kernel generator,
not for every polynomial with root $\theta$.

### Localization at the distinguished prime

We now work with a finite field extension $K/F$ in characteristic zero,
a discrete valuation subring $O$ of $K$, and a nonzero $u\in F$
whose image has valuation less than one.
Set $R=O\cap F$, with intersection understood as comap.
The well-founded divisibility lemma v004607 in [P.M24944 60–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L60-L68) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L66-L74))
uses the ring injection $R\to O$.
This injection preserves nonunits because it reflects units.
If the image of $x\in R$ has an inverse in $O$, that inverse is the image of
$x^{-1}\in F$, so $x^{-1}$ belongs to $R$.
Nonzero elements remain nonzero.
Thus strict divisibility in $R$ maps to strict divisibility in $O$.
Well-foundedness in the discrete valuation ring $O$ pulls back to $R$.
This is why the proof can use the valuation-ring structure
and principal-ideal result for $R$.

The localization lemma w219048 in [P.M24944 69–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L69-L80) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L75-L86))
takes a Dedekind domain $B$ with fraction field $K$,
embedded in a valuation ring $O$, and a nonzero element of $B$
whose value is less than one.
It contracts the maximal ideal of $O$ to a prime $P$ of $B$.
By the valuation characterization of units,

$$
b\notin P\quad\Longleftrightarrow\quad v(b)=1.
$$

The element of small valuation proves that $P$ is nonzero,
hence $P$ is maximal.
For each $x\in K$ the resulting membership criterion is

$$
x\in O\quad\Longleftrightarrow\quad
\exists a,s\in B,\ s\notin P,\ xs=a.
$$

The proof uses the height-one-prime fraction alternative in a Dedekind
domain. If its first orientation already provides a denominator
outside $P$, use that representation.
In the other orientation it gives $x a=s$ with $s\notin P$.
When $x\in O$, multiplicativity and $v(a)\le1$ imply
$1=v(s)=v(x)v(a)\le v(a)\le1$.
Thus $a\notin P$, so the second orientation also gives the required
representation.
Conversely, multiplying the valuation of $x$ by the value one
of the denominator shows $v(x)=v(a)\le1$.
The result identifies $O$ as the localization in this precise sense.

For the integral closure $B$ of $R$ in $K$ the proof uses the finite
integral-closure and Dedekind-domain theorems.
Its fraction field is $K$.
If another valuation ring $O'$ contains the image of $R$,
it contains all of $B$:
an element integral over $R$ is integral over $O'$,
and $O'$ is integrally closed in its fraction field.
This argument in [P.M24944 126–136](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L126-L136) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L132-L142)) is important for applying
the localization result to a second ring with the same base restriction.

Write $w$ for the element of $R$ represented by $u$.
The principal ideal generated by its image in $B$ is nonzero
and is contained in the distinguished maximal ideal $P$.
Factor its maximal power of $P$:

$$
(w)=P^e Q,\qquad P\nmid Q.
$$

The proof chooses $h\in Q$ with $h\notin P$ using the fact that
$Q$ is not contained in $P$ (lines 137–143).
In particular $h$ is integral over $R$ and $v(h)=1$.
For any valuation ring $O'$ containing $R$ at which $w$ has value
less than one, localize $B$ at its corresponding nonzero prime $P'$.
Since $(w)\subseteq P'$, primality of $P'$ gives
$P^e\subseteq P'$ or $Q\subseteq P'$.
In the first alternative $P\subseteq P'$; maximality gives equality.
The two localization membership criteria then identify $O'=O$.
In the other alternative $h\in P'$, so its valuation at $O'$
is strictly less than one.
This proves the first conclusion of top in [P.M24944 121–149](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L121-L149) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L127-L155)).
The one element $h$ separates the distinguished ring from all other
rings in the specified class.
There is no assertion about valuation rings where $w$ has value one.

For the primitive-element conclusion the proof assumes additionally
that the value of every element of value less than one is at most
$v(w)$, and every nonzero natural integer has value one.
For $b\in P$, this implies $v(b)\le v(w)$.
Hence $b/w\in O$.
The localization criterion gives $a,s\in B$ with $s\notin P$
and $aw=bs$.
The lemma w550994 in [P.M24944 82–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L82-L86) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L88-L92)) now implies $w\mid h b$:
from $bs\in(w)=P^e Q$ one obtains $bs\in P^e$,
and $s\notin P$ implies $b\in P^e$.
As $h\in Q$, the product $hb$ lies in $(w)$.
This is the required simultaneous divisibility at the distinguished prime.

### Choosing a primitive generator without changing its residue

The residue primitive-element construction can now be applied to $h$.
Its integer hypothesis follows from the value-one hypothesis on
nonzero natural integers and the characterization of $P$.
It gives $\beta$ so that every lift of the residue of $h\beta$
has the three residue properties above.

The proof must choose such a lift that generates $K$ over $F$,
not merely one that generates the residue field.
The lemma gen in [P.M24944 91–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L91-L103) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L97-L109)) works with any $x\in B$ and
nonzero $w\in R$.
Take a primitive element $\gamma$ of $K/F$.
There are only finitely many intermediate fields of this finite
simple separable extension.
Choose a nonzero $c\in R$ so that $c\gamma$ is integral over $R$,
and lift this element to $y\in B$.
Consider the fields generated by the images of
$x+w m y$ for natural integers $m$.
Two distinct integers $i,j$ give the same intermediate field.
Both elements lie in that field, so their difference
$(i-j)wc\gamma$ lies in it.
The scalar $(i-j)wc$ is nonzero in $F$,
and division by it shows that $\gamma$ lies in the field.
It must therefore be the whole of $K$.
Taking $i y$ as the correction proves the lemma.
This uses characteristic zero to ensure $i-j\ne0$.

Apply the lemma at $x=h\beta$ to choose
$\theta=h\beta+w y$ generating $K$.
The correction belongs to $P$, so $\theta$ retains the residue
properties given by $\beta$.
In addition $w\mid\theta b$ for each $b\in P$:
the term $h\beta b$ is divisible by $w$ by the preceding result,
and $w y b$ is explicitly divisible by $w$.
See [P.M24944 150–163](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L150-L163) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L156-L169)).
All the divisibility and residue hypotheses of the derivative
criterion have now been supplied except the exact kernel and conductor.

The conductor lemma w768951 in [P.M24944 104–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L104-L118) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L110-L124))
takes such an integral primitive generator $\theta$ and a nonunit
$w$ of $R$.
Every element of $B$ is integral over $R$.
The minimal polynomial $\mu$ of $\theta$ over $R$
generates the exact evaluation kernel, by the minimal-polynomial
divisibility theorem over an integrally closed domain.
The remaining assertion is that for some fixed $r$ and every $b\in B$,

$$
w^r b=q(\theta)\qquad(q\in R[X]).
$$

Use the power basis of $K/F$ associated to $\theta$.
The discriminant of that basis is integral over $R$ and nonzero.
It therefore comes from a nonzero element $d$ of $R$.
The finite multiplicity theorem for a nonunit $w$ gives an integer $r$
such that $w^{r+1}$ does not divide $d$.
Total divisibility in the valuation ring then gives
$d\mid w^{r+1}$.
The discriminant-times-integral-element theorem puts
$d b'$ in the algebra $R[\theta]$ for every integral $b'$.
Write $w^{r+1}=d a$ in $R$, and apply that theorem to $b'=a b$.
It follows that $w^{r+1}b$ is a polynomial evaluation.
The exponent returned in the source is $r+1$, and it works
uniformly for all $b$, not just a finite tuple.
This also explains why a discriminant need not itself be a unit.

Return to top, lines 164–168.
The element $w$ is a nonunit since its image lies in the proper
maximal ideal $P$.
The conductor and exact kernel just proved allow application
of w453116 with $\chi$ equal to the minimal polynomial over $R$.
It follows that the derivative of this polynomial at $\theta$
does not belong to $P$.
Map its coefficients to $F$.
The resulting polynomial is monic, vanishes at $\theta$,
has coefficients with image in $O$, and has derivative of value one.
The image of $\theta$ generates $K$ over $F$.
These are precisely the second conclusion of
[P.M24944 121–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M24944.lean#L121-L168) ([reading](../../Edition/P/AdditionalResults/P/PrimitiveElementsAtDiscreteValuations.lean#L127-L174)).
In particular the proof obtains a unit derivative at the selected place,
not necessarily an integral power basis for the entire closure.

To package the result for an adapted tuple, return to
[P.M97045 8–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M97045.lean#L8-L20) ([reading](../../Edition/P/AdditionalResults/D/DerivationExtensionFromCoordinates.lean#L14-L26)).
The theorem w866873 supplies a discrete valuation ring and coordinate
membership. Finite generation of $K/k$ together with algebraicity over
$F=k(u)$ implies that $K/F$ is finite.
Characteristic zero passes to $F$.
The value-one condition for nonzero integers is the adaptedness test
on the constant polynomial with that integer as coefficient.
The nonzero distinguished coordinate belongs to $F$.
The primitive-element theorem top therefore applies.
For its separation clause the inclusion of restrictions at other
adapted places is exactly the rational-coordinate calculation already
proved above; the small-value condition is part of adaptedness.
For its primitive-element clause use the maximum-small-value part
of the uniformizer hypothesis.
This proves w420516, the full statement w494866.
The two conclusions have distinct hypotheses: separation requires
adaptedness only, while the unit-derivative generator requires the
distinguished coordinate to satisfy the uniformizer condition.

### Extending derivations on an étale-type simple extension

The second input is proved in [P.M19253 9–146](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19253.lean#L9-L146) ([reading](../../Edition/P/AdditionalResults/E/EtaleValuationIntegrality.lean#L15-L152)).
Here $K/k$ is a field extension and $\delta$ is a derivation over
$\mathbb Z$.
In particular it need not annihilate the image of $k$.
Suppose $\theta$ has a monic polynomial $\chi$ over $k$
whose coefficients have images in $O$,
with $\chi(\theta)=0$ and $v(\chi'(\theta))=1$.
Assume that $\delta$ carries into $O$ every element of the image of $k$
that belongs to $O$.
The goal is $\delta(a)\in O$ for every $a\in k(\theta)\cap O$.
The proof must handle $a$ without assuming it is integral over $O\cap k$;
it cannot simply express $a$ as an integral polynomial in $\theta$.

Two elementary steps start the proof.
If $v(s)=1$ and $sx\in O$, then $v(sx)=v(x)\le1$,
so $x\in O$ (v791575, lines 9–11).
If a coefficient ring $A$ maps into $O$ and an element is integral
over $A$, map its monic relation to $O$.
It is then integral over $O$ and belongs to $O$ by integral closedness
(w566179, lines 13–18).
Neither step uses the discreteness of the valuation.

The polynomial normalization lemma v418731 in
[P.M19253 69–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19253.lean#L69-L85) ([reading](../../Edition/P/AdditionalResults/E/EtaleValuationIntegrality.lean#L75-L91)) starts with an element $a$ algebraic over $k$.
Choose a nonzero polynomial $P\in k[X]$ vanishing at $a$.
Among its finite nonempty support choose an index with maximum
coefficient valuation. Its coefficient is nonzero.
Divide every coefficient by that coefficient.
All normalized coefficients have valuation at most one,
and the selected coefficient is exactly one.
They therefore lift to $A=O\cap k$.
The polynomial obtained by lifting still vanishes at $a$,
and it has a coefficient equal to one in $A$.
The normalization is by a coefficient of maximum valuation,
not necessarily by the leading coefficient.
The lemma does not assert that this polynomial is monic.

The unit-scaling lemma w348245 in [P.M19253 20–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19253.lean#L20-L53) ([reading](../../Edition/P/AdditionalResults/E/EtaleValuationIntegrality.lean#L26-L59))
is needed to replace $a$ by an integral multiple in a subalgebra.
Let a ring $B$ map into $O$, let $a\in O$,
and suppose for every $c\in B$ that integrality over $B$
of $c a$ implies that $c a$ is in the image of $B$.
Given a polynomial over $B$ of degree at most $n$
vanishing at $a$ and with one coefficient of value one,
the lemma proves that $s a$ belongs to the image of $B$
for some $s\in B$ of value one.
It is an induction on the degree bound.
For $n=0$ a constant polynomial relation with a unit coefficient
is impossible: if the selected index is zero the relation contradicts
the value-one condition, and otherwise its coefficient is zero.
At the successor stage, if the actual degree is smaller than $n+1$,
apply induction directly.

Otherwise let $c$ be the leading coefficient.
The vanishing relation gives integrality of $c a$ over $B$
by the integral-leading-coefficient lemma.
By the hypothesis on $B$ choose $b\in B$ representing $c a$.
As $B$ maps into $O$, $v(c)\le1$.
If $v(c)=1$ we have the desired pair $s=c$ and $b$.
If $v(c)<1$, then $v(b)=v(c)v(a)<1$.
Replace the polynomial $P$ by

$$
P-cX^{n+1}+bX^n.
$$

The highest coefficient cancels, and the evaluation remains zero
because $b$ represents $c a$.
The original unit coefficient cannot have been the leading coefficient.
If its index is not $n$, it is unchanged.
If its index is $n$, its sum with $b$ has value one by the
strict ultrametric comparison.
The modified polynomial thus has degree at most $n$ and still has
a unit coefficient, so induction gives the result.
This argument never requires a unit leading coefficient
in the original polynomial.

The evaluation-and-derivation lemma ev in [P.M19253 55–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19253.lean#L55-L67) ([reading](../../Edition/P/AdditionalResults/E/EtaleValuationIntegrality.lean#L61-L73))
takes $\theta\in O$ and a ring $A$ whose elements and derivatives
have image in $O$.
For each $g\in A[X]$ it proves simultaneously

$$
g(\theta)\in O,\qquad
\delta(g(\theta))-g'(\theta)\delta(\theta)\in O.
$$

For sums use the two induction hypotheses and closure under addition.
For a monomial $cX^n$, the product and power rules give the second
expression as $\theta^n\delta(c)$.
The coefficient and $\theta$ belong to $O$, so both conditions hold.
There is no assumption here that $\delta(\theta)\in O$;
that is what the next step establishes.

In the main lemma v044035 first put $A=O\cap k$.
The element $a$ is algebraic over $k$ because it lies in $k(\theta)$
and $\theta$ is integral over $k$.
Apply the normalization lemma to obtain a relation for $a$
over $A$ with a coefficient one.
Lift $\chi$ to a monic polynomial $\chi_0\in A[X]$.
Let $\mu$ be the minimal polynomial of $\theta$ over $k$.
It divides $\chi$, say $\chi=\mu q$.
Both $\mu$ and $q$ are monic.
The integral-coefficient-of-monic-divisor theorem shows that their
coefficients are integral over $A$ and hence belong to $A$.
Lift them to polynomials $\mu_0,q_0$ in $A[X]$.
These constructions are in lines 90–106.

The relation $\chi_0(\theta)=0$ shows $\theta\in O$.
Apply ev to $\chi_0$.
Its derivative expression reduces to
$-\chi'(\theta)\delta(\theta)\in O$.
Since $\chi'(\theta)$ has value one, unit cancellation proves
$\delta(\theta)\in O$.
Return to ev for an arbitrary polynomial over $A$ and add
$g'(\theta)\delta(\theta)\in O$ to its second conclusion.
It follows that $\delta(g(\theta))\in O$ for every $g\in A[X]$
(lines 107–117).
At the root $\theta$, differentiating $\chi=\mu q$ yields

$$
\chi'(\theta)=\mu'(\theta)q(\theta).
$$

Both factors lie in $O$ by their lifts to $A[X]$.
The product has valuation one, so $v(\mu'(\theta))=1$.
This argument in lines 118–122 transfers the unit derivative
to the exact minimal polynomial without assuming $\chi=\mu$.

Let $\psi:k[X]\to K$ be evaluation at $\theta$, viewed as an $A$-algebra map.
Its range is $k(\theta)$ because $\theta$ is algebraic.
In particular $a$ lies in the range.
Form

$$
B=\operatorname{integralClosure}_K(A)\cap\operatorname{range}(\psi)
$$

as a subalgebra of $K$.
Every element of $B$ is integral over $A$.
For $y\in B$, the integral-element derivative-multiple theorem
used at lines 131–134 gives a polynomial $g\in k[X]$
with coefficients integral over $A$ and

$$
g(\theta)=\mu'(\theta)y.
$$

The exact kernel of $\psi$ is $(\mu)$, by the minimal-polynomial
divisibility theorem.
Integral closedness of $A$ lifts $g$ to $A[X]$.
The previous evaluation argument now gives
$\delta(\mu'(\theta)y)\in O$ for every $y\in B$.
This is the property G in lines 130–138.
It does not yet say that $\delta(y)$ itself belongs to $O$.

Each element of $B$ belongs to $O$ by integral closedness of $O$.
If $c\in B$ and $c a$ is integral over $B$, transitivity
makes it integral over $A$; also $c a$ belongs to the range of $\psi$.
Therefore $c a\in B$.
Apply the unit-scaling lemma over $B$ to the normalized polynomial
for $a$, mapped from $A[X]$ to $B[X]$.
Its evaluation remains zero and the coefficient equal to one
remains equal to one.
It yields $s,b\in B$ with $v(s)=1$ and $b=s a$.
Using property G for $b$ and $s$ separately gives

```math
\delta(\mu'(\theta)b)-a\,\delta(\mu'(\theta)s)\in O,
```

since $a\in O$.
Substitute $b=s a$ and apply the product rule.
The expression is exactly $`\mu'(\theta)s\,\delta(a)`$.
The multiplier has valuation one, as both factors do.
Unit cancellation gives $\delta(a)\in O$.
This is the final argument in lines 139–146.
The theorem w584885 is obtained by passing the four components of
the unit-derivative polynomial hypothesis to this proof
in [P.M84433 7–7](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84433.lean#L7-L7) ([reading](../../Edition/P/AdditionalResults/D/DerivationRegularityFromReduction.lean#L13-L13)).

### Extending derivations from an adapted rational tuple

Before using the étale extension, the source extends the integrality
of derivatives from the constants and coordinates to all integral
elements of the rational coordinate field.
The statement v959090 in [P.M58644 57–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M58644.lean#L57-L94) ([reading](../../Edition/P/AdditionalResults/A/AdaptedBasisValuations.lean#L63-L100))
assumes the adapted evaluation conditions and $u_i\ne0$.
It assumes $\delta(c)\in O$ on the images of all $c\in k$,
and $\delta(u_j)\in O$ for every coordinate.
For an arbitrary polynomial $P$, the same polynomial induction
as for membership proves $\delta(P(u))\in O$:
for constants this is the coefficient assumption,
for sums use additivity,
and for a product with $X_j$ use the product rule and the already
proved membership of the polynomial value and the coordinate.

Write $a=P(u)/Q(u)\in O$.
If $Q$ is the zero polynomial the fraction is zero.
Otherwise factor the maximal power of $X_i$ in $Q$,
writing $Q=X_i^mR$ where $X_i$ does not divide $R$.
The value $R(u)$ is a unit and in particular nonzero.
The proof proceeds by induction on $m$, generalizing the numerator.
If $m=0$, the inverse of $R(u)$ belongs to $O$.
The quotient rule expresses the derivative as the inverse squared
times

$$
R(u)\delta(P(u))-P(u)\delta(R(u)).
$$

All factors belong to $O$ by the polynomial argument.
If $m>0$, the denominator has nonzero value since $u_i\ne0$
and $R(u)\ne0$.
Suppose $X_i$ did not divide $P$.
Then $v(P(u))=1$, whereas the equality
$`P(u)=a\,u_i^mR(u)`$ would give $v(P(u))<1$,
using $v(a)\le1$, $v(u_i)<1$ and $v(R(u))=1$.
This contradiction forces $P=X_iP_1$.
Cancel the common nonzero factor $u_i$ in the fraction.
The new expression equals $a$ and remains in $O$,
with denominator exponent one less.
Apply the induction hypothesis.
The proof does not assume that division by the uniformizer
preserves $O$; the numerator divisibility is proved at every step.

The assembly [P.M70540 8–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70540.lean#L8-L17) ([reading](../../Edition/P/AdditionalResults/S/ShiftDerivationAssembly.lean#L14-L23)) now assumes the full adapted basis
and uniformizer hypotheses and that $\delta$ preserves $O$
on the union of the base field image and the coordinate range.
As above, the base-field elements and the coordinates all belong to $O$.
Thus the preservation hypothesis on this union supplies precisely
the two derivative assumptions in the rational-coordinate lemma.
It follows that every element of the image of $F=k(u)$
lying in $O$ has derivative in $O$.
Use the second conclusion of w494866 to choose $\theta,\chi$ over $F$
with $F(\theta)=K$ and a monic integral-coefficient relation
having derivative of value one.
Apply the étale derivation theorem w584885 over $F$.
Its conclusion applies to $F(\theta)$, which is the top intermediate
field, and therefore to every element of $O$.
This proves w951829, with no restriction that the derivation be
$k$-linear.

### The three clauses of the local Jacobian bound

Finally return to [P.M07799 9–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M07799.lean#L9-L69) ([reading](../../Edition/P/AdditionalResults/D/DerivationValuationBoundAssembly.lean#L14-L74)).
Fix the dual frame $D$ of a transcendence basis $z$ over $k$.
For a tuple $t$ write $\Delta_D(t)=\det(D_a t_b)$.
For a nonnegative integer $m$, a field element $g$
and $\gamma$ in the value group with zero, the predicate w588642 is

$$
\exists t,\quad t_b\in O\ (\forall b),\qquad
v(g)\le\gamma v(\Delta_D(t))^m.
$$

The quantification over integral tuples is essential.
Write $H=\operatorname{ht}(z,O)=\max(1,\sup_b v(z_b))$
as in [P.M32657 15–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L15-L20) ([reading](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L21-L26)).
The first clause of w931621 proves the predicate at
$(m,g,\gamma)=(1,1,H^{2|\sigma|})$.

For each coordinate choose $t_b=z_b$ if $z_b\in O$ and
$t_b=z_b^{-1}$ otherwise.
In the second case $z_b$ is nonzero and its inverse is in $O$.
For every row index $a$,

$$
D_a(t_b)=c_bD_a(z_b),\qquad
c_b=1\ \text{or}\ -z_b^{-2},
$$

respectively, by the inverse differentiation rule.
In either case $1\le H^2 v(c_b)$.
In the inverse case use $v(z_b)\le H$ and $z_b\ne0$;
in the integral case use $H\ge1$.
The duality of $D$ with $z$ makes the resulting matrix diagonal,
with diagonal entries $c_b$.
Hence its determinant is the product of the $c_b$,
and multiplying the coordinate inequalities gives

$$
1\le H^{2|\sigma|}v(\Delta_D(t)).
$$

The chosen tuple consists of elements of $O$.
This is the base bound in lines 13–34, with precisely the exponent
$2|\sigma|$, including the empty-index case by the empty product.

For the second clause suppose $u$ is an adapted basis at $O$
whose distinguished coordinate is a uniformizer in the stated sense.
Choose the derivations $E_a$ dual to $u$ using the existing
dual-frame theorem.
Each $E_a$ is a $k$-derivation, restricted to $\mathbb Z$ for
application of w951829.
It vanishes on the image of $k$ and has coordinate values zero or one.
Therefore its derivative values on the image of $k$ and on the
coordinates are integral.
The derivation extension just proved shows $E_a(O)\subseteq O$
for every $a$.

If an integral tuple $t$ witnesses the existential determinant bound,
every entry of $(E_a(t_b))$ is integral.
The determinant expansion gives $v(\Delta_E(t))\le1$:
each product in the finite determinant expansion has value at most one,
and the sum has value at most the maximum of those values.
The determinant change-of-frame formula for dual derivations gives

$$
\Delta_D(t)=\Delta_D(u)\Delta_E(t).
$$

Consequently $v(\Delta_D(t))\le v(\Delta_D(u))$.
Raising both sides to the given natural power and retaining
the same $\gamma$ proves

$$
v(g)\le\gamma v(\Delta_D(u))^m.
$$

The converse uses $u$ itself as the witness, since all its
coordinates belong to $O$ by the adapted evaluation lemma.
This proves the equivalence in lines 35–50.
The source does not replace the existential bound by a fixed tuple
at a general valuation without the adapted uniformizer assumptions.

The final clause has three operations, and none needs an adapted tuple.
For two integral witnesses $t,t'$ compare the two determinant values
in the totally ordered value group.
Choose $w$ to be whichever of $t,t'$ has the larger value;
it remains an integral tuple.
This produces a common witness with both determinant values
at most $v(\Delta_D(w))$.
For addition at the same degree $m$ and factor $\gamma$,
both summands have values at most
$\gamma v(\Delta_D(w))^m$.
The ultrametric sum bound gives the same inequality for $g+g'$.
For multiplication of elements at degrees $m,m'$ with factors
$\gamma,\gamma'$, use the same larger witness and multiplicativity:

$$
v(gg')\le
\gamma\gamma'v(\Delta_D(w))^{m+m'}.
$$

The two degrees need not agree in this product clause.
Finally if the original witness is $t$ and
$v(a)\gamma\le\gamma'$, then

$$
v(ag)\le v(a)\gamma v(\Delta_D(t))^m
       \le\gamma'v(\Delta_D(t))^m.
$$

So the original witness suffices for the scalar rule.
These are exactly the three statements in lines 51–69.
The comparison uses a maximum of two existing determinant values,
not a supremum that must be attained over all integral tuples.

This supplies w931621 with the original three clauses and quantifiers.
The later local and global section arguments may therefore use the
base bound, the conditional adapted-tuple equivalence, and the
closure rules separately.
The separation element and the monogenic generator were needed
to extend the derivations; neither is an additional hypothesis
of the final local Jacobian theorem.

---

Previous · [Denominators and scaled powers](ScaledPowers.md)

Next · [Wronskians and Cartier operators](Cartier.md)
