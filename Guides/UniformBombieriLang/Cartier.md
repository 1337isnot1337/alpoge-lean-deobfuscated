# Wronskians and Cartier operators

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## The Wronskian certificate and its Cartier reduction

The reduction step uses an augmented Wronskian rather than a determinant of derivatives alone.
A homogeneous polynomial relation must first be obtained in characteristic zero.
After specialization its degree must be strictly smaller than the residue characteristic.
The complementary monomial then isolates one coefficient by the Cartier operator.
The final assertion is a spanning condition for a specified product of subspaces, not merely the existence of a nonzero Cartier image.

### Normalizing the augmented determinant

[P.M35207, lines 8–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L8-L15); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L13-L20). Declaration w597183.

Let $r=|\kappa|$, and index the augmented matrix by $\operatorname{Option}(\kappa)$.
Order the ordinary indices first and the extra index last.
The assumptions on the matrix $M$ describe four blocks:

$$
 M=\begin{pmatrix}cA+Bu^{\mathsf T}&B\\
 cu^{\mathsf T}&c\end{pmatrix}.
$$

The vector $B$ is a column and $u^{\mathsf T}$ is a row, so their product has the shape of $A$.
No invertibility of $c$ is needed.
Indeed the two factors

```math
 L=\begin{pmatrix}cI&B\\0&c\end{pmatrix},
 \qquad R=\begin{pmatrix}A&0\\u^{\mathsf T}&1\end{pmatrix}
```

have product $M$.
The upper left block is $cIA+Bu^{\mathsf T}$.
The upper right block is $B$; the lower left block is $cu^{\mathsf T}$, and the lower right block is $c$.
Multiplicativity of the determinant gives $\det M=\det L\det R$.
The determinant of the block triangular matrix $L$ is $c^r c$.
The determinant of $R$ is $\det A\cdot1$.
Consequently

$$
 \det M=c^{r+1}\det A.
$$

The identity also holds when $c=0$, since the argument uses no division.

[P.M35207, lines 17–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L17-L26); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L22-L31). Declarations w999414 and w083681.

Write $f_0=f(\mathrm{none})$ and $f_i=f(\mathrm{some}(i))$.
The augmented Wronskian $W_D(f)$ has a row of values $f_b$ and rows $D_j(f_b)$.
If $f_0\ne0$, set $u_i=f_i/f_0$.
Then $f_i=f_0u_i$ yields

$$
 D_j(f_i)=D_j(f_0)u_i+f_0D_j(u_i).
$$

Apply the preceding factorization with $c=f_0$, $B_j=D_j(f_0)$, and $A_{ji}=D_j(u_i)$.
The resulting identity is

$$
 W_D(f)=f_0^{r+1}\det(D_j u_i)_{j,i}.
$$

The exponent is $r+1$, not $r$, because of the row of values.
For the nonvanishing test, suppose $f_0=0$.
Every derivation sends zero to zero, so the entire column indexed by $\mathrm{none}$ vanishes.
A matrix with a zero column has zero determinant.
Thus $W_D(f)\ne0$ implies $f_0\ne0$.
Combining the implication with the factorization also shows that the ratio Jacobian is nonzero.

[P.M35207, lines 28–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L28-L31); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L33-L36). Declaration w325159.

The full derivation frame includes derivations dual to the base coordinates.
Suppose the columns corresponding to those coordinates are the corresponding columns of the identity matrix.
After partitioning rows and columns into base and relative indices, the full Jacobian has the form

```math
 \begin{pmatrix}I&B\\0&A\end{pmatrix}.
```

Its determinant is precisely $\det A$.
The unspecified upper right block places no restriction on the derivatives of the relative coordinates in the base directions.
The zero lower left block expresses the annihilation of the base coordinates by the relative derivations.
The identity permits a change of the relative coordinates while retaining the same base tuple.

### Homogeneous relations from a nonzero Wronskian

[P.M09547, lines 9–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09547.lean#L9-L17); [reading edition](../../Edition/P/AdditionalResults/H/HomogeneousPolynomialMultipliers.lean#L15-L23). Declaration w239670.

Let $P$ be a multivariate polynomial over the coefficient field and $`f`$ a tuple in the extension field.
For a derivation $\delta$ over the coefficient field, the source proves the evaluation chain rule

```math
 \delta(P(f))=\sum_i(\partial_iP)(f)\,\delta(f_i).
```

For a constant polynomial both sides vanish since $\delta$ annihilates the coefficients.
For a sum, evaluation and the two derivative operations are additive.
For multiplication by a variable $X_j$, the left side becomes

$$
 \delta(f_j P(f))=\delta(f_j)P(f)+f_j\delta(P(f)).
$$

On the right, $\partial_i(X_jP)$ is the sum of $X_j\partial_iP$ and the contribution $P$ when $i=j$.
The sum of contributions of the latter kind is exactly $\delta(f_j)P(f)$.
The other summands equal $f_j\delta(P(f))$ by the induction hypothesis.
This establishes the chain rule by polynomial induction without assuming algebraic independence of $`f`$.

[P.M09547, lines 18–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09547.lean#L18-L25); [reading edition](../../Edition/P/AdditionalResults/H/HomogeneousPolynomialMultipliers.lean#L24-L31). Declaration v111333.

Introduce an indeterminate $T$ and replace each coordinate $`f_i`$ by $f_iT$.
For each monomial $X^\alpha$, evaluation at this tuple is $f^\alpha T^{|\alpha|}$.
Its coefficient of $T^n$ is $f^\alpha$ if $|\alpha|=n$, and zero otherwise.
The homogeneous component $(X^\alpha)_n$ has the same two cases.
By additivity and compatibility with coefficients,

$$
 [T^n]Q(fT)=Q_n(f)
$$

for every multivariate polynomial $Q$, where $Q_n$ is its homogeneous component of degree $n$.
The equality is about the ordinary univariate coefficient after substitution.
It does not require $Q$ itself to be homogeneous.

[P.M09547, lines 27–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09547.lean#L27-L43); [reading edition](../../Edition/P/AdditionalResults/H/HomogeneousPolynomialMultipliers.lean#L33-L49). Declaration w424390.

Now the extension has characteristic zero and the augmented Wronskian of $`f`$ is nonzero.
The claim is that a homogeneous polynomial $P$ satisfying $P(f)=0$ is itself zero.
The source inducts on the homogeneous degree $n$.
In degree zero the polynomial is constant.
Evaluation of that constant is the image of its coefficient under the injective field embedding.

For positive degree, consider the vector

$$
 v_i=(\partial_iP)(f).
$$

Euler's identity gives

$$
 \sum_i f_i v_i=nP(f)=0.
$$

Applying each derivation $D_j$ to the equality $P(f)=0$ and using the chain rule gives

$$
 \sum_i D_j(f_i)v_i=0.
$$

Taken together, these equations assert that the augmented Wronskian matrix annihilates $`v`$.
The determinant hypothesis implies that this matrix has trivial kernel.
It follows that every $v_i=0$.
Each formal partial derivative $\partial_iP$ is homogeneous of the preceding degree, with the zero polynomial allowed.
The induction hypothesis now shows that $\partial_iP=0$ as a polynomial for every $i$.
Use Euler's identity again, this time as a polynomial identity:

$$
 nP=\sum_i X_i\partial_iP=0.
$$

In characteristic zero the scalar $n$ is nonzero, so cancellation yields $P=0$.
The degree induction would not justify that cancellation in arbitrary positive characteristic.
This is why the homogeneous relation is constructed before specialization.

[P.M09547, lines 44–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09547.lean#L44-L65); [reading edition](../../Edition/P/AdditionalResults/H/HomogeneousPolynomialMultipliers.lean#L50-L71). Declaration w514916, first part.

The relative coordinate tuple $y$ is a transcendence basis of size $r$ over $`\Omega`$.
Take the $r+1$ elements $g_i=f_iT$ of the polynomial ring $R[T]$.
If a multivariate polynomial $Q$ satisfies $Q(g)=0$, then every homogeneous component satisfies $Q_n(f)=0$ by the coefficient identity.
The preceding result gives $Q_n=0$ for each $n$.
A polynomial is the finite sum of its homogeneous components, hence $Q=0$.
This proves algebraic independence of the tuple $g$ over $`\Omega`$.

Adjoining one indeterminate increases the transcendence degree from $r$ to $r+1$.
The independent tuple $g$ has exactly that cardinality.
It is therefore a transcendence basis.
In particular the element $dT^\ell$, for $d\in R$, is algebraic over the algebra generated by $g$.

Let $`V`$ be the specified $`\Omega`$-subspace containing every $`f_i`$.
The filtration is encoded by the subalgebra

```math
 S=\{A\in R[T]:[T^n]A\in V^n\text{ for all }n\}.
```

Here powers of $`V`$ are subspace products.
The coefficient of a sum belongs to the appropriate power because that power is a subspace.
For multiplication the convolution formula is

```math
 [T^n](AB)=\sum_{i+j=n}([T^i]A)([T^j]B).
```

Every summand lies in $V^iV^j=V^n$.
The finite sum also lies in $V^n$.
A constant from $`\Omega`$ belongs to $S$ because only the coefficient of degree zero can be nonzero, and it belongs to $V^0$.
These closure facts give the subalgebra structure.
Each $f_iT$ belongs to $S$ by $f_i\in V$.
If $d\in V^\ell$, the monomial $dT^\ell$ belongs to $S$ as well.
The algebra generated by these elements is therefore contained in $S$.

[P.M09547, lines 66–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M09547.lean#L66-L74); [reading edition](../../Edition/P/AdditionalResults/H/HomogeneousPolynomialMultipliers.lean#L72-L80). Declaration w514916, multiplier extraction.

Assume $d\ne0$.
Then $dT^\ell\ne0$, and the polynomial ring over a field has no zero divisors.
The algebraic-multiplier lemma supplies an element $A$ of the algebra generated by $g$ and $dT^\ell$, such that

$$
 dT^\ell A=Q(g)\ne0
$$

for a polynomial $Q$ over $`\Omega`$.
The representation on the right is the evaluation description of the algebra generated by $g$.
Since the product is nonzero, $A\ne0$.
By the preceding subalgebra inclusion, $A\in S$.
Put $\ell'=\deg A$ and $d'=[T^{\ell'}]A$.
The leading coefficient is nonzero because $A\ne0$.
The definition of $S$ gives $d'\in V^{\ell'}$.
Taking the coefficient of degree $\ell+\ell'$ in the product identity yields

$$
 dd'=[T^{\ell+\ell'}]Q(g)=Q_{\ell+\ell'}(f).
$$

Set $P=Q_{\ell+\ell'}$.
This polynomial is homogeneous of degree $\ell+\ell'$.
It is nonzero since its evaluation equals the nonzero product $dd'$.
We have obtained a homogeneous multiplier relation with the exact filtration bound on $d'$, not merely an algebraic relation with unrestricted coefficients.

[P.M42169, lines 6–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M42169.lean#L6-L8); [reading edition](../../Edition/P/AdditionalResults/N/NormalizedPointBoundAssembly.lean#L12-L14). Declaration w446696.

This wrapper supplies the homogeneous-multiplier assertion w859282, stated in [P.M69038, lines 59–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L59-L60).
The relative transcendence basis is already part of the frame data.
For the selected tuple $f=x\circ I$, every entry is in the span $`V`$ of the generating family $x$.
The nonzero determinant and the specified nonzero $d\in V^\ell$ provide the remaining hypotheses.
No extra bound on $\ell'$ is asserted at this point.
The eventual bound involving $`p`$ will follow by first fixing the characteristic-zero witnesses.

### Iterating the filtration certificate

[P.M35207, lines 33–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L33-L43); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L38-L48). Declaration tow.

Suppose subspaces $T,V,W$ satisfy

$$
 TV^{N+c}\subseteq W^eV^N.
$$

For every $`s`$ and $n\ge N$, the iterated certificate is

$$
 T^sV^{n+sc}\subseteq W^{es}V^n.
$$

For $s=0$ this is the identity inclusion.
For the induction step write $n=N+r_0$ with $r_0\ge0$.
Use the induction hypothesis at $n+c$, which is again at least $N$.
It gives

$$
 T^sV^{n+c+sc}\subseteq W^{es}V^{n+c}.
$$

Multiplication by $T$ gives an inclusion with right side $W^{es}TV^{n+c}$.
The factor $TV^{n+c}$ equals $(TV^{N+c})V^{r_0}$.
The original certificate bounds this by $W^eV^NV^{r_0}=W^eV^n$.
Combining the inclusions yields the result at $s+1$.
The shifts preserve the threshold $n\ge N$ at each application of the induction hypothesis.

[P.M35207, lines 45–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L45-L56); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L50-L61). Declarations pm and v509008.

If each $f_b\in V$, then

$$
 \prod_b f_b^{k_b}\in V^{\sum_b k_b}.
$$

Each power belongs to the corresponding subspace power, and the finite product combines the exponents additively.
The empty product is the unit in $V^0$.
For the next lemma specialize $T$ to $`\operatorname{span}_\Omega\{\theta\}`$.
Suppose $J=es+1$, $N\le J$, $`w\in W`$, and $v\in V^{J+sc}$.
The preceding iteration gives

$$
 \theta^s v\in W^{es}V^J.
$$

Multiplying by $w$ gives $w\theta^s v\in W^{es+1}V^J=W^JV^J$.
For any $\eta$, the element $\eta^J$ belongs to $`\operatorname{span}_\Omega\{\eta\}^J`$.
Therefore

```math
 \eta^Jw\theta^s v\in(\operatorname{span}_\Omega\{\eta\}WV)^J.
```

The exponent of $W$ is exactly $J$ because of the single extra factor $w$.

### Complementary monomials and Cartier extraction

[P.M35207, lines 58–66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L58-L66); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L63-L71). Declarations v648556 and w794073.

For a homogeneous polynomial $P$ of degree $n$, every exponent $\beta$ in its support satisfies $\sum_b\beta_b=n$.
If $n<q+1$, then $\beta_b\le n\le q$ for every coordinate.
Thus each natural-number subtraction $q-\beta_b$ is the genuine difference.
Summing the identities $(q-\beta_b)+\beta_b=q$ gives

$$
 \sum_b(q-\beta_b)+n=|I|q.
$$

In the augmented tuple the index set $I$ has cardinality $r+1$.
The complementary exponents are chosen relative to $q$, and the same total degree is used for every support exponent.

[P.M35207, lines 84–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L84-L95); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L89-L100). Declarations v187697 and top.

In the application the Frobenius exponent is $p=q+1$; the auxiliary lemma itself only assumes the following operator identities for the natural number $q$.
The operator $C$ is additive and satisfies $C(a^{q+1}b)=aC(b)$.
The monomial evaluation rule in the relative tuple $u$ gives $`\phi(c)`$ at the exponent vector with all coordinates $q$ and zero at the other representatives with coordinates between zero and $q$.
For arbitrary natural exponents $n_i$, write

$$
 n_i=(q+1)k_i+r_i,\qquad 0\le r_i<q+1.
$$

The monomial factors as

$$
 \prod_i u_i^{n_i}=\left(\prod_i u_i^{k_i}\right)^{q+1}\prod_i u_i^{r_i}.
$$

Semilinearity pulls out the first factor with exponent one.
Consequently if any remainder $r_i\ne q$, the image is zero.
For the particular tuple whose exponents are all $q$, the value is exactly $`\phi(c)`$.
The distinction is between a remainder condition on arbitrary exponents and an exact evaluation on the chosen representatives.

[P.M35207, lines 98–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L98-L129); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L103-L134). Declaration v122109.

Let $P$ be homogeneous of degree $n<q+1$ in the augmented coordinates $f_b$.
Assume $f_{\mathrm{some}(i)}=f_0u_i$.
Fix $\beta$ in the support of $P$.
For each exponent $\gamma$ in that support, the coefficient $P_\gamma$ contributes to the expression

$$
 cP(f)\left(\prod_b f_b^{q-\beta_b}\right)f_0^{r+1}.
$$

The total exponent of $`f_0`$ after substituting $f_i=f_0u_i$ is

$$
 |\gamma|+\sum_b(q-\beta_b)+r+1=(r+1)(q+1).
$$

This holds for every $\gamma$, since $|\gamma|=|\beta|=n$.
Hence its contribution to the Cartier image is

$$
 f_0^{r+1}C\left(cP_\gamma
       \prod_{i\in\kappa}u_i^{\gamma_{\mathrm{some}(i)}+q-\beta_{\mathrm{some}(i)}}\right).
$$

For $\gamma=\beta$, every relative exponent is $q$.
The monomial rule gives $f_0^{r+1}\phi(cP_\beta)$.
For $\gamma\ne\beta$, at least one ordinary coordinate differs.
Otherwise equality on all ordinary coordinates would imply equality also at the extra coordinate by equality of total degree.
Choose a differing ordinary coordinate $i$.
If $\gamma_i<\beta_i$, the exponent $\gamma_i+q-\beta_i$ lies between zero and $q-1$.
Its remainder modulo $q+1$ is not $q$.
If $\gamma_i>\beta_i$, the exponent lies between $q+1$ and $2q$.
Subtracting $q+1$ gives a remainder at most $q-1$.
The bound $n<q+1$ is used in both cases to keep every support coordinate at most $q$.
The general remainder test kills the contribution from every $\gamma\ne\beta$.
Using additivity of $C$ on the finite support sum leaves

$$
 C\left(cP(f)\prod_b f_b^{q-\beta_b}f_0^{r+1}\right)
       =f_0^{r+1}\phi(cP_\beta).
$$

The extra coordinate is included in the complementary product, but not in the relative monomial test.
Homogeneity is what makes the latter sufficient to distinguish all support exponents.

### The explicit key witness

[P.M69038, lines 10–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L10-L23) defines the original certificate w558391 and the spaces w467740.

Return to the relative tuple $y$, indexed by $\kappa$, and the finite family $x$ in $R$.
Write $`V=\operatorname{span}_\Omega\{x_i\}`$ and $`W=\operatorname{span}_\Omega\{W_D(x\circ I)\}`$, where $I$ runs over all augmented tuples of indices.
The certificate requires $`\{1\}\cup\operatorname{range}(y)\subseteq\operatorname{range}(x)`$.
It also requires that $x$ generate $R$ as a field over $`\Omega`$, that $\theta\ne0$,
that $e>0$, and that the following inclusion hold.

```math
 \operatorname{span}_\Omega\{\theta\}V^{N+e(r+1)+1}\subseteq W^eV^N.
```

The family $x$ itself is finite; the space $W$ is finite-dimensional because the augmented index tuples form a finite set.
For natural indices $a,w$, the associated space is

```math
 E_{a,w}=\operatorname{span}_\Omega\{\theta^a\}W^wV^{a-w(r+1)}.
```

The subtraction in this definition is natural-number subtraction.
In the application below, $a=r+2$ and $w=1$, so the exponent of $`V`$ is exactly one.

[P.M35207, lines 132–165](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L132-L165); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L137-L170). Declaration v537254.

The coefficient extraction must be incorporated into the certificate at the correct filtration degree.
Use the parameters

$$
 a=r+2,\qquad m=ea+1,\qquad q=mj,
 \qquad J+e\ell=eaj+1.
$$

The other numerical assumptions are $N\le J$ and $\ell\le aj$.
Choose $`s`$ so that $aj=\ell+s$.
Substitution into the equality for $J+e\ell$ gives $J=es+1$ by cancellation.
Let $P$ be a nonzero homogeneous polynomial of degree $n=m\ell+\ell'<q+1$.
The input relation is $dd'=P(f)$ with $d'\in V^{\ell'}$.
Select $\beta$ in the support of $P$, so that $P_\beta\ne0$.

Set $c_0=e(r+1)+1$.
The first numerical identity in the proof is

$$
 J+sc_0=\ell'+(q+1)+\sum_b(q-\beta_b).
$$

To see the equality, the complement calculation gives

$$
 \sum_b(q-\beta_b)+m\ell+\ell'=(r+1)q.
$$

On the other hand, $m(\ell+s)=maj=aq=(r+2)q$.
The left side $J+sc_0$ is $1+s(e+c_0)=1+sm$.
The right side becomes $1+aq-m\ell$, which is the same natural number.
This shows why the certificate shift is $e(r+1)+1$, including the final summand one.

The second numerical identity concerns the powers of $\theta$:

$$
 (\theta^a)^{q+1}=(\theta^a)^J\theta^s\theta^{m\ell}.
$$

The exponent on the left is $a(q+1)$.
The total exponent on the right is

$$
 aJ+s+m\ell=a(es+1)+s+m\ell
             =a+ms+m\ell=a+aq.
$$

Only identities of nonnegative exponents are used; no inverse of $\theta$ is needed here.
The equation for $J$ supplies exactly the exponent of the first factor.

Take $v\in V$, $`w\in W`$, and a tuple $`f`$ with entries in $`V`$.
The normalized determinant is assumed to satisfy $w=f_0^{r+1}\omega$.
The product

$$
 b=d'v^{q+1}\prod_i f_i^{q-\beta_i}
$$

belongs to $V^{\ell'+(q+1)+\sum_i(q-\beta_i)}$.
Indeed each factor is in its designated power of $`V`$, and subspace multiplication adds exponents.
By the first numerical identity this is $V^{J+sc_0}$.
Apply v509008 with $\eta=\theta^a$ and the given $w$.
The resulting element

$$
 (\theta^a)^J w\theta^s b
$$

belongs to $`(\operatorname{span}_\Omega\{\theta^a\}WV)^J`$.
Multiplying it by the generator $`\theta^{m\ell}d`$ places it in the required product with the singleton span.
Finally multiply by the scalar $`P_\beta^{-1}`$.
Scalar multiplication preserves that product subspace, and the inverse exists because $\beta$ belongs to the support.
Thus the explicit witness is

$$
 g=P_\beta^{-1}(\theta^a)^Jw\theta^s
       d'v^{q+1}\left(\prod_i f_i^{q-\beta_i}\right)\theta^{m\ell}d.
$$

Its construction depends on $v,w,d,d',P,\beta$ and the fixed numerical parameters.
In particular the witness has been chosen before the scalar $c\in\Omega$ in the asserted Cartier identity.

Let $C_1$ be the operator in the original coordinates and $C$ the operator in the normalized coordinates.
The hypothesis relating them is $C_1(b\omega)=C(b)\omega$ for all $b$.
The value at the top monomial of the original relative coordinates is prescribed by $C_1(cY)=\phi(c)$.
For the image calculation use the second exponent identity, $dd'=P(f)$, and $w=f_0^{r+1}\omega$ to rewrite $g$ as

$$
 g=(\theta^a v)^{q+1} P_\beta^{-1}
      P(f)\left(\prod_i f_i^{q-\beta_i}\right) f_0^{r+1}\omega .
$$

For any $c\in\Omega$, the semilinearity of $C_1$ pulls out $\theta^a v$.
The operator comparison then moves $\omega$ outside the normalized operator.
It remains to apply $C$ to

$$
 (c P_\beta^{-1})P(f)\left(\prod_i f_i^{q-\beta_i}\right)f_0^{r+1}.
$$

By v122109 its image is $f_0^{r+1}\phi(cP_\beta^{-1}P_\beta)$.
The coefficient cancellation gives $\phi(cP_\beta^{-1}P_\beta)=\phi(c)$.
After putting back the factors pulled outside the operator, we obtain

```math
 C_1(cg)=\theta^a v\,\omega f_0^{r+1}\phi(c)
        =C_1(cY)\,\theta^a wv.
```

The proof rewrites the powers and rearranges the remaining field multiplication; it does not use linearity of the Cartier operator over $`\Omega`$.
The semilinearity is the reason for the exponent $q+1$ on the factor $\theta^av$.
Both the filtration membership of $g$ and the equality for every $c$ are part of the conclusion.

### Changing coordinates and extending the key assertion to a span

[P.M35207, lines 68–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35207.lean#L68-L82); [reading edition](../../Edition/P/AdditionalResults/W/WronskianDeterminantPowerCertificates.lean#L73-L87). Declaration lead.

Let $\Theta$ be the prescribed witness space, and let $S$ be a generating set in the target space.
Assume for every $h\in S$ there exists $g\in\Theta$ such that

$$
 \forall c\in\Omega,\quad C(cg)=C(cY)h.
$$

This property extends to the span of $S$.
For zero in the span, choose the witness zero.
For the sum of two elements with witnesses $g_1,g_2$, take $g_1+g_2$ in $\Theta$.
Additivity gives $C(c(g_1+g_2))=C(cY)(h_1+h_2)$.
For a scalar multiple $bh$ with $b\in\Omega$, take $b^{q+1}g$ rather than $bg$.
The witness belongs to $\Theta$ since that is an $`\Omega`$-subspace.
The semilinearity and commutativity of multiplication give

$$
 C(cb^{q+1}g)=bC(cg)=C(cY)(bh).
$$

Span induction now proves the existential assertion for every $h$ in the target space.
The scalar lift of the witness is essential: ordinary $`\Omega`$-linearity of $C$ is not an assumption.

[P.M56365, lines 7–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M56365.lean#L7-L17); [reading edition](../../Edition/P/AdditionalResults/C/CartierOperatorChangeOfCoordinates.lean#L12-L22). Declaration w683317.

For the coordinate change let $h$ be the new full tuple, $D$ the original full derivation frame, and $\omega$ the determinant of the Jacobian of $h$ relative to $D$.
Assume $\omega\ne0$.
If $C_1$ denotes the original operator, define

$$
 C(b)=\frac{C_1(b\omega)}{\omega}.
$$

Distributivity and additivity of $C_1$ prove additivity of $C$.
The base field has characteristic $`p`$ and the extension has characteristic $`p`$ by the injective algebra map.
For $a,b$ in the extension,

$$
 C(a^pb)=\frac{C_1(a^p(b\omega))}{\omega}
        =a\frac{C_1(b\omega)}{\omega}=aC(b).
$$

To verify the monomial axiom in the new tuple, use the determinant-weighted monomial identity w223089 with the original dual frame and original Cartier axioms.
For an exponent vector $\alpha$ in $`\{0,\ldots,p-1\}^{|\sigma|}`$ it gives

```math
 C_1\left(\omega\prod_i h_i^{\alpha_i}\right)
  =\begin{cases}\omega&\text{if every }\alpha_i=p-1,\\0&\text{otherwise}.\end{cases}
```

Division by the nonzero determinant proves the corresponding normalized monomial axiom for $C$.
The generation clause for the new tuple follows from w839729 with the old generation axiom and the new semilinearity and monomial axiom.
Together these are the three clauses of the Cartier property for $h$.
Multiplication of the defining quotient by $\omega$ proves the precise comparison $C_1(b\omega)=C(b)\omega$ needed by v537254.

[P.M65332, lines 11–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M65332.lean#L11-L14); [reading edition](../../Edition/P/AdditionalResults/K/KeyVanishingFromWronskian.lean#L16-L19). Declaration w678040.

The base-coordinate tuple $t$ is embedded in $R$.
In the full derivation frame $D$ the derivatives of $t$ give the columns of the identity indexed by the base-coordinate summand.
Take the new tuple to be the concatenation of $t$ and $f_i/f_0$ for the relative indices.
The relative part of its Jacobian is the ratio Jacobian used in w999414.
By w325159 its determinant is also the determinant $\omega$ of the full Jacobian.
Consequently the augmented determinant using only the relative derivations is $f_0^{r+1}\omega$.
When it is nonzero, both $`f_0`$ and $\omega$ are nonzero.
The preceding coordinate-change theorem is therefore applicable with unchanged base coordinates.

[P.M32608, lines 13–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32608.lean#L13-L25) states the predicate w813283 and the characteristic-$`p`$ key theorem w369628.

For subspaces $\Theta,F$, put $Y=\prod_i y_i^{p-1}$.
The predicate w813283 is

$$
 \forall h\in F,\ \exists g\in\Theta,\ \forall c\in\Omega:
                  C_1(cg)=C_1(cY)h .
$$

The related predicate w446596 also requires $C_1(g)\in F$ for every $g\in\Theta$.
The key theorem proves the first predicate, w813283, and does not claim the additional containment required by w446596.
The setting w309057 quantifies over a prime $`p`$, a perfect base field $k$ of characteristic $`p`$, and a compatible tower $k\subseteq\Omega\subseteq R$.
It includes the coordinate frame on $`\Omega`$ for $t$ and the full coordinate frame on $R$ for $(t,y)$.
The additive operator $C_1$ is assumed to satisfy the full Cartier property for that concatenated tuple.
Besides the certificate, the key theorem assumes $a=r+2$, $m=ea+1$, $p=mj+1$, and $J+e\ell=eaj+1$.
Its inequalities are $N\le J$, $0<J$, and $\ell\le aj$.
For each augmented index tuple with nonzero Wronskian it assumes the existence of a relation $dd'=P(x\circ I)$.
Here $d'\in V^{\ell'}$, $P$ is nonzero homogeneous of degree $m\ell+\ell'$, and $m\ell+\ell'<p$.
These relations are required only for the nonzero Wronskians.

[P.M65332, lines 16–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M65332.lean#L16-L44); [reading edition](../../Edition/P/AdditionalResults/K/KeyVanishingFromWronskian.lean#L21-L49). Declaration v233583, proving w369628.

The proof obtains a Cartier operator on $`\Omega`$ for the base tuple by w023119.
Write $q=mj$, so $p=q+1$.
With the specified value of $a$, the space $E=E_{a,1}$ becomes

```math
 E=\operatorname{span}_\Omega\{\theta^a\}WV
  =\operatorname{span}_\Omega\{\theta^aW_D(x\circ I)x_i:I,i\}.
```

The equality follows by rewriting the product of spans as the span of products.
In particular it does not require that the listed products be linearly independent.
The witness space is $`E^J\operatorname{span}_\Omega\{\theta^{m\ell}d\}`$.
By lead, it is enough to prove the identity for each displayed generator of $`E`$.
Fix $I,i$ and put $w=W_D(x\circ I)$ and $v=x_i$.

If $w=0$, the generator $\theta^awv$ is zero.
The zero witness belongs to the witness space and has zero Cartier image for every scalar.
No homogeneous relation is invoked in this case.

If $w\ne0$, the supplied hypothesis gives $\ell',d',P$ for this $I$.
With $f=x\circ I$, w083681 gives $f_0\ne0$.
The full-frame comparison w678040 gives $w=f_0^{r+1}\omega$ with $\omega\ne0$.
Change the full Cartier coordinates to $`(t,(f_i/f_0)_i)`$ by w683317.
The base tuple has not changed, so w392675 expresses the relative monomial rules for both operators in terms of the same base operator on $`\Omega`$.
Thus the value $`\phi(c)`$ in the new relative top-monomial rule is $`C_1(cY)`$ for the original operator.
Every $`f_i`$ and $`v`$ belongs to $`V`$ by the span definition, and $`w\in W`$ by its own index tuple.
The normalized identity for $`f`$ follows by multiplying the ratio by $`f_0`$.
The certificate inclusion, with its exponent reassociated, is the one required by v537254.
That lemma supplies the desired witness for the fixed generator.
Applying the span lemma proves w813283 for the target $`E`$ and witness space $`E^J\operatorname{span}_\Omega\{\theta^{m\ell}d\}`$.

### Specialization of determinants and homogeneous relations

[P.M90873, lines 15–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L15-L22); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L21-L28). Declarations w510753, v099498 and w863920.

The characteristic-zero reduction takes place over the algebraic closure of the rational numbers.
For each finitely generated extension of that field, w510753 constructs the regular-extension data.
An element algebraic over the base has irreducible minimal polynomial of degree one because the base is algebraically closed.
A minimal polynomial of degree one implies the element belongs to the base field.
This verifies the regularity clause; the finite-generation clause is the given hypothesis.
The frame conversion v099498 packages the four source fields h.dual, h.tb.1, h.fin and h.v709014 from the analytic frame.
These are the exact components used by the reduction theorem for derivations.
The monotonicity w863920 concerns the witness subspace in w813283.
If $\Theta\subseteq\Theta'$ and a witness belongs to $\Theta$, the same witness belongs to $\Theta'$.
All equalities for every scalar remain unchanged.
It is unnecessary to prove any monotonicity of the Cartier operator itself.

[P.M90873, lines 24–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L24-L39); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L30-L45). Declarations w964449 and w148570.

Write $\bar z$ for the source's total residue function associated with a valuation ring.
On integral elements it agrees with the actual residue homomorphism; outside the ring it is defined by a separate zero case.
It is not a ring homomorphism on the entire fraction field.
Accordingly the determinant lemma starts with a matrix $A$ over the field all of whose entries lie in the valuation ring.
Using the membership proofs, form a matrix $B$ over the valuation ring with the same entries.
The inclusion homomorphism sends $B$ to $A$.
Commuting this homomorphism with determinants gives $\det A$ as the image of $\det B$.
In particular $\det A$ is integral.
Apply the residue ring homomorphism to $\det B$.
It commutes with determinants and maps every entry of $B$ to the residue of the corresponding entry of $A$.
Thus

$$
 \overline{\det A}=\det(\bar A).
$$

For the augmented Wronskian, assume every value $f_b$ lies in the valuation ring.
Assume also each old derivation maps integral elements to integral elements and its residue agrees there with the new operator.
In the value row all entries are integral by the hypothesis on $`f`$.
In each derivative row integrality follows from the preservation condition on the corresponding derivation.
After reduction, an entry in the value row is $\bar f_b$.
An entry in a derivative row is $\overline{D_i(f_b)}=\bar D_i(\bar f_b)$.
Consequently the entrywise reduced matrix is exactly the augmented matrix in the reduced tuple.
The determinant lemma yields

$$
 \overline{W_D(f)}=W_{\bar D}(\bar f).
$$

The conclusion is an equality; nonvanishing of the right side does not follow just from nonvanishing of the left determinant before reduction.

[P.M90873, lines 40–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L40-L59); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L46-L65). Declarations w841755, w191726 and v040221.

For compatible coefficient and extension valuation rings, write $\mathcal R(U)$ for the residue-image span of a subspace $U$ over the residue coefficient field.
The residue of an element of $U$ lies in this span by the defining generator inclusion.
If $U\subseteq U'$, inclusion of the images followed by monotonicity of span gives $\mathcal R(U)\subseteq\mathcal R(U')$.
These statements do not require that all elements of $U$ be integral.

Take a polynomial $P$ over the coefficient field with all coefficients integral, and an integral tuple $x$ in the extension field.
The reduced polynomial is explicitly the finite sum

$$
 Q=\sum_{\alpha\in\operatorname{supp}P}\overline{P_\alpha}X^\alpha.
$$

For an exponent $\alpha$ in the original support, its coefficient in $Q$ is $\overline{P_\alpha}$ by the coefficient formula for a finite sum of monomials.
For an exponent not in the original support, the coefficient of $P$ is zero and its residue is zero.
The coefficient of $Q$ there is also zero.
Hence $`\operatorname{coeff}_\alpha Q=\overline{\operatorname{coeff}_\alpha P}`$ for every exponent, whether or not it belongs to the support.
The support can shrink, since a nonzero integral coefficient may have zero residue.

To prove compatibility of evaluation, expand $P(x)$ as a sum over the original support.
Each monomial value is integral because every coordinate is integral and the valuation ring is closed under powers and finite products.
The image in the extension of each coefficient is integral by the compatibility of the two valuation rings.
Therefore every coefficient times its monomial value is integral, and so is their sum.
The actual residue homomorphism preserves this finite sum.
It preserves multiplication of the coefficient image by the monomial value.
Compatibility of the scalar maps identifies the reduced coefficient image with the image of the reduced coefficient.
Compatibility of the finite products and powers identifies the reduced monomial value with the monomial evaluated on $\bar x$.
Summing these identities gives

$$
 Q(\bar x)=\overline{P(x)}.
$$

The integrality assumptions ensure that every use of the residue map on a sum or product is within its homomorphic domain.

[P.M90873, lines 61–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L61-L80); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L67-L86). Declarations nz, w583709, w277002 and w747348.

For a fixed nonzero element $a$ of one of the fields, eventual integrality holds both for $a$ and for $a^{-1}$.
Intersect the two eventual conditions.
At a prime satisfying both, the residue of their product is the product of their residues.
Since their product is one, the residue of $a$ cannot vanish.
This is the eventual nonzero assertion nz used below for a single coefficient.
Eventual integrality of a nonzero element alone would not suffice.

For a singleton subspace $\Omega a$, the finite-generation reduction theorem gives eventual equality

```math
 \mathcal R(\operatorname{span}_\Omega\{a\})
     =\operatorname{span}_{\bar\Omega}\{\bar a\}.
```

Here equality is eventual with respect to the prime filter, and is uniform in the compatible residue-ring structure at those primes.
For a finite family $x$ and $V=\operatorname{span}_\Omega\operatorname{range}(x)$, its image family is $\bar x$.
The finite-range power theorem gives eventual equality

$$
 \mathcal R(V^j)=\bar V^j,\qquad
 \bar V=\operatorname{span}_{\bar\Omega}\operatorname{range}(\bar x)
$$

for each fixed exponent $j$.
For a finitely generated subspace $U$, the power $V^j$ is also finitely generated.
Apply eventual specialization of products to $U$ and $V^j$.
Intersect it with the preceding power equality to obtain

$$
 \mathcal R(UV^j)=\mathcal R(U)\bar V^j .
$$

All these equalities refer to fixed finite data before choosing the sufficiently large primes.
The proof does not assert that arbitrary subspace products commute with specialization at every prime.

[P.M90873, lines 81–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L81-L94); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L87-L100). Declaration w455305.

Fix a homogeneous multiplier relation $dd'=P(x\circ I)$ in characteristic zero.
Assume $d'\in V^{\ell'}$, $P\ne0$, and $P$ is homogeneous of degree $n$.
Choose one exponent $\beta$ with $P_\beta\ne0$.
The previous nonzero lemma ensures $\overline{P_\beta}\ne0$ eventually.
The strict bound $n<p$ holds eventually in the prime filter since $n$ is fixed.
The equality $\mathcal R(V^{\ell'})=\bar V^{\ell'}$ also holds eventually.
Add the integrality conditions for every coefficient in the finite support of $P$.
Every coefficient outside the support is zero and therefore integral automatically.
Add the integrality conditions for the finite tuple $x$, and separately for $d$ and $d'$.
A finite intersection gives primes satisfying all of these requirements.

Use v040221 to reduce the polynomial at such a prime.
The coefficient at $\beta$ remains nonzero, so the reduced polynomial $Q$ is nonzero.
For each nonzero coefficient of $Q$, the corresponding coefficient of $P$ was nonzero.
It follows from the original homogeneity that this exponent has total degree $n$.
Thus $Q$ is homogeneous of the same degree $n$.
The element $\overline{d'}$ belongs to $\mathcal R(V^{\ell'})=\bar V^{\ell'}$.
Since both $d$ and $d'$ are integral, reduce their product identity to obtain

```math
 \bar d\,\overline{d'}=\overline{dd'}
   =\overline{P(x\circ I)}=Q(\bar x\circ I).
```

This is the exact relation needed in the key theorem, with its degree strictly less than $`p`$.
The argument does not claim that all original nonzero coefficients remain nonzero; one selected coefficient is enough.

### The characteristic-zero certificate implies the eventual key assertion

[P.M67406, lines 13–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67406.lean#L13-L24) defines the eventual predicates w820043, w449706 and the assertion w197272.

The filter in w820043 expresses eventual validity as the prime becomes sufficiently large.
For each such prime it quantifies over compatible residue-ring structures, the additive operator $C_1$, and natural indices $j,J$.
The operator must satisfy the Cartier property on the reduced full coordinate tuple.
The equations are $p=mj+1$ and $J+N_0=(m-1)j+1$, where $N_0$ is the second numerical parameter of w820043.
Its conclusion is the predicate specified for that prime, operator and index.
In w449706 the specified predicate is w813283 with witness space $\mathcal R(E)^J\mathcal R(K)$ and target $\mathcal R(E)$.
The conclusion w197272 uses $N_0=e\ell$, not the original certificate parameter $N$.
It starts with $E=E_{r+2,1}$ and a nonzero $d\in V^{m\ell}$ such that $\theta^{m\ell}d\in K$.
Here $K$ denotes an $`\Omega`$-subspace of $R$, not a coefficient field.

[P.M90873, lines 96–115](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L96-L115); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L102-L121). Declaration w067502, selection of frames and relations.

The field $`\Omega`$ is finitely generated over the algebraic closure of the rationals.
The analytic relative frame includes finite generation of $R/\Omega$.
By transitivity $R$ is finitely generated over the same base.
Apply w510753 to the two extensions to obtain the regular-extension data used by the residue system.
The analytic frame existence input w846000 gives a frame $D_0$ on $`\Omega`$ for the base tuple $t$.
The tower transcendence-basis result gives the concatenated tuple $(t,y)$ as a transcendence basis of $R$ over the base.
Apply the same existence input to obtain a full frame $D'$ on $R$ for that tuple.
The frame restriction input w243048 applies to the inclusion of the relative-coordinate summand in the full index set.
Every full index outside that summand is a base-coordinate index; its corresponding element is the image of a coordinate $t_i$ of $`\Omega`$.
The condition in the restriction input thus holds on all indices outside the image.
It gives

$$
 D'_{\mathrm{inr}(i)}(b)=D_i(b)
$$

for every relative index $i$ and element $b\in R$.
The full frame can therefore be used to specialize the original relative Wronskians.

For each augmented index tuple $I$, distinguish whether $W_D(x\circ I)$ is zero in characteristic zero.
If it is zero, its total residue is zero at every prime, so the implication with nonzero reduced determinant as hypothesis is vacuous.
If it is nonzero, apply the homogeneous-completion assertion w859282 to the given nonzero $d\in V^{m\ell}$.
This produces a relation with $d'\in V^{\ell'}$ and $P$ nonzero homogeneous of degree $m\ell+\ell'$.
Apply w455305 to these fixed witnesses.
Eventually, whenever the reduced determinant is nonzero, there is a relation with the required exact degree and with $m\ell+\ell'<p$.
The index set consists of maps from a finite augmented set to the finite family index set.
It is finite, so the eventual statements can be imposed simultaneously for every $I$.
The order of choices matters: the witnesses are obtained in characteristic zero and only afterwards is the prime chosen sufficiently large.

[P.M90873, lines 116–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L116-L127); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L122-L133). The joint eventual conditions.

The Wronskian span $W$ is finitely generated, since its displayed generating family is finite.
Unfold w449706 and w820043, and intersect the finite family of eventual conditions used in w067502.
The first group consists of the simultaneous relation assertions, the residue-field structure conditions for the base, $`\Omega`$ and $R$, and the compatibility conditions for their residue maps.
The second group specializes the frame for $t$ on $`\Omega`$ and the full frame for $(t,y)$ on $R$.
The third group includes the bound

$$
 p>m(N+e\ell+\ell+1)+1
$$

as well as integrality of every $x_i$, of $\theta$, and of $d$.
The fixed nonzero $\theta$ has nonzero residue eventually by nz.
The finite-family specialization also supplies the needed field-generation result for the reduced family $\bar x$.

The remaining conditions specialize precisely the subspace products of the certificate.
For its left side, specialize the product of the singleton span of $\theta$ and $V^{N+e(r+1)+1}$.
Specialize that singleton span itself.
For its right side, specialize the product $W^eV^N$, using finite generation of $W^e$.
Specialize the power $W^e$ by the finite range of augmented determinants.
To specialize $`E`$, use the product of $`\operatorname{span}\{\theta^{r+2}\}W`$ with the power $V^{(r+2)-(r+1)}$.
Specialize the first two factors using the singleton span and the finite determinant family at power one.
Finally specialize the singleton span of $\theta^{r+2}$ itself.
Each condition is an eventual equality or structure assertion for fixed finite data.
Their intersection is again eventual; the proof does not require a common bound for an infinite family of polynomial relations.

[P.M90873, lines 128–138](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L128-L138); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L134-L144). Compatibility of the reduced frames.

For each prime in the intersection, the residue scalar maps form a tower.
To prove the tower identity, lift an element of the base residue field to the base valuation ring.
Both compositions of scalar maps on that lift become the residue of its image in $R$ by compatibility.
Surjectivity of the residue map proves equality on the entire base residue field.
The residue of the concatenated tuple is consequently

$$
 \overline{(t,y)}=(\bar t,\bar y)
$$

with the first summand embedded by the residue scalar map from $\bar\Omega$ to $\bar R$.
The equality on the relative summand is definitional.
The equality on the base summand is the compatibility of its scalar image with reduction.
Rewrite both the specialized frame condition and the Cartier hypothesis using this equality of tuples.

Let $D_{\mathrm{full},p}$ be the reduced full frame, and $D_p$ its relative part.
The specialization of $D'$ says that for every integral element its derivative is integral and the residue agrees with the corresponding reduced derivative.
Replace the old relative part of $D'$ by $D$ using the frame restriction identity proved before specialization.
Every entry of $x\circ I$ is integral by the joint condition.
Apply w148570 to get, for each augmented tuple,

$$
 \overline{W_D(x\circ I)}=W_{D_p}(\bar x\circ I).
$$

Thus the reduced generating family of determinants is exactly the augmented determinant family of the reduced frame.
Taking spans gives the equality needed to identify $\mathcal R(W)$ with the reduced determinant span, using the finite-family span theorem.

[P.M90873, lines 139–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L139-L147); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L145-L153). The reduced certificate and the space $`E`$.

Put $`V_p=\operatorname{span}_{\bar\Omega}\operatorname{range}(\bar x)`$ and $`W_p=\operatorname{span}_{\bar\Omega}\{W_{D_p}(\bar x\circ I)\}`$.
The reduced range still contains one and the range of $\bar y$.
Indeed apply the residue function to the original range inclusion and use $\bar 1=1$.
By finite-family specialization, the entries of $\bar x$ generate the residue field
as a field over $\bar\Omega$.
The nonzero residue of $\theta$ was included explicitly in the eventual conditions.
The inequality $e>0$ is unchanged, since it is an inequality of natural numbers.
For the inclusion of the certificate, apply monotonicity of residue-image spans to the original inclusion.
By the left-side product and singleton equalities its reduced left side is

```math
 \operatorname{span}_{\bar\Omega}\{\bar\theta\}
       V_p^{N+e(r+1)+1}.
```

By the right-side product and power equalities, and the reduced determinant-family equality, its right side is $W_p^eV_p^N$.
These are all five clauses of the reduced certificate w558391.

The specialization of $`E`$ is exact as well.
The three selected product and singleton equalities identify it with

```math
 \mathcal R(E)=
   \operatorname{span}_{\bar\Omega}\{\overline{\theta^{r+2}}\}
        W_p V_p^{(r+2)-(r+1)}.
```

Integrality of $\theta$ gives $\overline{\theta^{r+2}}=\bar\theta^{r+2}$.
The natural subtraction in the exponent of $V_p$ equals one.
Thus this is $E_{r+2,1}$ for the reduced certificate.
In particular the proof transfers the actual subspace appearing in the target, not only an upper bound for its dimension.

[P.M90873, lines 148–157](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M90873.lean#L148-L157); [reading edition](../../Edition/P/AdditionalResults/R/ReductionOfDeterminantsAndSpans.lean#L154-L163). Application of the key theorem.

The hypotheses of w820043 give $p=mj+1$ and $J+e\ell=(m-1)j+1$.
Since $m=e(r+2)+1$, the latter becomes $J+e\ell=e(r+2)j+1$.
The strict prime bound implies $m(N+e\ell+\ell+1)<mj$.
As $m>0$, cancellation gives $N+e\ell+\ell+1<j$.
In particular $\ell\le j$.
Since $r+2\ge1$, one has $j\le(r+2)j$.
The positive $e$ also gives $j\le e(r+2)j$.
Combining the equality for $J+e\ell$ with these inequalities proves $N\le J$ and $0<J$.
It also gives the required $\ell\le(r+2)j$.
All numerical hypotheses of w369628 hold with $a=r+2$.

Use the reduced certificate, the specialized base and full frames, the given reduced Cartier operator and the simultaneous homogeneous-relation assertion.
For a tuple whose reduced Wronskian is nonzero, rewrite it as the residue of the old Wronskian, then apply that assertion.
The key theorem now supplies w813283 with target $\mathcal R(E)$ and witness space

```math
 \mathcal R(E)^J\operatorname{span}_{\bar\Omega}
                   \{\bar\theta^{m\ell}\bar d\}.
```

The assumption $\theta^{m\ell}d\in K$ implies its residue lies in $\mathcal R(K)$ by the generator inclusion.
Integrality of $\theta$ and $d$ identifies that residue with $\bar\theta^{m\ell}\bar d$.
The singleton span of this element is therefore contained in $\mathcal R(K)$.
Multiplying the inclusion by $\mathcal R(E)^J$ gives the inclusion of the two witness spaces.
Apply w863920 to enlarge the witness space to $\mathcal R(E)^J\mathcal R(K)$.
For each target element the original witness and all its scalar identities remain valid.
This proves the predicate w449706 with numerical parameter $e\ell$, hence the assertion w197272.
Because the prime was arbitrary in the joint eventual conditions, the conclusion has the original eventual quantifiers over compatible structures, operators and indices.

[P.M30292, lines 92–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L92-L94) records the assembly: w039880 is w369628 by v233583; w859924 is w859282 by w446696; and w824007 applies w067502 to those two assertions and the frame existence and restriction inputs w018664 and w617276.
The result is the key spanning step used later in the fibre-power argument.

## Cartier operators on independent products and their reduction spans

The preceding certificate and filtration statements concern one extension $R/\Omega$.
To propagate the spans to several embeddings of $R$ into a common field $L$, the original proof introduces the product compatibility statement w743359.
Its definition is [P.M32608 29–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32608.lean#L29-L31) ([reading 35–37](../../Edition/P/AdditionalResults/M/ModPSpanWitnessesAndAnalyticLifts.lean#L35-L37)).
First the Cartier image lies in the product of the target submodules. To get equality with that product, multiply $G$ by a bounded power of the $k$-span of $1$ and the base coordinates, apply Cartier, then take the $`\Omega`$-span.
The latter uses the additional Cartier image condition on the original factor.
Neither conclusion asserts that the Cartier operator is multiplicative.

### The coefficientwise Cartier expansion

For [P.M99007 13–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99007.lean#L13-L35) ([reading 18–40](../../Edition/P/AdditionalResults/C/CartierOperatorOnTensorProducts.lean#L18-L40)), original w066486, write $`t=(t_l)_{l\in\sigma}`$ for the base tuple in $`\Omega`$ and $`y=(y_j)_{j\in\tau}`$ for the relative tuple in $R$.
Let $\iota_i:R\to L$ be the given $`\Omega`$-embeddings, indexed by the finite set $I$.
Use $C_0,C_R,C_L$ for the three specified Cartier operators, respectively on the tuples $t$, $(t,y)$ and $(t,\iota_i(y_j))_{i,j}$.
All three have the same characteristic parameter $`p`$.
The source assumes their Cartier properties, not an arbitrary family of additive maps.

A multi-index $\gamma$ on the disjoint union $\sigma\sqcup\tau$ takes values in $\operatorname{Fin}(p)$.
The Cartier expansion property of $C_R$ gives, separately for each $g_i\in R$, a family of coefficients $h_i(\gamma)\in R$ with

$$
g_i=\sum_\gamma h_i(\gamma)^p
\left(\prod_l t_l^{\gamma(l)}\right)
\left(\prod_j y_j^{\gamma(j)}\right).
$$

The products involving $t$ are interpreted through the structure map into $R$.
The same expansion is made for every $i$.
No compatibility among the chosen coefficients $h_i$ is required.

Apply $\iota_i$ to each equality and multiply the resulting finite sums.
Since each $\iota_i$ fixes $`\Omega`$, the base-coordinate monomials can be collected into one coefficient.
An index for the resulting sum is a family $\Gamma=(\gamma_i)_{i\in I}$.
For this family put

$$
a_\Gamma=\prod_i\prod_l t_l^{\gamma_i(l)},\qquad
H_\Gamma=\prod_i\iota_i(h_i(\gamma_i)),\qquad
Y_\Gamma=\prod_{i,j}\iota_i(y_j)^{\gamma_i(j)}.
$$

Then

$$
\prod_i\iota_i(g_i)=\sum_\Gamma H_\Gamma^p(a_\Gamma\cdot Y_\Gamma).
$$

Here the coefficient $a_\Gamma$ is in $`\Omega`$, whereas $H_\Gamma$ and $Y_\Gamma$ are in $L$.
The factorization uses multiplicativity of the embeddings and of the $`p`$th power, before applying the Cartier operator.
It does not use multiplicativity of the operator.

Multiply this equality by $c\in\Omega$.
Additivity of $C_L$ and its Frobenius-semilinearity transform the summand with index $\Gamma$ into

$$
H_\Gamma C_L(ca_\Gamma Y_\Gamma).
$$

The relative-monomial rule w392675, invoked at original line 27, says that this term is zero unless

$$
\gamma_i(j)+1=p\qquad\text{for every }(i,j)\in I\times\tau.
$$

For a surviving index its coefficient is $C_0(ca_\Gamma)$.
Define

$$
w(c,\Gamma)=
\begin{cases}
C_0(ca_\Gamma),&\text{if every relative exponent is }p-1,\\
0,&\text{otherwise}.
\end{cases}
$$

The source defines this function before choosing the expansions of the $g_i$.
In particular it depends only on the frame, the multi-index, and the scalar.

To express the remaining factors using $C_R$, use the reversed indices in $\operatorname{Fin}(p)$.
The value of the reversed index is $p-1-\gamma(l)$.
Define

$$
u(\gamma)=\prod_l t_l^{p-1-\gamma(l)}.
$$

The reversal is applied only to the base exponents in this definition.
On a surviving index all relative exponents already equal $p-1$, so their reversed indices have value zero.
The complementary-monomial extraction property of $C_R$ therefore gives

$$
C_R(u(\gamma_i)g_i)=h_i(\gamma_i).
$$

The source obtains this by rewriting the original expansion with the complementary-monomial identity at lines 32–34.
The factor belonging to a relative coordinate in that identity is one because its complementary exponent is zero.
Substituting into the product of embedded coefficients gives the claimed expansion

$$
C_L\left(c\prod_i\iota_i(g_i)\right)
=\sum_\Gamma w(c,\Gamma)
   \prod_i\iota_i\bigl(C_R(u(\gamma_i)g_i)\bigr).
$$

If an index does not satisfy the relative condition, both sides of the summand comparison are zero by the definition of $w$ and the relative-monomial rule.
This completes the two branches of the termwise equality.
The formula expresses the large Cartier image through a finite sum of products of the smaller Cartier images.

### One submodule power contains every base monomial with exponents below $`p`$

The separate elementary lemma w318077 is [P.M99007 37–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99007.lean#L37-L42) ([reading 42–47](../../Edition/P/AdditionalResults/C/CartierOperatorOnTensorProducts.lean#L42-L47)).
Let $T$ be a $k$-submodule of a field, containing $1$ and each member of a finite tuple $t$.
For $\gamma:\sigma\to\operatorname{Fin}(p)$, the factor $t_l^{\gamma(l)}$ belongs to $T^{\gamma(l)}$.
The remaining $p-1-\gamma(l)$ factors can be filled by powers of the element $1\in T$.
Consequently

$$
t_l^{\gamma(l)}=
t_l^{\gamma(l)}1^{p-1-\gamma(l)}
\in T^{p-1}.
$$

The subtraction is legitimate because the index is strictly below $`p`$.
Taking the product over $l$ gives

$$
\prod_l t_l^{\gamma(l)}\in T^{|\sigma|(p-1)}.
$$

The use of the unit is essential: without it a smaller submodule power need not be contained in a larger power.
In the application below the base tuple is indexed by $\tau$ rather than $\sigma$, so the exponent becomes $|\tau|(p-1)$.

### Containment and equality of the product Cartier image

The proof of w743359 is w715666 in [P.M99007 43–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99007.lean#L43-L88) ([reading 48–93](../../Edition/P/AdditionalResults/C/CartierOperatorOnTensorProducts.lean#L48-L93)).
For any $`\Omega`$-submodule $U\subset R$ write

$$
P(U)=\prod_{i\in I}\iota_i(U)
$$

for the product submodule of $L$; this is the linear span of products of individual images, not the Cartesian product of the spaces.
The hypotheses give $`\Omega`$-submodules $\Theta,F\subset R$ such that $C_R(\Theta)\subset F$.
The proof first constructs $C_0$ from the given base frame and uses the expansion w066486.

For any family $g_i\in\Theta$ and scalar $c\in\Omega$, each $u(\gamma_i)g_i$ remains in $\Theta$, since $u(\gamma_i)$ is an $`\Omega`$-scalar.
Thus $C_R(u(\gamma_i)g_i)$ lies in $F$.
Its image under $\iota_i$ belongs to the corresponding mapped submodule.
Each product in the expansion belongs to $P(F)$.
Closure under scalars and sums puts the complete expression in $P(F)$.
The product-span criterion at original line 48 now gives

$$
C_L(cx)\in P(F)\qquad(x\in P(\Theta),\ c\in\Omega).
$$

Taking $c=1$ yields the first conclusion.
The stronger assertion with arbitrary $c$ is needed because the product submodule is an $`\Omega`$-span, and the Cartier operator is not assumed $`\Omega`$-linear.

For the equality assertion, assume the additional Cartier image condition w813283.
Its definition is [P.M32608 13–13](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32608.lean#L13) ([reading 19](../../Edition/P/AdditionalResults/M/ModPSpanWitnessesAndAnalyticLifts.lean#L19)).
It provides, for each $h\in F$, a witness $g\in\Theta$ such that for every $c\in\Omega$,

$$
C_R(cg)=C_R\left(c\prod_j y_j^{p-1}\right)h.
$$

Let $G$ be the given $k$-submodule of $L$ with $\operatorname{span}_\Omega G=P(\Theta)$.
Set

```math
T=\operatorname{span}_k\bigl(\{1\}\cup\{t_l:l\in\tau\}\bigr),\qquad
q=|\tau|(p-1).
```

The coordinates in the definition of $T$ are regarded as elements of $L$.
Since they all come from $`\Omega`$, extending scalars sends $T$ to the unit submodule $\Omega\cdot1$.
The inclusion into this unit submodule is checked on each spanning generator.
The reverse inclusion follows because $1$ is a spanning generator of $T$.

Extension of scalars commutes with submodule multiplication and powers.
It follows that

$$
\operatorname{span}_\Omega(T^qG)=P(\Theta).
$$

Every element of $T^qG$ therefore lies in $P(\Theta)$.
The containment already proved yields

$$
\operatorname{span}_\Omega C_L(T^qG)\subseteq P(F).
$$

The proof of the opposite inclusion does not claim a preimage in $G$ for every element of $P(F)$.

First it proves the auxiliary assertion at original lines 74–78:
for $x\in\operatorname{span}_\Omega G$ and $c\in\Omega$,

$$
C_L(cx)\in\operatorname{span}_\Omega C_L(T^qG).
$$

To check the assertion, reduce by the $`\Omega`$-span inclusion criterion to $x\in G$ and an arbitrary scalar $c$.
Expand $c$ over the base monomials using the Cartier frame on $`\Omega`$:

$$
c=\sum_\gamma v(\gamma)^p\prod_l t_l^{\gamma(l)}.
$$

Additivity and Frobenius-semilinearity give

$$
C_L(cx)=\sum_\gamma v(\gamma)
 C_L\left(\left(\prod_l t_l^{\gamma(l)}\right)x\right).
$$

By w318077 the monomial in parentheses lies in $T^q$.
Each Cartier image in this sum belongs to the generating set of the desired span.
The coefficients $v(\gamma)$ lie in $`\Omega`$.
This verifies the auxiliary assertion without requiring $G$ to be closed under $`\Omega`$-scalars.

For a generating product $\prod_i\iota_i(h_i)$ of $P(F)$, choose the witnesses $g_i\in\Theta$ supplied by the Cartier image condition.
Put

$$
a=\prod_l t_l^{p-1},\qquad
Y=\prod_j y_j^{p-1}.
$$

The auxiliary assertion places $C_L(a\prod_i\iota_i(g_i))$ in the desired span.
To identify this value, apply the formula w066486 with the same scalar $a$ to the two families $g_i$ and $h_i^pY$.
The witness condition and Frobenius-semilinearity give, for every $u\in\Omega$,

$$
C_R(ug_i)=C_R(uY)h_i=C_R(u h_i^pY).
$$

Thus the two sums furnished by w066486 coincide.
This proves that the Cartier value on the witness product equals the value on the product of the $h_i^pY$.

The product in the second value is

$$
\prod_i\iota_i(h_i^pY)=
\left(\prod_i\iota_i(h_i)\right)^p
\prod_{i,j}\iota_i(y_j)^{p-1}.
$$

Pull the first factor out of the Cartier operator using Frobenius-semilinearity.
The remaining Cartier value is

$$
C_L\left(a\prod_{i,j}\iota_i(y_j)^{p-1}\right)=1.
$$

This is the relative-monomial rule followed by the base Cartier value at the monomial with every exponent $p-1$.
The required indices exist because $p>0$; the proof explicitly obtains this from the prime hypothesis.
The entire value is therefore $\prod_i\iota_i(h_i)$.
Every generating product of $P(F)$ belongs to the span, proving

$$
\operatorname{span}_\Omega C_L(T^qG)=P(F).
$$

The exponent $q$ is determined by the base tuple alone, not by the number of embeddings or by the dimension of $G$.

### Reduction of product submodules and the common Cartier operator

The next module establishes the compatibility needed to use the preceding product
argument after reduction at a prime. Its proof is not a new Cartier construction:
it transports the given frames and uses the product statement already proved.

Source: [P.M69922, lines 14–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69922.lean#L14-L143).
Reading edition: [ReducedProductSubmodules, lines 20–149](../../Edition/P/AdditionalResults/R/ReducedProductSubmodules.lean#L20-L149).

For the auxiliary frames in characteristic zero, the ground field here is
$\overline{\mathbb Q}$. Declaration w510753 uses its algebraic closedness to
turn the relevant finitely generated extension into a regular extension:
the minimal polynomial of an algebraic element has degree one.
Declaration v099498 packages the frame using its duality, independence,
finiteness and commutation conditions. These are the preliminary results
used when applying the frame-reduction axiom; they do not assert that
an arbitrary characteristic-zero derivation admits a Cartier operator.

**Product submodules (v784864, w898319, w106505; original lines 20–35).**

For a finite family of embeddings $\iota_i:R\to L$ over $`\Omega`$, write

$$
 P(U)=\prod_i\iota_i(U).
$$

Here each image is a linear-map image of a submodule, and the outer product is
a product of submodules in the common field $L$.
In particular, the product is not the Cartesian product of the underlying sets.
The original definition uses precisely the finite product of these images.

A commutative-semiring rearrangement, v784864, records the identity

```math
 (M^{m+1}B^{q(m+2)})^j
 (M^{1+Am}KB^{q(m+2)A})
 =
 B^{q(m+2)(j+A)}
 (M^{(m+1)j+1+Am}K).
```

It will be used with submodule multiplication.
No inequality or divisibility hypothesis on the natural-number exponents is
needed for this identity.

Mapping products and powers through each embedding gives

$$
 \iota_i(U^nK)=\iota_i(U)^n\iota_i(K).
$$

Taking the product over the finite index set and regrouping the factors proves

$$
 P(U^nK)=P(U)^nP(K).
$$

This is w898319; the regrouping does not require the images of the
different embeddings to have trivial intersections.

For w106505, consider the set

```math
 S_U=\{\prod_i\iota_i(u_i):\ \forall i,\ u_i\in U\}.
```

Each individual image submodule is the span of the image of the underlying
set of $U$. Multiplying these spans expresses their product as the span
of products of generators. A generator in this latter description has
one element of $\iota_i(U)$ for each $i$.
For every such element choose a preimage $u_i\in U$.
The resulting product lies in $S_U$, since its factors agree
coordinate by coordinate with the original product.
Conversely, every product defining $S_U$ is a product of elements of the
image submodules.
Thus the sets of generating products coincide and

$$
 P(U)=\operatorname{span}_{\Omega} S_U.
$$

**Changing the scalar field (ex, w538789, v537254; original lines 38–59).**

For a $k$-submodule $A\subseteq L$, let

$$
 E(A)=\operatorname{span}_{\Omega}(A:L).
$$

The map ex is a monoid homomorphism on submodules.
The unit is the span of $1$; spanning it again over $`\Omega`$ gives the
unit submodule over $`\Omega`$.
For multiplication, the product $AB$ is the span over $k$ of products
of one element from each submodule.
The tower rule for spans permits replacing this inner $k$-span by its
set of generators when taking the outer $`\Omega`$-span.
The span of these products is $E(A)E(B)$.
Consequently w538789 gives

$$
 E(A^nK)=E(A)^nE(K).
$$

Let $B$ be the $k$-span of $1$ and the base coordinates $t$.
All its generators lie in the copy of $`\Omega`$ in $L$.
It follows that $E(B)\leq 1$ as submodules over $`\Omega`$.
In the hypotheses of v537254, write $M$ and $\mathcal K$ for the
two submodules over $k$ satisfying

$$
 E(M)\leq P(V),\qquad E(\mathcal K)=P(K).
$$

If

$$
 g\in B^e(M^n\mathcal K),
$$

then $g$ belongs to the $`\Omega`$-span of this product.
The homomorphism ex identifies that span with

$$
 E(B)^e(E(M)^nE(\mathcal K)).
$$

Monotonicity of submodule multiplication and of natural-number powers
therefore places $g$ in $P(V)^nP(K)$.
Using w898319, the latter is $P(V^nK)$.
The factor $B^e$ disappears only after changing scalars;
it need not disappear from the original $k$-submodule.

**Compatibility of residue embeddings (w731930, w536965; original lines 62–68).**

The residue notation below always refers to the valuation subrings
and correspondence data in the statement.
In w731930 the three corresponding valuation subrings supply the
structure maps on residue fields.
To verify the scalar-tower law, take an element of the lowest residue field
and choose an integral representative using w806458.
The correspondence identity w315637 identifies each of its images with
the residue of the corresponding image of that representative.
The two original embeddings compose as the original scalar tower requires.
Their residues consequently agree.
This proves the required scalar-tower instance.

Suppose the reduction of an embedding $\iota$ is $\bar\iota$
and the residue compatibility holds on the specified elements.
For the reduction-span operation of the source,
the image of a reduced span under $\bar\iota$ is the span of the
images of its generating residues.
By the compatibility identity, those generators are exactly the residues
of the original images under $\iota$.
The two spans agree by equality of the generating image sets.
This is w536965; the proof uses the linear-map image of a span
and composition of images rather than a claim that reduction is
a field homomorphism on the entire unreduced field.

**The products of integral lifts (w859727; original lines 73–85).**

Fix the prime and the correspondence instances required by the declaration.
Use $\rho_R$ and $\rho_L$ for the residue operations in its hypotheses.
Let $F$ be a submodule of the reduced field of $R$ with

$$
 F\leq \operatorname{red}(V).
$$

Set

```math
 S_F=\{u\in V:\ u\text{ is integral and }\rho_R(u)\in F\}.
```

The corresponding reduced embeddings are denoted by $\bar\iota_i$.
The compatibility hypothesis asserts that integral elements map to
integral elements and that their residues commute with these embeddings.

For $u_i\in S_F$, the product of the $\iota_i(u_i)$ is integral.
Its residue is

$$
 \rho_L\bigl(\prod_i\iota_i(u_i)\bigr)
   =\prod_i\bar\iota_i(\rho_R(u_i)).
$$

Each factor on the right belongs to $\bar\iota_i(F)$.
The residue of the product is therefore a generator of the product
submodule of these images.

For the reverse inclusion, w106505 reduces the problem to a product of
the $\bar\iota_i(f_i)$ with $f_i\in F$.
Since $F\leq\operatorname{red}(V)$, each $`f_i`$ lies in
$\operatorname{red}(V)$.
The lifting result w538126 supplies an element $u_i\in V$
which is integral and whose residue is exactly $`f_i`$.
In particular $u_i\in S_F$.
The residue of their product maps to the required generating product.
Taking spans proves the equality

```math
 \operatorname{span}_{\bar\Omega}
 \{\rho_L(\prod_i\iota_i(u_i)):u_i\in S_F\}
 =
 \prod_i\bar\iota_i(F).
```

The reverse inclusion uses the stated lifting lemma, not an assumption
that arbitrary elements of a span of residues are individually residues.

**The finite intersections of reduction conditions
(w123296, hom, w115084, w139160, w294552; original lines 88–119).**

All eventual statements here are on the source's prime filter.
In w123296 the reduction axioms give the correspondence conditions
for the pairs

```math
 (\overline{\mathbb Q},\Omega),\ (\overline{\mathbb Q},R),\ (\overline{\mathbb Q},L),\ (\Omega,R),\ (\Omega,L).
```

Intersecting these five eventual conditions gives the instances
simultaneously.
There is no assertion about every prime.

In hom, fix one of the embeddings $\iota_i:R\to L$.
Equip $L$ with the induced $R$-algebra structure.
Its restriction to the ground field agrees with the existing structure,
by the commutation property of the embedding.
The reduction axiom for this embedding supplies a compatible reduced
homomorphism on an eventual set of primes.
Since the index type is finite, the eventual conditions for all the
$\iota_i$ can be intersected.
For each resulting prime the homomorphisms are algebra homomorphisms over
the residue field of $`\Omega`$:
to verify this, lift a base residue to an integral element of $`\Omega`$
and use the compatibility of the corresponding structure maps and of
$\iota_i$.
The resulting maps have both the integral-element and residue
compatibility needed in w859727.

For a fixed natural number $j$, w115084 writes $U^j$ as the
product of $j$ copies of a finitely generated $\overline{\mathbb Q}$-submodule $U$.
The finite-product reduction axiom applies to this family.
Using its cardinality $j$ proves

$$
 \operatorname{red}(U^j)=\operatorname{red}(U)^j
$$

eventually.
The exponent $j$ is fixed before obtaining the eventual condition;
this lemma alone does not make the assertion uniform in unbounded $j$.

For w139160, choose a finite generating set $`s`$ for an $\overline{\mathbb Q}$-submodule $U$.
The finite-span axiom computes $`\operatorname{red}_{\overline{\mathbb Q}}(U)`$ by the span
over the reduced ground field of the residues of $`s`$.
It also computes the reduction over $`\Omega`$ of
$`\operatorname{span}_{\Omega}U=\operatorname{span}_{\Omega}s`$
using the same generating residues.
The scalar-tower identity w731930 makes the nested spans agree.
Hence eventually

```math
 \operatorname{span}_{\bar\Omega}\operatorname{red}_{\overline{\mathbb Q}}(U)
 =
 \operatorname{red}_{\Omega}(\operatorname{span}_{\Omega}U).
```

The finite generation is used to apply the finite-span axiom on
both sides.

Finally, in w294552, every $\iota_i(V)$ is finitely generated
because $`V`$ is finitely generated and the embedding is linear.
The finite-product axiom for this family expresses the reduction
of their product as the product of their reductions.
For each factor, w536965 exchanges reduction with its compatible
embedding.
This proves eventually, with the required correspondence instances,

```math
 \operatorname{red}_{\Omega}(P(V))
   =\prod_i\bar\iota_i(\operatorname{red}_{\Omega}(V)).
```

**A common reduced Cartier product statement
(w133764; original lines 120–143).**

This declaration is the application of w715666 from P.M99007.
It should be distinguished from declarations with the same original
obfuscated name in other namespaces.
It takes the product-compatibility assertion as a hypothesis,
together with the valuation family and the characteristic-zero frames
for the base, the single extension, and the extension containing all
the embedded relative coordinates.

The eventual frame-reduction conditions for $\Omega,R,L$ are
intersected with the required ground-field correspondence and the
prime condition.
The preliminary frame result v099498 supplies the characteristic-zero
input in each application.
For the resulting primes, the reduced frames give Cartier operators
on the reduced fields of $R$ and $L$.

Fix compatible reduced embeddings and any Cartier operators on the
two reduced coordinate systems satisfying the stated properties.
The first coordinate identity in the proof expresses the reduction of
the single-extension tuple $(t,y)$ as the tuple of the reduced base
and relative coordinates.
For the base part this is the correspondence identity for the structure map;
for the relative part it is the definition of the reduced tuple.

The second coordinate identity expresses the reduction of
$(t,\iota_i(y_j))$ as the tuple built from the reduced base coordinates
and the values $\bar\iota_i(\rho_R(y_j))$.
Its relative part uses the compatibility of the chosen reduced embeddings.
Its base part again follows from the structure-map identity.
These are the equalities e1 and e2 of the source.

With the residue scalar towers established by w731930,
the two identities transport the specifications of the reduced frames
and Cartier operators to exactly the form needed by w715666.
The source applies that theorem with the reduced fields and
the chosen reduced embeddings.
The first conclusion is the containment
of Cartier images of products of the relevant factor submodules.
For the second conclusion assume the Cartier image condition and let $G$ be a submodule over the residue field of $\overline{\mathbb Q}$ whose $\bar\Omega$-span is the product of the reduced copies of $\Theta$.
Let $T$ be the span over that residue field of $1$ and the reduced base coordinates in the product field.
Then the $\bar\Omega$-span of the $C'$-image of $T^{|\tau|(p-1)}G$ equals the product of the reduced copies of $F$.

This final step retains the universal quantifiers over compatible
reduced embeddings and over Cartier operators satisfying their
specifications.
It does not identify all possible Cartier operators without proof,
nor does it choose a new operator independently of the supplied frame.

### The exponent change and one step of reduction-span propagation

Source: [P.M61982, lines 12–146](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61982.lean#L12-L146) ([reading edition](../../Edition/P/AdditionalResults/R/ReductionExponentBookkeeping.lean#L18-L152)).

The argument uses the eventual product compatibility of P.M69922 to
transport a Cartier step on the single extension into the product field.
Its other major input is the previously established reduction-growth
statement w719631. The latter is invoked, not reproved, in this module.

**The arithmetic of the shifted exponents (v508012, v952775, v233583;
original lines 12–35).**

The first auxiliary declaration transports the height predicate w588642
when the derivative order is unchanged and the value bound is enlarged.
This is an application of monotonicity in the bound.
It does not permit increasing the derivative order.

For the numerical inequality v952775, suppose

$$
 c\leq c'+1,\qquad (q+1)(m+2)\leq c'.
$$

The first inequality gives

$$
 c(m+1)+q(m+2)\leq (c'+1)(m+1)+q(m+2).
$$

Subtracting the expression on the right from $c'(m+2)$
in integer arithmetic gives

$$
 c'-(m+1)-q(m+2)\geq 1.
$$

Therefore

$$
 c(m+1)+q(m+2)<c'(m+2).
$$

The strictness, including the case of equality in both hypotheses,
is needed in the valuation argument.

In v233583, let $B$ be the span over the ground field of
$1$ and the base coordinates $t$.
This submodule is finitely generated by the finite family of coordinates
together with $1$.
For fixed $m,q,N,i$, define the two submodules

$$
 G=M^{m+1}B^{q(m+2)},\qquad
 H=M^{1+(N+i)m}\mathcal K B^{q(m+2)(N+i)}.
$$

The given finite generation of $M,\mathcal K$, together with that of
$B$, permits applying the eventual product and power reduction lemmas
of P.M69922 to the fixed factors in these expressions.
Reduction also identifies $B$ with the span of the reduced
base coordinates and $1$.

At a prime in the resulting eventual set, take $j,J$ satisfying

$$
 p=(m+2)j+1+(m+2)(N+i),
 \qquad
 J+N=(m+1)(j+N+i)+1.
$$

These give the exact natural-number exponent identities

$$
 p-1=(m+2)(j+N+i),
 \qquad
 J-i=(m+1)j+1+(N+i)m.
$$

In the second identity the relation for $J+N$ first gives
$J=(m+1)j+1+(N+i)m+i$, so the subtraction is legitimate.
The commutative-semiring identity v784864 of P.M69922 now gives

```math
 \overline G^{\,j}\overline H
 =
 \overline B^{\,q(p-1)}
 \bigl(\overline M^{\,J-i}\overline{\mathcal K}\bigr).
```

Here a bar on a submodule denotes the reduction used by the original
declaration.
The exponent $j$, which varies with the prime, occurs on the already
reduced submodule $\overline G$.
The proof does not commute a reduction operation with a varying
unbounded power by invoking w115084.

**The input to the one-step construction (v122109, original lines 36–49).**

Write $P(V)$ for the product of the embedded copies of $`V`$, as in
P.M69922.
The hypotheses supply the characteristic-zero frames, including the
uniqueness condition for the frame derivation on the product field,
and the finitely generated submodules

$$
 V,\quad K,\quad M,\quad \mathcal K.
$$

The scalar-extension condition on the last of these is

$$
 \operatorname{span}_{\Omega}\mathcal K=P(K).
$$

The base coordinates $t$ belong to the range of the larger tuple $b$
used in the height estimates.
Every element of $M$ belongs to $P(V)$ and satisfies
the height predicate at order $m+2$ with the prescribed exponent $c$.
Elements of $\mathcal K$ satisfy the height predicate at order
$(m+2)(N+i)$ with the given exponent $c'$.
There is also the eventual Cartier containment on the reduced
single-extension submodule

$$
 V_p^{J-i}K_p.
$$

Set $s=m+2$, $q=|\tau|$, and

$$
 r=1+s(N+i).
$$

Use the same $G,H$ as in v233583 with this value of $q$.
The powers and products used to define them are finitely generated.
The source applies the reduction-growth statement w719631 with these
inputs and with $s,r$.
It obtains a finitely generated submodule $M'$.
The output includes the reduction-growth property for $M'$,
a containment principle against a finitely generated candidate
$`\Omega`$-submodule satisfying the required growth condition,
and a valuation comparison principle.
All three conclusions are used below; merely producing the
submodule $M'$ is not sufficient for v122109.

**Containment in the original product span (original lines 50–66).**

Use $P(V)$ as the candidate submodule in the containment principle.
It is finitely generated because it is a finite product of
linear-map images of the finitely generated submodule $`V`$.

Intersect the eventual conditions for compatible reductions,
the common Cartier product theorem, the exponent identity,
and the reductions of the product submodules and scalar spans.
Take an admissible prime for the growth condition, so $p=sj+r$.
Put $j_0=j+N+i$.
Then

$$
 p=sj_0+1.
$$

The corresponding value $J$ is characterized by

$$
 J+N=(m+1)j_0+1,
$$

which is exactly the condition for the single-extension
Cartier containment.
By the arithmetic above, $J-i=(m+1)j+1+(N+i)m$.

Take an element of the reduced input $\overline G^j\overline H$.
The exponent identity places it in

$$
 \overline B^{q(p-1)}
   (\overline M^{J-i}\overline{\mathcal K}).
$$

The original containment $M\leq P(V)$, followed by the
compatibility of product reduction, gives

```math
 \operatorname{span}_{\bar\Omega}\overline M
 \leq \prod_\ell\bar\iota_\ell(V_p).
```

The scalar-extension condition on $\mathcal K$, together with
w139160 and w294552, similarly identifies

```math
 \operatorname{span}_{\bar\Omega}\overline{\mathcal K}
 =\prod_\ell\bar\iota_\ell(K_p).
```

Thus v537254, applied over the reduced fields, places the input in

$$
 \prod_\ell\bar\iota_\ell(V_p^{J-i}K_p).
$$

The first conclusion of the common Cartier product statement
maps this product submodule into
$\prod_\ell\bar\iota_\ell(V_p)$, by the given containment for the
single-extension Cartier operator.

Product reduction identifies the latter submodule with the reduction
of $P(V)$.
The lifting lemma supplies the required integral representative from
$P(V)$ for the reduced output.
These verifications establish the candidate growth condition.
The containment conclusion of w719631 therefore yields

$$
 M'\leq P(V).
$$

**The improved height bound (original lines 67–92).**

The height conclusion has to be checked for the derivation permitted
by the target predicate and for the relevant valuation ring.
The uniqueness assumption identifies that derivation with the
product-field derivation used in the construction.

For the chosen valuation, write $h$ for the height parameter of $b$.
The source obtains $h\geq1$ from w017923 and chooses
a nonzero element $\beta$ of value $h$ using w549013.
The element $1$ has value at most $h$, and each base
coordinate has value at most $h$, because $t$ is contained
in the range of $b$.
The span $B$ therefore has the height bound of order zero with
value bound $h$.

By the height lemmas for powers and products, $G$ has order
$s(m+1)$ and value bound

$$
 h^{c(m+1)+qs}.
$$

For $H$, the order is

$$
 s(1+(N+i)m)+s(N+i)
 =s(1+(N+i)(m+1)).
$$

Equivalently this is $r(m+1)+1$, where $r=1+s(N+i)$.
Its bound is the product of the bounds on its three factors,
namely

$$
 h^{c(1+(N+i)m)+c'+qs(N+i)}.
$$

The two different orders match those required by the valuation
comparison conclusion of w719631 with the parameter $m+1$.

Define the target exponent

```math
 e=\max\{c-1,(q+1)s\}.
```

The natural-number subtraction in this formula is the subtraction
from the original statement.
In particular $c\leq e+1$, also when $c=0$.
Moreover $(q+1)s\leq e$.
By v952775,

$$
 c(m+1)+qs<es.
$$

Use $\beta^e$, which is nonzero, in the valuation comparison.

If $h=1$, all the displayed powers of $h$ equal $1$.
The non-strict bounds on both $G$ and $H$ give the second
alternative of the valuation comparison.
In this case no strict inequality between their values is claimed.

If $1<h$, the strict exponent inequality gives

$$
 h^{c(m+1)+qs}<h^{es}.
$$

This is the first alternative of the valuation comparison;
in this branch the stronger condition on $G$ suffices.
In both branches its conclusion bounds the elements of $M'$
at order $(m+1)+1=s$, with value bound

$$
 v_O(\beta^e)=h^e.
$$

This establishes the claimed height exponent
$`\max\{c-1,(|\tau|+1)(m+2)\}`$.

**Propagation of the reduced span (original lines 93–110).**

The remaining conclusion concerns a Cartier step with both the
containment and the image hypotheses w446596.
Intersect the eventual reduction conditions with the
growth property of $M'$, the common Cartier product statement,
and the eventual lower bound on $`p`$ by $r$.

For an admissible prime $p=sj_0+1$, the latter inequality gives
$j_0\geq N+i$.
Write $j=j_0-(N+i)$.
Then $p=sj+r$, as required by the growth condition for $M'$.

Let $F,F'$ be the reduced submodules in the hypothesis of the
propagation statement.
The source's target span $T$, generated by reduced products
of integral lifts belonging to $`V`$ and reducing into $F'$,
is identified by w859727:

$$
 T=\prod_\ell\bar\iota_\ell(F').
$$

Write $P_p(U)=\prod_\ell\bar\iota_\ell(U)$ for brevity.

The assumed generation property for $M$ says that $P_p(F)$
is generated over the reduced base field by its intersection
with the residues of elements of $M$.
Define the submodule over the reduced ground field

$$
 M_0=(P_p(F)\text{ with scalars restricted})
       \cap\overline M.
$$

The generation property gives

$$
 \operatorname{span}_{\bar\Omega}M_0=P_p(F),
 \qquad M_0\leq\overline M.
$$

The equality is obtained using the two inclusions of the span:
its generators lie in $P_p(F)$, and the assumed generators
of $P_p(F)$ lie in $M_0$.

Now take

$$
 D=M_0^{J-i}\overline{\mathcal K}
$$

as the ground-field submodule in the second conclusion of
the common Cartier product theorem.
Its scalar extension is

```math
 \operatorname{span}_{\bar\Omega}D
 =
 P_p(F)^{J-i}P_p(K_p)
 =
 P_p(F^{J-i}K_p).
```

Here the first equality uses the scalar extension of
$\overline{\mathcal K}$, and the second uses w898319.
The Cartier image condition on $F^{J-i}K_p$ with target $F'$
therefore gives

$$
 \operatorname{span}_{\bar\Omega}
 C_L\bigl(\overline B^{q(p-1)}D\bigr)
 =P_p(F')=T.
$$

For every generator $C_L(x)$ on the left,
the inclusion $M_0\leq\overline M$ and the exponent identity
give

$$
 x\in\overline G^j\overline H.
$$

The growth property of $M'$ identifies this output as
a residue of an element from $M'$.
At the same time it belongs to $T$, by the displayed equality.
All the generators on the left therefore belong to the
intersection of $T$ with the residues of $M'$.
Taking their span proves the required generation property for
$F'$.
This is a propagation of spanning, rather than a statement that
$M'$ maps surjectively onto the entire residue field.

**Assembly of the finite family of steps (w002291, original lines 112–146).**

The last declaration assembles the statement w885326.
Its inputs include the analytic-frame existence theorem w846000,
the independent-compositum theorem w896348, the Cartier product
compatibility w743359, and the reduction-growth theorem w719631.

The finite-generation conclusions of the independent-compositum
input and of the field towers give the required finitely
generated extensions of the algebraically closed ground field.
Regularity follows from the preliminary algebraically closed
field argument of P.M69922.
The source then applies the analytic-frame theorem to the
three coordinate systems: the base tuple, the tuple for the
single extension, and the tuple with all the embedded relative
coordinates.
In the last application it retains the uniqueness conclusion
for the derivation.
These are the hypotheses needed to apply v122109.

The first part of w885326, proved at original lines 125–131,
starts with a finitely generated $M$ whose scalar extension
equals $P(E)$ for a submodule $E\leq V$.
Choose a finite generating set $a$ of $M$.
The finite generation of $`V`$ implies finite generation of
$`E`$, since these are vector spaces over a field.
After intersecting the relevant eventual conditions,
the span of reduced products of lifts into $E_p$ is

$$
 P_p(E_p)=\operatorname{red}_{\Omega}(P(E)).
$$

The reduction of $P(E)=\operatorname{span}_{\Omega}M$
is the span of the residues of $a$, by the finite-span
reduction property.
Each of these generating residues belongs both to the target
submodule and to the residues of $M$.
This proves the initial generation condition.

For the second part, at original lines 132–146, the given
order $m$ is at least two.
Write it as $m_0+2$ for a natural number $m_0$.
For every $i$ in the finite index type
$\operatorname{Fin}(\rho+1)$, choose the exponent from the
given height-bound hypothesis for $\mathcal K_i$.
Apply v122109 with $m_0$, $i$, $K_i$ and $\mathcal K_i$.
Denote the resulting submodule by $M'_i$.

All these submodules satisfy the same height bound at order $m$
with exponent

```math
 \max\{c-1,(|\tau|+1)m\}.
```

They also lie in the same product submodule $P(V)$.
Define $M'$ to be their supremum over the finite index type.
Finite suprema of finitely generated submodules are finitely generated.
The height-bound submodule and $P(V)$ with restricted scalars
are both submodules, and every $M'_i$ lies in their intersection.
Consequently their supremum has the required two containments.

For the eventual propagation conclusion, intersect the
eventual conditions obtained from v122109 for each of the
finitely many indices.
At a prime in the intersection, the step indexed by $i$
gives generation by the residues of $M'_i$.
Since $M'_i\leq M'$, enlarging the generating residue set
to that of $M'$ preserves generation.
The same $M'$ thus works for all the finitely many indices.
This is the finite simultaneous choice in w885326; the proof
does not assert a simultaneous choice over an unbounded
index family.

### The precise interfaces for the propagation argument

The reduction-span generation condition in [P.M67406, lines 15–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67406.lean#L15-L17) ([reading edition](../../Edition/P/AdditionalResults/C/CartierReductionChains.lean#L21-L23))
uses two different kinds of subsets.
Declaration v379560 takes a submodule $`V`$ of $R$, a prime $`p`$ and
a subset $F$ of the residue field of $R$.
Its output is the subset

```math
 A(V,p,F)=\{g\in R:g\in V,\ g\in W(R,p),\ \rho_R(g)\in F\}.
```

In particular $F$ is not a submodule of the original field.
The second subset, denoted $M$ in w591806, is a subset of $L$.
The assertion quantifies over the correspondence of the valuation
subrings of the base $`\Omega`$ and the product field $L$.
For every submodule $T$ over the residue field of $`\Omega`$, it assumes

```math
 T=\operatorname{span}_{\bar\Omega}
 \{\rho_L(\prod_{i\in I}\iota_i(g_i)):\forall i,\ g_i\in A\}.
```

It then requires

$$
 T\leq \operatorname{span}_{\bar\Omega}(T\cap\rho_L(M)).
$$

The use of the entire intersection in the conclusion is important.
One is not required to lift each element of $T$ to an element of $M$.
The assertion concerns the span of those elements of $T$ that are
images of elements of $M$ under the specified residue operation.
Nor is integrality of the members of $M$ added to w591806:
the source writes the image of the set $M$ under w398963 directly.
The integral-lift requirement on the factors belongs instead to v379560.

The closure hypothesis w366016 in [P.M67406, lines 18–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67406.lean#L18-L19) ([reading edition](../../Edition/P/AdditionalResults/C/CartierReductionChains.lean#L24-L25))
uses w820043 with the same numerical parameters $m,N$.
For every allowed operator $C$ and index $J$ it requires

$$
 \forall i\leq\rho,\quad C(V_p^{J-i}K_{i,p})\subseteq V_p.
$$

This is only containment, not a claim that $C$ has the Cartier
image property on that entire input.
The submodule $V_p$ does not depend on $i$.
It is precisely this common ambient submodule that permits taking
the supremum of the individual outputs in the proof of w002291.

For comparison, the stabilization assertion w397929 in
[P.M67406, lines 27–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67406.lean#L27-L30) ([reading edition](../../Edition/P/AdditionalResults/C/CartierReductionChains.lean#L33-L36))
has additional hypotheses on the initial submodule $`E`$ and the
finite-dimensional ambient submodule $`V`$.
It assumes $\dim_\Omega V<\rho$ and $E\leq V$,
the analytic condition v887503 on the family $K$,
the closure hypothesis w366016,
and the initial image condition w449706.
Its eventual conclusion supplies functions $`F:\mathbb N\to \operatorname{Submodule}_{\bar\Omega}(\bar R)`$ and
$n:\mathbb N\to\mathbb N$ satisfying

$$
 F(0)=E_p,\qquad n(a)\leq\rho,\qquad
 E_p\leq F(a)\leq V_p.
$$

The transition is the full predicate w446596 on the pair

```math
 (F(a)^{J-n(a)}K_{n(a),p},\,F(a+1)).
```

The sequence also satisfies $F(a)=F(\rho)$ for every $a\geq\rho$.
This conclusion is distinct from the propagation theorem:
the stabilization assertion supplies the sequence of submodules
and indices, whereas the propagation assertion concerns the
generation property for a permitted step in such a sequence.
In particular, the proof of w002291 does not require the
dimension inequality or the initial certificate hypothesis of
w397929. Those hypotheses belong to the separate input.

The exact comparison principle used to construct the new
ground-field submodule is w719631 in
[P.M32608, lines 32–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32608.lean#L32-L37) ([reading edition](../../Edition/P/AdditionalResults/M/ModPSpanWitnessesAndAnalyticLifts.lean#L38-L43)).
The outer quantification w535948 fixes the valuation family,
the regular extension $L$ over the algebraically closed ground field,
the finite coordinate tuple $z$, and natural numbers $s,r$ with $s>0$.
It also requires finite generation of the two submodules $G,H$.
For every frame derivation $D$ satisfying w387038 on $z$,
w719631 supplies a finitely generated submodule $M'$ satisfying
the reduction-growth predicate with parameters

```math
 (W,z,s,G,\{r\},\,r'\mapsto H).
```

The singleton is the set of admissible offsets.
Thus in v122109 the offset is exactly $1+(m+2)(N+i)$,
not an arbitrary offset chosen separately for each prime.
The comparison against a candidate submodule $U$ quantifies over
a regular extension $`\Omega`$ of the ground field, a scalar tower
through $`\Omega`$, and a finitely generated $`\Omega`$-submodule
$U$ of $L$.
If $U$ satisfies the same reduction-growth predicate, the conclusion
is the inclusion of underlying sets $M'\subseteq U$.
No uniqueness of $M'$ is claimed.

The valuation part of w719631 applies to any valuation subring $O$
satisfying w927134, any natural $a$, and any nonzero $\beta\in L$.
Write $v=v_O$ and let $Q_D(O,d,g,\lambda)$ denote w588642,
keeping its derivative order $d$ and bound $\lambda$ separate.
The two sufficient alternatives are

$$
 \exists\gamma<v(\beta)^s,\quad
 \forall g\in G,\ Q_D(O,sa,g,\gamma)
$$

and

```math
 \left(\forall g\in G,\ Q_D(O,sa,g,v(\beta)^s)\right)
 \ \land\ \left(\forall\eta\in H,\ Q_D(O,ra+1,\eta,v(\beta)^r)\right).
```

Either alternative implies

$$
 \forall g\in M',\quad Q_D(O,a+1,g,v(\beta)).
$$

The strict bound in the first alternative must be a common
bound for the entire submodule $G$.
It is not enough to choose an unrelated value for each element.
The second alternative involves both submodules and requires
no strict bound.
These quantifiers explain the two cases $h=1$ and $h>1$ in
v122109, with the specific choice of $\beta^e$ made there.

Finally, the assembly is visible in
[P.M30292, lines 95–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30292.lean#L95-L101) ([reading edition](../../Edition/P/AdditionalResults/U/UniformBoundsPrerequisiteAssembly.lean#L100-L106)).
The declarations w858738 and w297791 establish w719631 and w743359
respectively.
The latter is exactly the product theorem w715666 from P.M99007.
Declaration w610646 obtains w885326 by applying w002291
to w018664, w006397, w297791 and w858738.
The first two supply the frame and independent-compositum inputs;
the last two supply product compatibility and reduction growth.
The stabilization theorem is supplied separately as w045353,
via the earlier assertion w719271.
The concluding application w211327 passes both w045353 and
w610646, along with the other previously established inputs,
to w217577 to obtain w350496.
The definition of that implication chain is w796709 in
[P.M67406, line 40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67406.lean#L40) ([reading edition](../../Edition/P/AdditionalResults/C/CartierReductionChains.lean#L46)).
This identifies the role of the product argument without substituting
it for the separate characteristic-zero stabilization argument.

---

Previous · [The local Jacobian estimate](LocalJacobian.md)

Next · [Adapted bases and regularity at every valuation](Regularity.md)
