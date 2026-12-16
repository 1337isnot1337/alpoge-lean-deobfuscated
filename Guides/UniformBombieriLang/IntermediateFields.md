# Taylor vanishing and intermediate fields

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## From Taylor vanishing to a smaller intermediate field

The descent of the order bound and the transfer of the dimension estimate are two different steps.
The former produces an intermediate field from a sufficiently high-order nonzero series; the latter bounds dimensions over every intermediate field of the specified transcendence degree.
Both steps use the Taylor coefficient symmetry, but neither asserts equality of the series themselves after changing the field or the Taylor frame.

In this subsection all original references are to project-04, at [the pinned source revision](https://github.com/Deicyde/alpoge-dec14/tree/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P).
We retain the characteristic-zero, finite-generation and relative algebraic-closedness hypotheses of the original statement interfaces.
In particular, relative algebraic closedness means that an element of the larger field algebraic over the smaller field belongs to the smaller field; it is not a claim that the smaller field is algebraically closed.

### The two coefficient tests

For a Taylor expansion $\tau$ of $K/k$, write

$$
W_m(u,c):\quad \sum_i [X^\beta]\tau(u_i)c_i=0\quad (|\beta|<m).
$$

Here the tuples have a common finite index set, and the order cutoff $m$ is a natural number.
The coefficients in this test are taken from the expansions of the $u_i$, not from those of their partners $c_i$.
For a finite-dimensional $`k`$-subspace $U$ of $K$ and two $`k`$-embeddings $x,x':K\to L$, the relation $R_a(x,x')$ means that for every $j>0$ and every pair of finite tuples with $u_i\in U^j$,

$$
W_{aj}(u,c)\quad\Longrightarrow\quad\sum_i x'(u_i)x(c_i)=0.
$$

The placement of the two embeddings matters: $x'$ acts on the power-subspace tuple, while $`x`$ acts on the coefficient tuple.
When $a\le b$, $R_a(x,x')$ implies $R_b(x,x')$: vanishing at all degrees below $bj$ implies vanishing below $aj$.
Thus a larger parameter makes the relation weaker, not stronger.

These are `W`, `R` and `R.mono` in [P.M19842, 128–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L128-L133); see [TranscendenceDegreeVanishingRelations, 134–139](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L134-L139).

The supplied Taylor symmetry (`w872537`) permits the interchange of the two coefficient tuples.
It gives $W_m(u,c)\Rightarrow W_m(c,u)$ by applying the symmetry to the same field and frame and commuting the scalar products.
The more general use involves an intermediate field $`F`$ and a Taylor expansion $`\tau'`$ over $`k`$ on $`F`$.
For $u_i\in K$, $c_i\in F$, put

```math
S_{\tau'}(u,c)=\sum_i C(u_i)\,\operatorname{map}_{F\to K}(\tau'(c_i)).
```

By expanding coefficients, the condition $\operatorname{ord}S_{\tau'}(u,c)\ge m$ says that all the sums of $u_i$ times the mapped coefficients of $\tau'(c_i)$ vanish in degrees below $m$.
The Taylor symmetry transports these identities to $W_m(u,\iota(c))$, where $\iota:F\hookrightarrow K$ is the field inclusion.
Conversely, applying the symmetry with the fields reversed transports $W_m(u,\iota(c))$ back to the coefficient identities for $S_{\tau'}(u,c)$.
Consequently the two tests are equivalent at every finite cutoff $m$.
Applying this equivalence to the ambient frame as well shows that

$$
\operatorname{ord}S_{\tau'}(u,c)=\operatorname{ord}S_\tau(u,\iota(c)).
$$

This is an equality in the extended natural numbers, so it includes the infinite order of the zero series.
In particular, either both series are zero or both are nonzero.
It does not require an identification of their variables or a coefficientwise identification of their series rings.

The proof is `W.symm` and `w272586` in [P.M19842, 155–162](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L155-L162); see [TranscendenceDegreeVanishingRelations, 161–168](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L161-L168).
The statement of Taylor symmetry itself is [P.M32806, 38–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L38-L40), [TaylorExpansionBoxesAndVanishingOrders, 44–46](../../Edition/P/AdditionalResults/T/TaylorExpansionBoxesAndVanishingOrders.lean#L44-L46).

### Propagating coefficient vanishing and composing relations

Suppose that the identities $W_m(c,u)$, for a fixed tuple $u$ and varying $c$, imply $\sum_i x'(u_i)x(c_i)=0$.
The coefficient induction `w998150` proves, for a multi-index $\alpha$ of degree $n$, that $W_{m+n}(c,u)$ implies

$$
\sum_i x'(u_i)x([X^\alpha]\tau(c_i))=0.
$$

At degree zero the constant-coefficient property of the Taylor expansion reduces the claim to the assumed implication.
At a positive degree choose an index $\ell$ with $\alpha_\ell>0$ and write $\alpha=\alpha'+e_\ell$.
The Taylor derivation $D_\ell$ satisfies

$$
[X^\beta]\tau(D_\ell c_i)=(\beta_\ell+1)[X^{\beta+e_\ell}]\tau(c_i).
$$

If $|\beta|<m+n-1$, the original vanishing at degree $|\beta|+1<m+n$ therefore gives the vanishing needed for the tuple $`(D_\ell c_i)_i`$ at cutoff $`m+n-1`$.
Apply the induction hypothesis to this differentiated tuple and the multi-index $`\alpha'`$.
The resulting sum is $`(\alpha'_\ell+1)`$, mapped into $`L`$, times the desired sum at $\alpha$.
The mapped integer is nonzero by characteristic zero and the injectivity of the field map.
Cancel it to obtain the required identity.

Now assume $R_a(x,x')$, $u_i\in U^j$, $j>0$, and $W_{2aj}(u,c)$.
For each $|\alpha|<aj$, symmetry first supplies the input of the preceding induction at cutoff $aj+|\alpha|$.
Indeed that cutoff is at most $2aj$, and the assumed relation $R_a$ applies after reversing the coefficient test.
We conclude that $\sum_i x'(u_i)x([X^\alpha]\tau(c_i))=0$ for all such $\alpha$.
Apply the Taylor symmetry across the two embeddings into $`L`$.
The result is

$$
\sum_i x'([X^\beta]\tau(u_i))x(c_i)=0\qquad (|\beta|<aj).
$$

It is important that the degree cutoff in the conclusion is $aj$, whereas the hypothesis used $2aj$.

To prove $R_a(x,x')\land R_a(x',x'')\Rightarrow R_{2a}(x,x'')$, view $`L`$ as a vector space over $K$ via $x'$.
For every $K$-linear form $\varphi:L\to K$, apply $`\varphi`$ to the last displayed sum.
Linearity makes the resulting identities precisely $W_{aj}(u,(\varphi(x(c_i)))_i)$.
The second relation gives $\sum_i x''(u_i)x'(\varphi(x(c_i)))=0$.
The linear-form lemma then reconstructs the unprojected identity $\sum_i x''(u_i)x(c_i)=0$.
For that lemma, choose a basis of the coefficient field extension as a vector space and take the finite union of the basis supports of all coefficients appearing in the sum.
Expanding each coefficient in this common finite set and interchanging the finite sums reduces the reconstructed identity to the vanishing for each basis-coordinate linear form.
No finite-dimensionality of $L/K$ is needed for this use of linear forms.

See `w998150`, `R.w324956`, `R.trans` and `v248192` in [P.M19842, 136–171](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L136-L171) and [10–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L10-L24); the corresponding reading ranges are [142–177](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L142-L177) and [16–30](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L16-L30).

### The tensor multiplication used in the field descent

The linear-relation descent below uses injectivity of a particular tensor multiplication map, not injectivity of the tensor multiplication map for arbitrary overlapping subfields.
The relevant source is P.M40362, which also constructs the common extension field needed for the later transcendence-degree contradiction.
For the scalar-extension argument take fields $k,K,F,L$ with the indicated $`k`$-algebra structures and a $`k`$-embedding $j:K\to L$.
The field $`L`$ is an extension of $`F`$ and the structural maps from $`k`$ agree.
Let $z$ be a transcendence basis of $K/k$, with $j(z)$ algebraically independent over $`F`$.
The injectivity conclusion will additionally assume characteristic zero and that $`k`$ is relatively algebraically closed in $K$.
In the application to the linear-relation descent, the ground field of this argument is the field called $`F`$ there; its coefficient extension is the field called $`E`$ there.

#### Extending injections through fractions and algebraic generators

The first lemma w348245 starts with injections $\mu:A\to L$ and $\mu':A\to L'$ from a commutative ring to fields.
Its further hypothesis is that every element of $`L`$ is a quotient $\mu(a)/\mu(b)$.
The map $\mu$ equips $`L`$ with its $A$-algebra structure.
Injectivity supplies faithful scalar multiplication, and the quotient hypothesis identifies $`L`$ as a fraction ring of $A$.
The fraction-ring lift applied to $\mu'$ gives a ring map $\alpha:L\to L'$.
The defining equality is $\alpha(\mu(a))=\mu'(a)$ for each $a\in A$.
There is no assertion that the resulting map is surjective onto $`L'`$.
This is the extension mechanism eventually used with the tensor algebra as $A$.

The helper w084031 has a different purpose: it turns algebraicity of a generating set into algebraicity of the generated field.
If $A$ is a $`k`$-subalgebra of $K$ and $`S`$ generates $K$ as an intermediate field over $`k`$, assume every member of $`S`$ is algebraic over $A$.
For any $x\in K$, the generation hypothesis places $`x`$ in the intermediate-field adjoin of $`S`$.
Induction on that adjoin reduces algebraicity of $`x`$ to the given algebraicity of $`S`$, the scalars from $`k`$, and closure under addition, inversion and multiplication.
The scalar case uses the inclusion of $`k`$ in $A$.
Thus every $x\in K$ is algebraic over $A$.
This works with a subalgebra $A$ rather than requiring that $A$ already be a field.
For w163539, choose a finite generating set of $K/k$ and use this result with its polynomial subalgebra.
The source then takes a transcendence basis contained in that finite generating set, so its index type is finite.
The finite transcendence basis obtained this way can be used without adding a finite-degree assumption to $K/k$.

See [P.M40362, 9–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40362.lean#L9-L23) (w348245, w084031, w163539) and [TensorLiftsOfFieldEmbeddings, 15–29](../../Edition/P/AdditionalResults/T/TensorLiftsOfFieldEmbeddings.lean#L15-L29).

#### Algebraic coefficients cannot create a linear relation

First take a finite $`k`$-linearly independent family $\psi_i\in K$ and coefficients $c_i$ in a field extension $L/K$, with all $c_i$ integral over $`k`$.
Here and throughout the independence proof $`k`$ has characteristic zero and every element of $K$ algebraic over $`k`$ belongs to the image of $`k`$.
Assume

$$
\sum_i\psi_i c_i=0.
$$

The lemma w820176 shows that each $c_i$ vanishes.
Let $E=k(c_i:i)$ inside $`L`$; it is finite-dimensional over $`k`$ because the family is finite and integral.
Characteristic zero makes this finite extension separable.
Choose a power basis of $E/k$, with generator $\eta$ and dimension $r$.
For each coefficient choose the polynomial $f_i\in k[T]$ supplied by the power basis, with $\deg f_i<r$ (in the source the bound is on natural degree) and $f_i(\eta)=c_i$.
The element $\eta$ is integral over $`k`$ and therefore over $K$.
Write $P=\minpoly_k(\eta)$ and $Q=\minpoly_K(\eta)$.
Both minimal polynomials are monic, and $Q$ divides the image of $P$ in $K[T]$.
The monic divisor integrality lemma makes every coefficient of $Q$ integral over $`k`$.
Such a coefficient is in $K$, and integrality implies algebraicity over $`k`$.
By the relative algebraic-closedness assumption it therefore lies in the image of $`k`$.
Consequently $Q$ lifts to a monic polynomial $q\in k[T]$ of the same natural degree.
Evaluation of the lifted polynomial at the generator in $`E`$ gives zero, since its image in $`L`$ is the evaluation of $Q$ at $\eta$.
The injection $E\to L$ reflects that equality.
Since $q$ is monic and nonzero, the power-basis root-degree estimate gives $r\le\deg Q$.
The proof uses this inequality rather than assuming in advance that the power basis over $`k`$ remains a basis after scalar extension.

Put $s=\deg Q$.
The powers $1,\eta,\ldots,\eta^{s-1}$ are linearly independent over $K$, by the minimal-polynomial power independence theorem.
The degree bounds on $f_i$ allow the expansion

```math
c_i=\sum_{\ell<s}[T^\ell]f_i\,\eta^\ell .
```

Coefficients with indices past the degree of $f_i$ are zero, so no additional powers are introduced by using the common index set $\ell<s$.
Substitution into the assumed relation and interchange of the two finite sums give

```math
\sum_{\ell<s}\left(\sum_i[T^\ell]f_i\,\psi_i\right)\eta^\ell=0.
```

Independence of the powers over $K$ implies that each parenthesized coefficient is zero in $K$.
For fixed $\ell$, all the scalars $[T^\ell]f_i$ belong to $`k`$.
Independence of the $`\psi_i`$ over $`k`$ therefore makes each of these scalars zero.
Reconstructing each $c_i$ by the displayed expansion proves the conclusion.
No assumption of independence of the $c_i$ is involved.

See [P.M40362, 24–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40362.lean#L24-L50), w820176, [TensorLiftsOfFieldEmbeddings, 30–56](../../Edition/P/AdditionalResults/T/TensorLiftsOfFieldEmbeddings.lean#L30-L56).

#### Independent coordinates after adjoining a coefficient field

For v163401 let $B$ be an $`F`$-subalgebra of $`L`$ containing $j(z_i)$ for all $i$.
The inverse image of $B$, with scalars restricted to $`k`$, contains the $`k`$-subalgebra $k[z]$.
Hence the restriction of $`j`$ to $k[z]$ can be regarded as a ring homomorphism to $B$.
It is injective by the injectivity of $`j`$, and its composition with $B\hookrightarrow L$ is the original restriction.
The conclusion records both this injectivity and the compatibility of the composition.
This permits algebraic relations over $k[z]$ to be transferred to relations over the target subalgebra.

If $`L`$ is generated by $j(K)$ as an intermediate field over $`F`$, apply that result with $B=F[j(z)]$.
The basis property of $z$ says that every element of $K$ is algebraic over $k[z]$.
The compatible injections transfer this algebraicity to the images $j(K)$ over $B$.
Use w084031, now with the ground field $`F`$, to deduce that $`L`$ is algebraic over $F[j(z)]$.
This is v784864; it requires the generation hypothesis on $`L`$.
When the index type of $z$ is finite and $\operatorname{trdeg}_F L=\operatorname{trdeg}_k K$, the tuple $j(z)$ has cardinality equal to $\operatorname{trdeg}_F L$.
Together with the algebraicity just established, the finite algebraically spanning tuple criterion proves that $j(z)$ is independent over $`F`$.
This is w774972, used in the common-field argument to certify the independence of a newly constructed copy of a basis.

Next use the case where the embedding of $K$ is the structural map of an extension $L/K$.
Assume again that the image of the transcendence basis $z$ of $K/k$ is independent over $`F`$.
Take a tuple $t$ in $`F`$ algebraically independent over $`k`$.
The independence-composition theorem gives a tuple independent over $`k`$,
with the image of $z$ first and the image of $t$ second.
Swapping the summands puts the image of $t$ first.
The sum criterion then gives independence of this first tuple over the algebra
generated by the second, namely the image of $k[z]$.
The compatible map from v163401 identifies this algebra with the appropriate subalgebra of $`L`$.
Since $K$ is algebraic over $k[z]$, independence extends from that base to $K$.
The result w091615 is precisely the independence of the image of $t$ over $K$.
This is why the polynomial evaluation over $K$ in the next step is injective even though the new coordinates were initially chosen over $`k`$.

See [P.M40362, 52–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40362.lean#L52-L72), v163401, v784864, w774972, w091615, [TensorLiftsOfFieldEmbeddings, 58–78](../../Edition/P/AdditionalResults/T/TensorLiftsOfFieldEmbeddings.lean#L58-L78).

#### Specializing a normalized coefficient relation

For spec take the independent family $\psi_i\in K$ and an $`F`$-coefficient relation $\sum_i c_i\psi_i=0$ in $`L`$.
The lemma rules out $`c_{i_0}=1`$ at a specified index.
It does not assume that the $c_i$ are algebraic over $`k`$.
Let $A=k[c_i:i]\subseteq F$ be the finitely generated $`k`$-algebra of the coefficients.
The finite-type normalization theorem provides an injective $`k`$-algebra map

$$
g:k[T_1,\ldots,T_s]\to A
$$

over which every element of $A$ is integral.
Define $t_\ell=g(T_\ell)$, regarded in $`F`$.
The evaluation map of these coordinates over $`k`$ is the composition of $g$ and the inclusion of $A$ in $`F`$.
Both maps are injective, so $t$ is independent over $`k`$.
Apply w091615 to see that the evaluation map

$$
\phi:K[T_1,\ldots,T_s]\to L,\qquad T_\ell\mapsto t_\ell,
$$

is injective.
The source regards $`L`$ as an algebra over this polynomial ring using $\phi$.
Let $B$ be its integral closure in $`L`$.
The constant-term map from $K[T]$ onto $K$ is surjective, so its kernel is maximal.
The injection $\phi$ gives an injective map from $K[T]$ to $B$.
The lying-over theorem for the integral extension gives a maximal ideal $Q$ of $B$ whose contraction is exactly the constant-term kernel.
In particular the quotient $\kappa=B/Q$ is a field.
Write $\pi:K[T]\to\kappa$ for the quotient map after inclusion into $B$.
Then $\pi(T_\ell)=0$ for every coordinate, since each variable is in the contracted ideal.
The restriction of $\pi$ to constant polynomials gives the field map $e:K\to\kappa$.
It preserves one, and hence is injective.
This specialization is defined on an integral closure, rather than by substituting zero directly into arbitrary field elements of $`F`$.

Let $u:A\to L$ denote the structural inclusion through $`F`$.
The two maps from $k[T]$ obtained by composing $u$ with $g$ and by mapping coefficients to $K$ then applying $\phi$ agree.
The proof checks this first on constant polynomials, where the scalar tower identities apply.
On each variable they agree by the definition of $t_\ell$.
Every $a\in A$ has a monic polynomial relation over the image of $g$.
Map its coefficients from $k[T]$ to $K[T]$.
The equality of the two maps proves that this mapped polynomial vanishes at $u(a)$ under $\phi$.
It remains monic under the coefficient map, so $u(a)$ belongs to $B$.
Thus all elements of $A$ can be specialized by the ring map $\gamma:A\to\kappa$ obtained by restricting $u$ to $B$ and taking the quotient by $Q$.
The source records the identity

$$
\gamma\circ g=e|_k\circ\operatorname{constantCoeff}.
$$

On constants this follows from the compatibility of the scalar maps.
On variables it follows from $\pi(T_\ell)=0$.
Consequently the monic relations of elements of $A$ specialize to monic relations over $`k`$ in $`\kappa`$.
In particular every specialized coefficient $`\gamma(c_i)`$ is integral over $`k`$.
The original relation also holds in $B$, since the images of $`\psi_i`$ as constant polynomials and all $u(c_i)$ belong there and the inclusion of $B$ into $`L`$ is injective.
Passing to the quotient yields

$$
\sum_i e(\psi_i)\gamma(c_i)=0 .
$$

The maps $e$ and $`e|_k`$ give $`\kappa`$ the compatible field-algebra structures required by w820176.
That lemma now applies to the original $`k`$-independent family $`\psi_i`$ with the integral coefficients $`\gamma(c_i)`$.
It forces every $`\gamma(c_i)`$ to vanish.
But if $`c_{i_0}=1`$ in $`F`$, then it is already one as an element of the subalgebra $A$.
The map $\gamma$ sends this element to one in the field $`\kappa`$.
This contradicts its vanishing, proving spec.
The argument does not require $\gamma$ to be injective; its preservation of one is what retains the normalized nonzero coefficient.

See [P.M40362, 74–130](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40362.lean#L74-L130), spec, [TensorLiftsOfFieldEmbeddings, 80–136](../../Edition/P/AdditionalResults/T/TensorLiftsOfFieldEmbeddings.lean#L80-L136).

#### Injectivity of the tensor multiplication

Return to a general $`k`$-embedding $j:K\to L$ as at the start of this section.
For v341924, consider a finite relation among the $j(\psi_i)$ with coefficients in $`F`$, where $\psi$ is independent over $`k`$.
If a coefficient $b_{i_0}$ is nonzero, multiply the entire relation by $b_{i_0}^{-1}$.
This gives a relation with coefficient one at $i_0$.
The restriction of the independent family to the finite support remains independent over $`k`$.
The $K$-algebra structure on $`L`$ induced by $`j`$ is compatible with its $`k`$-algebra structure because $`j`$ is a $`k`$-homomorphism.
The independent-coordinate and relative algebraic-closedness hypotheses are exactly those of spec.
The normalized relation contradicts spec, so all coefficients of the original relation vanish.
This proves that the image under $`j`$ of every $`k`$-linearly independent family in $K$ is independent over $`F`$.

The tensor map v665522 is the $`F`$-algebra map

```math
\lambda_j:F\otimes_k K\to L,\qquad c\otimes a\mapsto c\,j(a).
```

It is constructed from the two commuting structural maps into the commutative field $`L`$.
The formula on simple tensors is the definitional equality w026404.
Choose a $`k`$-basis $(b_i)$ of $K$.
The corresponding tensor basis of $F\otimes_k K$ over $`F`$ consists of $1\otimes b_i$.
For an arbitrary tensor $p$, its image $\lambda_j(p)$ is the finite $`F`$-linear combination of the $j(b_i)$ with the coordinates of $p$ in this tensor basis.
The source proves this identity w390467 by equality of linear maps on the basis.
If $\lambda_j(p)=0$, the scalar-extension independence just proved forces every tensor-basis coordinate of $p$ to be zero.
The basis representation is an equivalence, so $p=0$.
This is w353679, the injectivity used in w231040 of the subsequent linear-relation descent.
The proof does not assume that $K$ and $`F`$ are subfields of $`L`$ with merely intersection $`k`$; it uses the stronger basis independence and relative algebraic-closedness assumptions explicitly.

The image of $\lambda_j$ contains $j(a)$ for every $a\in K$ by taking the tensor $1\otimes a$.
Since the image is an $`F`$-subalgebra, it contains the entire polynomial subalgebra $F[j(K)]$.
When $`L`$ is generated by $j(K)$ as a field over $`F`$, any $x\in L$ is a quotient of two elements of that subalgebra.
Taking tensor preimages of its numerator and denominator proves w551359.
In particular the quotient hypothesis for the fraction-field lift w348245 holds for $\lambda_j$.
This fraction representation itself only requires the field-generation hypothesis, not the independence hypothesis used for injectivity.

See [P.M40362, 133–157](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40362.lean#L133-L157), v665522, w026404, w390467, w551359, v341924, w353679, [TensorLiftsOfFieldEmbeddings, 139–163](../../Edition/P/AdditionalResults/T/TensorLiftsOfFieldEmbeddings.lean#L139-L163).

#### The compositum and its scalar field

The same tensor coordinates give the relative algebraic-closedness comparison w281695.
Retain the independence assumptions and suppose $`L`$ is generated by $j(K)$ over $`F`$.
Let $x\in L$ be algebraic over $`F`$.
Choose $p,q\in F\otimes_k K$ representing $x=\lambda_j(p)/\lambda_j(q)$ by the fraction representation.
The source first handles $\lambda_j(q)=0$: in this case field division by zero makes $x=0$, which is already in the image of $`F`$.
Otherwise $\lambda_j(p)=x\lambda_j(q)$.
Put $E=F(x)\subseteq L$.
As $`x`$ is algebraic, the extension $E/F$ is algebraic.
The independence of $j(z)$ over $`F`$ therefore extends to independence over $`E`$.
Apply v341924 with the coefficient field enlarged to $`E`$.
The family $j(b_i)$, for a $`k`$-basis $b$ of $K$, is independent over $`E`$.
Let $p_i,q_i$ be the respective finitely supported coordinates of the two tensors over $`F`$.
After mapping these coordinates into $`E`$, the cross-multiplied equality becomes a linear relation with coefficients $xq_i-p_i$.
The source implements that conversion by mapping the finitely supported coefficient functions and identifying their linear combinations before and after scalar extension.
Independence over $`E`$ makes $xq_i=p_i$ for each index.
There must be an index with $q_i\ne0$, because otherwise the tensor $q$ is zero and $\lambda_j(q)=0$.
At such an index $`x`$ is the image of $p_i/q_i\in F$.
This proves that $`F`$ is relatively algebraically closed in $`L`$.

For v584265, let $s:F\to F'$ and $j':K\to L'$ be the indicated $`k`$-embeddings, with $j'(z)$ independent over $F'$.
Equip $`L'`$ with an $`F`$-algebra structure through $s$ and its $F'$-algebra structure.
The scalar-tower equality follows from the compatibility of $s$ over $`k`$.
The independence of $j'(z)$ over $F'$ restricts to independence over $`F`$ via this injective coefficient map.
We thus have two injective multiplication maps from $F\otimes_k K$, one into $`L`$ using $`j`$ and one into $`L'`$ using $j'$ and $s$.
By w551359 the first map satisfies the quotient hypothesis of w348245.
Its fraction-field lift gives a ring homomorphism $\alpha:L\to L'$ agreeing with these two maps on all tensors.
For the tensor $1\otimes a$ this equality gives $\alpha(j(a))=j'(a)$.
For the tensor $c\otimes1$ it gives $\alpha(c)=s(c)$, with both scalars interpreted in their target fields.
The first identity applied to the $`k`$-scalars proves that $\alpha$ is a $`k`$-algebra homomorphism.
This supplies a compatible extension map, not a new relation among the generators.
The fraction representation and the independence argument also show why the two separate maps on $K$ and $`F`$ can be combined without assuming in advance that the required map on $`L`$ exists.

See [P.M40362, 158–188](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40362.lean#L158-L188), w281695, v584265, [TensorLiftsOfFieldEmbeddings, 164–194](../../Edition/P/AdditionalResults/T/TensorLiftsOfFieldEmbeddings.lean#L164-L194).

#### Constructing a common field with the required degree

The construction w758238 takes any transcendence basis $z$ of $K/k$ and any extension $F/k$.
Unlike the preceding tensor injectivity argument it does not impose characteristic zero or relative algebraic closedness.
It produces a field $`L`$ over $`F`$ and a $`k`$-embedding $j:K\to L$ such that $L=F(j(K))$ and

$$
\operatorname{trdeg}_F L=\operatorname{trdeg}_k K.
$$

Start with the algebraic closure $`M`$ of the fraction field of the polynomial ring $F[Y_i:i\in\sigma]$.
Let $y_i$ be the images of the polynomial variables in $`M`$.
Injectivity of the polynomial-ring map to its fraction field and of the map into the algebraic closure preserves their independence over $`F`$.
The scalar tower from $`k`$ through $`F`$ gives $`M`$ the needed $`k`$-algebra structure.
Restricting the base field of the independence statement gives independence of $`y`$ over $`k`$.
The evaluation map on the polynomial ring over $`k`$ at $`y`$ is therefore injective and extends to its fraction field.
The transcendence basis $z$ identifies this fraction field with $k(z)\subseteq K$.
Composing that identification in the inverse direction with the evaluation lift gives a $`k`$-embedding of $k(z)$ into $`M`$.
Since $K/k(z)$ is algebraic and $`M`$ is algebraically closed, this embedding extends to an embedding $j_0:K\to M$.
The source tracks the restriction identity on the variables explicitly: $j_0(z_i)=y_i$.
Now let $`L`$ be the intermediate field of $M/F$ generated by the range of $j_0$.
The image of every element of $K$ belongs to $`L`$, so corestrict $j_0$ to obtain $j:K\to L$.
The intermediate-field lifting identity verifies that the range of this corestricted map generates the whole of $`L`$ over $`F`$.
The inclusion $L\to M$ sends $j(z)$ to $`y`$, so the tuple $j(z)$ is independent over $`F`$.
By v784864 and the just-proved field-generation equality, $`L`$ is algebraic over $F[j(z)]$.
Thus $j(z)$ is a transcendence basis of $L/F$, with the same index type as the original basis $z$.
Their cardinalities give the equality of transcendence degrees.
No finiteness of the index type is needed for this construction itself.
In the application below, the transcendence degree is finite.
From generation and equality of transcendence degrees, w774972 recovers independence
of the image of the chosen finite transcendence basis.
This is the construction used in the proof of v939934 when the source adjoins a copy of $`E`$ independently over the specified field $`F`$ to the ambient field of a pair of embeddings.

See [P.M40362, 190–213](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40362.lean#L190-L213), w758238, [TensorLiftsOfFieldEmbeddings, 196–219](../../Edition/P/AdditionalResults/T/TensorLiftsOfFieldEmbeddings.lean#L196-L219).

### Independent composita of a finite family of field embeddings

The two scalar-extension results from P.M40362 are packaged as w357598 by w401430 in P.M06055 (`toTensor2` in the reading edition).
See [P.M06055 6–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06055.lean#L6-L12) and [the reading edition](../../Edition/P/AdditionalResults/T/TwistedTensorAdditionAndSpans.lean#L11-L17).
The first part concerns an embedding $j:K\to L$ over a characteristic-zero coefficient field $`k`$, with $`L`$ generated as a field over $`F`$ by the image of $K$.
Here $K/k$ is finitely generated, $`k`$ is relatively algebraically closed in $K$, and $\operatorname{trdeg}_F L=\operatorname{trdeg}_k K$.
Choose a finite transcendence basis $z$ of $K/k$ by w163539.
The equality of transcendence degrees and field generation give independence of $j(z)$ over $`F`$ by w774972.
The three outputs of the first part are relative algebraic closedness of $`F`$ in $`L`$ by w281695, preservation of linear independence under scalar extension by v341924, and extension of compatible embeddings by v584265.
For the last output, the second common field must satisfy its own field-generation and transcendence-degree conditions.
Applying w774972 there supplies the required independence in that field.
The second part of w357598 is existence: given a finitely generated $K/k$ and any extension $F/k$, w758238 constructs $`L`$ and $`j`$ with the two conditions.
This part does not require relative algebraic closedness of $`k`$ in $K$.
See [P.M32657 84–89](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L84-L89) and [the reading edition](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L90-L95).
The next assembly w896348 turns these statements about one copy into statements about arbitrarily many finite copies.

Work over a characteristic-zero field $`\Omega`$, with $R/\Omega$ finitely generated as a field.
For a finite index type $I$ and embeddings $\iota_i:R\to L$ over $`\Omega`$, the predicate v499093 requires both

```math
\bigvee_{i\in I}\iota_i(R)=L,\qquad
\operatorname{trdeg}_\Omega L=|I|\operatorname{trdeg}_\Omega R.
```

The join is taken in the lattice of intermediate fields over $`\Omega`$.
Call such a family an independent compositum. See [P.M91941 11–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M91941.lean#L11-L12) and [`IsIndependentCompositum`](../../Edition/P/AdditionalResults/G/GeneralTypeAndUniformPointBounds.lean#L17-L18) in the reading edition.
The second condition is not a consequence of the first.
The construction in P.M79543 first proves existence without relative algebraic closedness of $`\Omega`$ in $`R`$.
For the subsequent assertions of w896348, the additional hypothesis v775441 is precisely that relative algebraic closedness.
See [P.M32657 90–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L90-L97) and [the reading edition](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L96-L103).

The lemma `fin` in P.M79543 derives finite transcendence degree from finite generation.
See [P.M79543 8–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L8-L11) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L14-L17).
Choose a finite set $T$ with $\Omega(T)=R$.
Each element of $`R`$ is algebraic over the intermediate field generated by $T$, because that intermediate field is the whole field.
Use the equivalence between algebraicity over the intermediate field and over the algebra generated by the same set.
Thus $\operatorname{trdeg}_\Omega R\le |T|<\aleph_0$.
This is the finiteness needed for the subsequent cardinal cancellations.

The lemma v784864 assumes only the field-generation condition of v499093, and a transcendence basis $y:\kappa\to R$ over $`\Omega`$.
See [P.M79543 12–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L12-L21) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L18-L27).
Define

$$
E=\Omega(\iota_i(y_a):i\in I,\ a\in\kappa).
$$

For every $i$, the embedding $\iota_i$ maps the subfield $\Omega(y)$ into $`E`$.
Indeed each basis coordinate maps to a generator of $`E`$ and the coefficients are fixed.
Corestrict the field map on $\Omega(y)$ to $`E`$.
Every $r\in R$ is algebraic over $\Omega(y)$, by the transcendence basis property.
Transport this algebraicity along the corestricted coefficient map and the embedding $\iota_i$.
It follows that $\iota_i(r)$ lies in the relative algebraic closure of $`E`$ in $`L`$.
Hence every field range $\iota_i(R)$ lies in that closure.
The join of the ranges is $`L`$, so every element of $`L`$ is algebraic over $`E`$.
The source transfers this result to the algebra generated by the displayed tuple, using `isAlgebraic_adjoin_iff_top`.
It has not yet asserted independence of the combined tuple.

Now assume the transcendence-degree equality in v499093 as well.
See [P.M79543 22–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L22-L28) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L28-L34).
The index type $`\kappa`$ is finite since its cardinality equals $\operatorname{trdeg}_\Omega R<\aleph_0$.
The combined tuple of images of $`y`$ is indexed by $I\times\kappa$.
Its cardinality is

$$
|I\times\kappa|=|I|\operatorname{trdeg}_\Omega R=\operatorname{trdeg}_\Omega L.
$$

By v784864 the ambient field is algebraic over the algebra generated by this tuple.
The finite-cardinality transcendence basis criterion then gives that the tuple itself is a transcendence basis, proving v042171.
Both the degree equality and finite generation are used in this step.

### Restricting the family and singling out one copy

The subfamily result v121055 takes an injection $e:J\to I$ and the intermediate field

$$
F=\bigvee_{j\in J}\iota_{e(j)}(R)
$$

with the original finite-generation and independent-compositum hypotheses.
See [P.M79543 29–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L29-L40) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L35-L46).
Corestrict each $\iota_{e(j)}$ to $`F`$, obtaining $\iota^0_j:R\to F$.
The original embedding is recovered after the inclusion $F\hookrightarrow L$.
To prove that the corestricted field ranges generate $`F`$, map their join along the inclusion.
Mapping commutes with the join and sends each corestricted field range to the original field range.
The image of the top intermediate field of $`F`$ is $`F`$ itself in $`L`$.
By the defining equality for $`F`$ and injectivity of this map on intermediate fields, the corestricted join is top.
Choose a transcendence basis $`y`$ of $R/\Omega$.
The full combined tuple in $`L`$ is algebraically independent by v042171.
Its restriction to the indices $(e(j),a)$ remains independent, because $e\times 1$ is injective.
Reflect independence along the inclusion $F\hookrightarrow L$ to obtain independence of the corestricted tuple in $`F`$.
By v784864, applied to this corestricted family whose join is top, $`F`$ is algebraic over the algebra generated by that tuple.
Thus it is a transcendence basis of $F/\Omega$.
Taking its cardinality gives

$$
\operatorname{trdeg}_\Omega F=|J|\operatorname{trdeg}_\Omega R.
$$

This proves both requirements of v499093 for the restricted family.
The map between index types is an injection, not necessarily a bijection.

For the deletion of one index $i$, write $`I_i=\{j\in I:j\ne i\}`$.
See [P.M79543 41–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L41-L45) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L47-L51).
The option equivalence between $I$ and $\operatorname{Option}(I_i)$ gives $|I|=|I_i|+1$ by w074208.
Let $`F`$ be the join of the field ranges with indices in $I_i$.
Applying the subfamily theorem to the inclusion of $I_i$ gives

$$
\operatorname{trdeg}_\Omega F=|I_i|\operatorname{trdeg}_\Omega R.
$$

The proof of v456095 needs also $F(\iota_i(R))=L$.
See [P.M79543 46–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L46-L53) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L52-L59).
Every element of the field range of $\iota_i$ belongs to this field by its generating property.
For $j\ne i$, the field range of $\iota_j$ is already in $`F`$, hence is in the image of the coefficient field of this intermediate field over $`F`$.
Thus the entire join lies in $F(\iota_i(R))$ when viewed over $`\Omega`$.
The original join is top, proving the field-generation equality.
Additivity of transcendence degree gives

```math
\operatorname{trdeg}_\Omega F+\operatorname{trdeg}_F L
=|I|\operatorname{trdeg}_\Omega R.
```

The right side is $`(|I_i|+1)\operatorname{trdeg}_\Omega R`$.
Since $`\operatorname{trdeg}_\Omega F`$ is finite by the previous formula, cardinal addition cancels its contribution.
This gives $`\operatorname{trdeg}_F L=\operatorname{trdeg}_\Omega R`$.
These are the two conditions of v810589 for the singled-out copy.
In particular one may use the one-copy theorem w357598 with the coefficient field enlarged to the join of all the other copies.

The finite-generation lemma w690286 uses the join condition but not the transcendence-degree equality.
See [P.M79543 54–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L54-L59) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L60-L65).
Take a finite field-generating set $T$ for $R/\Omega$.
For each $i$ the field range of $\iota_i$ is the map of the intermediate field generated by $T$.
The mapped field is generated by the finite image $\iota_i(T)$.
Hence every field range is finitely generated over $`\Omega`$.
Their join is finitely generated because the index type is finite.
Replacing this join by top gives the required finite generation of $L/\Omega$.

### Specialization on a finitely generated subalgebra of a compositum

For a field extension $R/\Omega$, the property w703009 says that each subalgebra generated by a finite subset of $`R`$ has an $`\Omega`$-algebra homomorphism to $`\Omega`$.
See [P.M32657 29–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L29-L30) and [the reading edition](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L35-L36).
The proof of preservation of this property uses two lemmas.
The first, w348245, is about an arbitrary commutative $`\Omega`$-algebra $A$ with maps $\mu:A\to L$ and $P:A\to R$ into fields.
See [P.M79543 60–72](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L60-L72) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L66-L78).
It assumes that $\mu(a)=0$ implies $P(a)=0$ for every $a\in A$.
For each $s$ of a given set $S\subseteq L$ assume there are $a,b\in A$ with $P(b)\ne0$ and $\mu(a)=\mu(b)s$.
The kernel implication makes $\mu(b)\ne0$ for such a denominator.
Define the multiplicative set $M=P^{-1}(R^\times)$, using the nonzero-divisor submonoid in the source.
Both $\mu$ and $P$ map $`M`$ to units.
Extend them to $\mu_1:A[M^{-1}]\to L$ and $P_1:A[M^{-1}]\to R$ by the localization property.
Every $s\in S$ belongs to the range of $\mu_1$, since it equals the image of $a/b$.
The range is an $`\Omega`$-subalgebra, so it contains $`\operatorname{Alg}_\Omega(S)`$.
Here $`\operatorname{Alg}_\Omega(S)`$ denotes the subalgebra generated by $`S`$, without adjoining all inverses.
To descend $P_1$ through the range of $\mu_1$, prove that $\ker\mu_1\subseteq\ker P_1$.
Represent an arbitrary localized element by a fraction $a/b$.
If its image under $\mu_1$ is zero, the localization identity $\mu_1(a/b)\mu(b)=\mu(a)$ gives $\mu(a)=0$.
By the given kernel implication, $P(a)=0$.
The analogous identity for $P_1$, with $P(b)$ a unit, gives $P_1(a/b)=0$.
Therefore the surjective corestriction of $\mu_1$ to its range admits the factorization of $P_1$.
Restrict that factorization to $`\operatorname{Alg}_\Omega(S)`$.
The output is an $`\Omega`$-algebra homomorphism $`\operatorname{Alg}_\Omega(S)\to R`$.
It is not asserted to extend to the whole field $`L`$; it may have nontrivial kernel.

For w715738 take a tower $\Omega\subseteq F\subseteq L$ with an $`\Omega`$-embedding $j:R\to L$ such that $F(j(R))=L$.
See [P.M79543 73–87](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L73-L87) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L79-L93).
Assume that every $`\Omega`$-linearly independent family in $`R`$ maps to an $`F`$-linearly independent family.
Also assume the specialization property w703009 for finitely generated subalgebras separately for $F/\Omega$ and $R/\Omega$.
Fix a finite set $S\subseteq L$.
Choose an $`\Omega`$-vector-space basis $(\psi_l)_{l\in B}$ of $`R`$; this basis need not be finite.
The subalgebra generated by $j(R)$ over $`F`$ is contained in the $`F`$-linear span of $j(\psi_l)$.
Indeed the multiplicative image of $`j`$ is already closed under products and contains one.
The algebra span theorem therefore reduces to checking its elements, which have finite basis expansions in $`R`$.
After applying $`j`$, each such expansion is an $`F`$-linear combination of the images of the basis elements.
Consequently every element of that subalgebra has a finite coefficient vector over $`F`$.

Because $L=F(j(R))$ as fields, for every $s\in L$ choose a numerator and a nonzero denominator from the preceding subalgebra with numerator equal to denominator times $s$.
See [P.M79543 88–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L88-L97) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L94-L103).
A representation with zero denominator represents zero by totalized division, in which case take numerator zero and denominator one.
Expand the numerator and denominator using the basis images.
This gives two finitely supported coefficient functions $c_{s,0}$ and $c_{s,1}$ on $B$ with

$$
\sum_l c_{s,0}(l)j(\psi_l)
=\left(\sum_l c_{s,1}(l)j(\psi_l)\right)s.
$$

The coefficient function $c_{s,1}$ is nonzero, because the denominator is nonzero.
The source chooses these functions for each $s$, then uses only those with $s\in S$.

Form a finite subset $T\subseteq F$ consisting of all coefficients of the two functions for each $s\in S$ and their inverses.
See [P.M79543 98–105](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L98-L105) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L104-L111).
Finiteness holds because $`S`$ is finite and each function is finitely supported, hence has finite range.
The inverse map sends the finite set of coefficients to a finite set.
The purpose of including inverses is to prevent nonzero denominator coefficients from being specialized to zero.
The specialization hypothesis for $`F`$ gives an $`\Omega`$-algebra map

$$
q:A=\operatorname{Alg}_\Omega(T)\longrightarrow\Omega.
$$

Every coefficient and its inverse lies in $A$ by construction.
If a coefficient is nonzero, its product with its inverse is one in $A$, and their images under $q$ still have product one.

On the tensor product $A\otimes_\Omega R$ define two $`\Omega`$-algebra maps by multiplying the two factor images:

```math
\mu(d\otimes a)=d\,j(a)\in L,\qquad
P(d\otimes a)=q(d)a\in R.
```

See [P.M79543 106–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L106-L113) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L112-L119).
In the first formula $d$ is mapped through $A\subseteq F\subseteq L$.
In the second, $q(d)$ acts through the coefficient field $`\Omega`$.
For a finite basis expansion $\sum_l d_l\otimes\psi_l$, the images are respectively

$$
\sum_l d_lj(\psi_l),\qquad \sum_l q(d_l)\psi_l.
$$

These formulas follow from the definition of the tensor multiplication maps on pure tensors and linearity over the coefficient field.

Every element of the tensor product has such a finite basis expansion, using the basis of the right factor.
See [P.M79543 114–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L114-L117) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L120-L123).
If its image under $\mu$ vanishes, the $`F`$-linear independence of the family $j(\psi_l)$ forces all the coefficients $d_l$ in $`F`$ to vanish.
The inclusion $A\subseteq F$ then gives zero coefficients in $A$.
Applying $q$ gives zero coefficients in $`\Omega`$.
Thus its image under $P$ also vanishes.
This verifies the kernel implication in w348245.

For $s\in S$ form the tensors $a_s$ and $b_s$ from the two chosen coefficient functions and their finite supports.
See [P.M79543 118–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L118-L125) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L124-L131).
All their coefficients lie in $A$ because they belong to $T$.
The expansion formulas show $\mu(a_s)=\mu(b_s)s$ by the earlier field equality.
It remains to check $P(b_s)\ne0$; nonvanishing of $\mu(b_s)$ alone would not suffice.
Choose an index in the support of the nonzero function $c_{s,1}$.
If $P(b_s)=0$, linear independence of $(\psi_l)$ over $`\Omega`$ forces the image under $q$ of the chosen coefficient to vanish.
But that coefficient's inverse is in $A$ and their product is one.
Applying $q$ contradicts the vanishing.
Hence the denominators satisfy the exact condition of the localization lemma.

Apply w348245 to get an $`\Omega`$-algebra map $`\varphi:\operatorname{Alg}_\Omega(S)\to R`$.
See [P.M79543 126–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L126-L128) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L132-L134).
Its image is a finitely generated subalgebra of $`R`$, since the source subalgebra is generated by the finite set $`S`$.
Choose a finite set $`U\subseteq R`$ generating that image.
Corestrict $`\varphi`$ to $`\operatorname{Alg}_\Omega(U)`$ and apply the assumed specialization map from this subalgebra of $`R`$ to $`\Omega`$.
Their composition is the required map from $`\operatorname{Alg}_\Omega(S)`$ to $`\Omega`$.
This proves w715738 for every finite $`S`$.
The argument does not assume the chosen specialization of $`F`$ extends to an embedding of fields.
The localized map is used only on the finitely generated subalgebra of interest.

### Existence of independent composita for all finite sizes

The theorem ex in P.M79543 proves the first part of w896348 by induction on the cardinality $n$ of a finite index type.
See [P.M79543 133–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L133-L139) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L139-L145).
For $n=0$, the index type is empty.
Choose $L=\Omega$ and the empty family of embeddings.
The join of the empty family in the lattice of intermediate fields of $\Omega/\Omega$ is the bottom field, which is also top.
The transcendence degree is zero, agreeing with the product of the empty cardinality and the original degree.
This case needs no relative algebraic closedness hypothesis on $`R`$.

Suppose the assertion is known for $n$, and $|I|=n+1$.
See [P.M79543 140–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L140-L153) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L146-L159).
Choose an index $i$ using positivity of the cardinality.
The set of other indices $I_i$ has cardinality $n$ by w074208.
Apply the induction hypothesis to get a field $`F`$ and independent family $\iota^0_j$ for $j\in I_i$.
Use the existence part of w357598 to obtain a field $`L`$ over $`F`$ and one embedding $j:R\to L$ over $`\Omega`$ satisfying

$$
F(j(R))=L,\qquad \operatorname{trdeg}_F L=\operatorname{trdeg}_\Omega R.
$$

Define $\iota_i=j$ and for $l\ne i$ define $\iota_l$ by composing $\iota^0_l$ with $F\hookrightarrow L$.
The join of the field ranges in $`L`$ contains the image of $`F`$, because the other copies already generate $`F`$.
It also contains $j(R)$, hence contains the field generated by both, which is $`L`$.
For the degree, use additivity in the tower $\Omega\subseteq F\subseteq L$.
Substitute the degree of $`F`$ from the induction hypothesis and the relative degree from the existence theorem.
The result is $(n+1)\operatorname{trdeg}_\Omega R$, as required.
Thus the constructed family is an independent compositum.
This proves the existence clause for arbitrary finite $I$, including the empty index type.

### Induction for the properties of every independent compositum

The theorem v777704 assumes finite generation and relative algebraic closedness of $`\Omega`$ in $`R`$.
See [P.M79543 154–164](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L154-L164) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L160-L170).
For an arbitrary given independent compositum of size $n$, it proves four conclusions:
relative algebraic closedness of $`\Omega`$ in $`L`$;
preservation of the specialization property for finitely generated subalgebras from $`R`$ to $`L`$;
linear independence of all products indexed by maps from $I$ to the index type of any independent family in $`R`$;
and extension to an $`\Omega`$-embedding into another independent compositum with the same index type, respecting all the indicated copies.
The empty-index case gives $L\simeq_\Omega\Omega$.
Indeed the join of the empty field ranges is bottom and the hypothesis says it equals top.
Every element of $`L`$ therefore comes from $`\Omega`$.
The algebra map is injective and surjective, giving the algebra equivalence used in the proof.
Relative algebraic closedness follows immediately.
For any finitely generated subalgebra, restrict the inverse equivalence to that subalgebra to get the specialization map.
There is only one map from the empty index type to any index type.
The empty product is one, so the product family is linearly independent.
For the embedding into another field, compose the inverse equivalence with that field's coefficient map; there are no indexed compatibility conditions to check.

For a successor cardinality, choose $i\in I$ and the intermediate field $`F`$ generated by all other copies.
See [P.M79543 165–174](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L165-L174) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L171-L180).
The subfamily theorem gives corestricted embeddings $\iota^0_l:R\to F$ for $l\in I_i$ and an independent compositum of size $n$.
The one-copy result v456095 gives generation of $`L`$ over $`F`$ by $\iota_i(R)$ and equality of the appropriate relative transcendence degrees.
Apply the induction hypothesis to the family in $`F`$.
Apply the first part of w357598 to the embedding $\iota_i$ with coefficient field $`F`$.
The latter application uses the original relative algebraic closedness of $`\Omega`$ in $`R`$, not an assumption of relative algebraic closedness of $`F`$ in $`L`$.
It gives that closedness as an output, as well as preservation of linear independence and extension of compatible embeddings.
The relative algebraic closedness of $`\Omega`$ in $`L`$ now follows by descending in two steps.
See [P.M79543 175–177](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L175-L177) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L181-L183).
An element algebraic over $`\Omega`$ is algebraic over $`F`$, so it lies in the image of $`F`$ by the just-obtained result for $L/F$.
The preimage in $`F`$ is algebraic over $`\Omega`$ by reflection along the injective field map.
It belongs to the image of $`\Omega`$ by the induction hypothesis.
Thus the original element belongs to the image of $`\Omega`$ in $`L`$.
For the specialization property, apply w715738 using the induction hypothesis for $`F`$ and the original specialization property for $`R`$.
The scalar-extension linear independence needed there is the second output of the one-copy theorem.

For the linear independence conclusion, let $(\psi_a)_{a\in\kappa}$ be any $`\Omega`$-linearly independent family in $`R`$.
See [P.M79543 178–185](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L178-L185) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L184-L191).
Induction gives $`\Omega`$-linear independence of the family

$$
\left(\prod_{l\in I_i}\iota^0_l(\psi_{J(l)})\right)_{J:I_i\to\kappa}
$$

in $`F`$.
The one-copy theorem gives $`F`$-linear independence of $(\iota_i(\psi_a))_{a\in\kappa}$ in $`L`$.
The linear-independence theorem for scalar multiples in a tower now gives $`\Omega`$-linear independence of the products of these two families indexed by $(I_i\to\kappa)\times\kappa$.
The map taking $J:I\to\kappa$ to its restriction to $I_i$ and its value at $i$ is injective.
To see injectivity, compare two functions at $i$ using the second component and at every other index using the first.
Precompose the independent family by this injection.
Transport the product from $`F`$ to $`L`$ using the compatibility of the corestricted embeddings and preservation of finite products by the coefficient map.
The result is exactly

$$
\left(\prod_{l\in I}\iota_l(\psi_{J(l)})\right)_{J:I\to\kappa}.
$$

The source does not claim that the original individual copies of $\psi$ taken as one concatenated family are linearly independent.
It is the family of products with one factor from each copy that is independent.

For the extension conclusion take another independent compositum $\iota'_l:R\to L'$ of the same size and index type.
See [P.M79543 186–194](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L186-L194) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L192-L200).
Form $F'$ from its copies other than $i$.
The subfamily theorem supplies corestricted embeddings $\iota^1_l:R\to F'$.
The induction hypothesis for the two smaller families produces $s:F\to F'$ over $`\Omega`$ with $s\iota^0_l=\iota^1_l$.
Both singled-out embeddings have the field-generation and relative degree properties of v810589 by v456095.
Apply the extension output of w357598 to $\iota_i,\iota'_i,s$.
It gives $\alpha:L\to L'$ extending $s$ on $`F`$ and mapping the distinguished copy $\iota_i(a)$ to $\iota'_i(a)$.
For any other copy, its original embedding factors through $`F`$ and the corestricted map.
Use extension of $s$ and the induction compatibility to identify its image with the corresponding corestricted embedding into $F'$ and then the inclusion into $`L'`$.
Thus $\alpha(\iota_l(a))=\iota'_l(a)$ for every index and every element of $`R`$.
The two cases exhaust the original family and complete the successor step.

The final assembly pow of P.M79543 combines these results into w896348.
See [P.M79543 197–203](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79543.lean#L197-L203) and [the reading edition](../../Edition/P/AdditionalResults/T/TensorEmbeddingsAndTranscendence.lean#L203-L209).
The existence part is `ex`, applied to the cardinality of the given finite type.
For a given independent compositum, v777704 provides the four inductive conclusions.
Finite generation of the ambient field comes from w690286.
The combined transcendence basis property comes from v042171.
The condition for each distinguished copy comes from v456095 with $`F`$ the join of the other ranges.
The last assertion of w896348 permits the target independent compositum to have a larger index type $I'$ together with an injection $e:I\hookrightarrow I'$.
It does not require $|I'|=|I|$.
Apply v121055 to the subfamily in $`L'`$ indexed by $e(I)$.
This gives the independent compositum over $`\Omega`$ on the smaller index type inside the corresponding intermediate field of $`L'`$.
Use the same-index extension conclusion of v777704 to map $`L`$ into that intermediate field.
Compose with its inclusion into $`L'`$.
The compatibility with $\iota'_{e(i)}$ follows from the compatibility of the corestricted maps.
This supplies the last clause and finishes the independent-embedding theorem.

### Nonzero minors of the independent coordinate families

The independent-compositum theorem has a determinant consequence which is proved in P.M73626 before applying it to field embeddings.
Fix a family of coordinate rows $p_i=(p_i(b))_{b\in\operatorname{Fin}(r)}$ in a field $`L`$, indexed by a finite type $I$.
The minor w601501 associated to a choice $s:\operatorname{Fin}(r)\to I$ is

$$
d(s)=\det(p_{s(a)}(b))_{a,b\in\operatorname{Fin}(r)}.
$$

See [P.M73626 9–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L9-L12) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L15-L18).
The hypothesis of w723057 is linear independence over $`\Omega`$ of the family $\left(\prod_{i\in I}p_i(J(i))\right)_J$, indexed by all functions $J:I\to\operatorname{Fin}(r)$.
There is also a distinguished index $o\in\operatorname{Fin}(r)$, so in this argument $r>0$.
For each injective row selection $s$, the theorem concludes $d(s)\ne0$.

Suppose instead that $d(s)=0$.
See [P.M73626 13–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L13-L28) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L19-L34).
For a permutation $\sigma$ of $\operatorname{Fin}(r)$, extend the assignment $s(a)\mapsto\sigma(a)$ to a function $J_\sigma:I\to\operatorname{Fin}(r)$ by putting $o$ on indices not in the image of $s$.
The extension is well-defined because $s$ is injective.
The map $\sigma\mapsto J_\sigma$ is injective: evaluating an equality of extensions at $s(a)$ recovers equality of their values at every $a$.
Consequently the product family restricted to these extensions is linearly independent.
The value of its member indexed by $\sigma$ is

$$
\prod_i p_i(J_\sigma(i))
=\left(\prod_a p_{s(a)}(\sigma(a))\right)
 \left(\prod_{i\notin\operatorname{range}(s)}p_i(o)\right).
$$

This follows by splitting the finite product over the image of $s$ and its complement.
The second factor is independent of $\sigma$.
Apply linear independence to the coefficient family consisting of the permutation signs, mapped from the integers into $`\Omega`$.
The signed sum of the first factors is $d(s)$ by the determinant expansion, using the transposed determinant convention in the source.
Thus the signed sum of the full family is zero by the supposed vanishing of $d(s)$.
Linear independence would force the coefficient at the identity permutation to be zero.
That coefficient is one, a contradiction.
The argument does not divide by the product on the complementary rows.
In particular there is no additional hypothesis of its nonvanishing.
The required nonvanishing follows directly from the given product independence.

Two elementary row identities are used later.
The first, w215508, says that updating an injective function $s$ at one index $a$ to a value $z$ outside its original range preserves injectivity.
See [P.M73626 30–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L30-L36) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L36-L42).
For equality of two values of the updated function, separate the cases in which each input equals $a$.
If both equal $a$, the inputs agree.
If exactly one equals $a$, equality would put $z$ in the original range, contrary to the hypothesis.
If neither equals $a$, injectivity of the original function gives equality.
This supplies injectivity for each row replacement by a new row.

The second identity w627130 is the row-replacement Cramer formula.
See [P.M73626 38–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L38-L48) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L44-L54).
For an arbitrary row index $z$ and a coordinate $b$ it asserts

```math
\sum_a p_{s(a)}(b)\,d(s[a\mapsto z])=d(s)p_z(b).
```

Start with the transpose of the matrix having rows $p_{s(a)}$.
The matrix-vector form of Cramer's identity applied to the vector $p_z$ yields a sum with a column-replacement determinant in each term.
Transposing each replaced matrix gives the corresponding row-replacement matrix.
The equality of the latter with the matrix defined by updating $s$ is checked entrywise, distinguishing the replaced row from the other rows.
The determinant of the original transpose equals $d(s)$.
These identities produce the displayed formula.
It is valid also when $d(s)=0$; no inverse of this determinant is used in the proof.

### Restriction of ratios of products of minors to subfamilies

Now the index set of the rows is $\Lambda\times\operatorname{Fin}(r)$, with $\Lambda$ finite.
Assume $d(s)\ne0$ for every injective row selection $s$.
For a permutation $\pi$ of the full row index set, put

$$
P(\pi)=\prod_{\lambda\in\Lambda}d(a\mapsto\pi(\lambda,a)).
$$

Let $`F`$ be a subfield of $`L`$ which contains every ratio $P(\pi)/P(1)$.
See [P.M73626 50–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L50-L55) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L56-L61).
The nonvanishing result w573971 is used for any injective selection of a family of blocks: if $e:\Lambda'\times\operatorname{Fin}(r)\to\Lambda\times\operatorname{Fin}(r)$ is injective, then the product of $d(a\mapsto e(l,a))$ over any finite set of $l$ is nonzero.
Indeed the fixed-block index map $a\mapsto(l,a)$ is injective.
Composing it with $e$ leaves an injective selection.
The nonvanishing hypothesis applies to each factor.
The product is therefore nonzero, including the empty product.
This also proves $P(\pi)\ne0$ for every permutation of the full set.

The theorem v121055 of P.M73626 establishes the subfamily ratio property.
See [P.M73626 59–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L59-L67) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L65-L73).
For finite $\Lambda'$ and an injective map $e$ as above, let $\pi'$ be a permutation of $\Lambda'\times\operatorname{Fin}(r)$.
The desired membership in $`F`$ is

$$
\frac{\prod_l d(a\mapsto e(\pi'(l,a)))}
     {\prod_l d(a\mapsto e(l,a))}\in F.
$$

The cardinal inequality from injectivity of $e$ is $|\Lambda'|r\le|\Lambda|r$.
Because $r>0$, cancellation gives $|\Lambda'|\le|\Lambda|$.
Choose an injection $f:\Lambda'\hookrightarrow\Lambda$.
Its product with the identity on $\operatorname{Fin}(r)$ is an injection $g$ on row indices.
A permutation-extension lemma gives a permutation $\rho$ of the full row set satisfying $\rho\circ g=e$.
Extend $\pi'$ to a permutation of the full set supported on the image of $g$; it acts as the identity off that image.
Write this extension as $\widetilde\pi'$.
See [P.M73626 68–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L68-L76) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L74-L82).
The product $P(\rho\widetilde\pi')$ splits into factors indexed by the image of $f$ and the complementary blocks.
On the image, the equality $\rho g=e$ and the extension identity for $\widetilde\pi'$ give exactly the numerator of the desired ratio.
On every complementary block the entire row tuple is unchanged by $\widetilde\pi'$.
Thus

$$
P(\rho\widetilde\pi')
=\left(\prod_l d(a\mapsto e(\pi'(l,a)))\right)C,
$$

where $C=\prod_{\lambda\notin f(\Lambda')}d(a\mapsto\rho(\lambda,a))$.
The same formula for the identity permutation of the smaller index set expresses $P(\rho\widetilde 1)$ with the denominator of the desired ratio and the same factor $C$.
Both $P(1)$ and $C$ are nonzero by w573971.
The hypothesis puts $P(\rho\widetilde\pi')/P(1)$ and $P(\rho\widetilde 1)/P(1)$ in $`F`$.
Divide these two members of the subfield.
Cancel $P(1)$ and then the common nonzero complementary factor $C$.
See [P.M73626 77–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L77-L79) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L83-L85).
The resulting element is the desired ratio.
This proves the subfamily claim without assuming that the injected rows form whole blocks of the original block partition.

For swap, take two injective row selections $s,t:\operatorname{Fin}(r)\to\Lambda\times\operatorname{Fin}(r)$ with disjoint ranges, and choose an index $a$ of $s$.
See [P.M73626 81–97](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L81-L97) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L87-L103).
The theorem asserts membership in $`F`$ of

$$
\frac{d(s[a\mapsto t(o)])d(t[o\mapsto s(a)])}{d(s)d(t)}.
$$

Use the Boolean-indexed family of two blocks whose row selections are $s$ and $t$.
The combined row map on $\operatorname{Bool}\times\operatorname{Fin}(r)$ is injective: equality within one block follows from its injection, and equality between blocks contradicts disjointness.
Apply v121055 to the permutation interchanging the two selected slots.
The block product over the Boolean type is the product of its two factors.
The two affected row selections are the displayed replacements, by checking at the distinguished slot and at every other slot.
This identifies the resulting ratio with the formula.
In particular the proof of `swap` uses the subfamily membership result, rather than a new hypothesis about ratios of two blocks.

### Recovering all coordinate rows from a fixed sample

The theorem v761929 of P.M73626 assumes $|\Lambda|\ge4$ and an injection $e:\operatorname{Option}(\operatorname{Fin}(r))\hookrightarrow\Lambda\times\operatorname{Fin}(r)$.
See [P.M73626 99–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L99-L109) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L105-L115).
Let $T$ be a subfield containing every coordinate of the sampled rows $p_{e(i)}$.
The claim is that there is an invertible $r\times r$ matrix $A$ with entries in $T$ such that each row $p_z$, viewed as a coordinate vector, has the form

$$
p_z=c_z A\nu_z,\qquad \nu_z\in F^r,\quad c_z\in L.
$$

Use the $r$ rows selected by $s(a)=e(\operatorname{some}(a))$ and one additional row $u=e(\operatorname{none})$.
The map $s$ is injective, and $u$ is outside its range by injectivity of $e$.
For every index $a$ the replacement $s[a\mapsto u]$ is injective by w215508.
Write $D=d(s)$ and $D_a=d(s[a\mapsto u])$.
They are all nonzero by the standing hypothesis.
Every row of each replacement is one of the sampled rows.
Consequently its determinant $D_a$ belongs to $T$, by the determinant expansion as sums of signed products of entries in $T$.
See [P.M73626 110–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L110-L121) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L116-L127).
Take $A$ to be the transpose of the matrix of rows $p_{s(a)}$ multiplied by the diagonal matrix with entries $D_a$.
Explicitly its entry at $(b,a)$ is $p_{s(a)}(b)D_a$.
This lies in $T$.
Its determinant is $D\prod_a D_a$, which is nonzero.
The matrix is chosen once from the sampled rows, independently of $z$.

By the Cramer identity w627130 it is enough to find, for each $z$, a scalar $w\ne0$ such that

$$
\nu_a=\frac{d(s[a\mapsto z])w}{D_a}\in F\quad\text{for every }a.
$$

See [P.M73626 122–128](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L122-L128) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L128-L134).
Indeed multiplying $A$ by this vector gives, at coordinate $b$,

$$
(A\nu)_b=w\sum_a p_{s(a)}(b)d(s[a\mapsto z])=wD p_z(b).
$$

Each cancellation of $D_a$ is justified by its nonvanishing.
Setting $c_z=(Dw)^{-1}$ then gives the desired row representation.

First consider $z$ in the image of $e$.
See [P.M73626 129–138](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L129-L138) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L135-L144).
If $z=u$, take $w=1$ and every coordinate of $\nu$ equals one, which belongs to $`F`$.
If $z=s(a_0)$, take $w=D_{a_0}/D$.
It is nonzero.
At $a=a_0$, updating $s$ to its own value leaves it unchanged, and the formula gives $\nu_{a_0}=1$.
At $a\ne a_0$, the replacement matrix has equal rows at $a$ and $a_0$.
Its determinant is zero, so $\nu_a=0$.
All these coordinates are in $`F`$, completing the sampled-row case.

Now suppose $z$ is outside the image of $e$.
See [P.M73626 139–148](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L139-L148) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L145-L154).
Choose an auxiliary injection $t:\operatorname{Fin}(r)\to\Lambda\times\operatorname{Fin}(r)$ disjoint from the sampled rows and from $z$.
The excluded set has at most $r+2$ elements, since the image of $e$ has cardinality $r+1$.
The ambient set has cardinality $|\Lambda|r\ge4r$.
As $r\ge1$, at least $r$ slots remain: $4r-(r+2)\ge r$.
This is the finite-cardinality estimate used to construct $t$.
In particular $z$ and $u$ are outside its range, so both replacements $t[o\mapsto z]$ and $t[o\mapsto u]$ are injective.
Their determinants are nonzero.
Choose the common multiplier

$$
w=\frac{d(t[o\mapsto u])}{d(t[o\mapsto z])}.
$$

It is nonzero and does not depend on the coordinate $a$.

For each $a$, apply swap to the two selections $s[a\mapsto u]$ and $t[o\mapsto z]$, at index $a$ in the first selection and the fixed index $o$ in the second.
See [P.M73626 149–156](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73626.lean#L149-L156) and [the reading edition](../../Edition/P/AdditionalResults/M/MinorDeterminantsOfCoordinateFamilies.lean#L155-L162).
The first selection consists of sampled rows.
The second consists of auxiliary rows and $z$, all outside the sampled set, so the two ranges are disjoint.
Swapping the indicated slots replaces the first selected row $u$ by $z$ and the second selected row $z$ by $u$.
Updating the same slot twice keeps only the last update.
Thus the swap ratio is

$$
\frac{d(s[a\mapsto z])d(t[o\mapsto u])}{D_a d(t[o\mapsto z])}.
$$

By swap this lies in $`F`$.
Rearrange the quotient to identify it with $d(s[a\mapsto z])w/D_a$.
This proves the required membership for every $a$ with a single nonzero multiplier $w$.
The matrix construction and Cramer computation above now apply also to rows outside the sample.
This completes v761929.
The use of four blocks is a sufficient cardinality condition for this auxiliary selection in the published proof, not a claim of sharpness.

### Applying the determinant results to field embeddings

For the application in P.M35460, take fields $k\subseteq\Omega\subseteq R$ and an ambient extension $`L`$ of $`\Omega`$ as in w224932.
The original hypotheses include characteristic zero of $`k`$, finite generation of $R/\Omega$, and relative algebraic closedness of $`\Omega`$ in $`R`$.
Let $\psi:\operatorname{Fin}(r)\to R$ satisfy the ratio-generating basis condition w450223:
$r>0$, the family is linearly independent over $`\Omega`$, and its pairwise ratios generate $`R`$ as a field over $`\Omega`$.
See [P.M69038 31–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L31-L36) and [the reading edition](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L37-L42).
The family of embeddings $\iota:\Lambda\times\operatorname{Fin}(r)\to(R\to_\Omega L)$ is an independent compositum in the sense of v499093.
Write $p_z(b)=\iota_z(\psi_b)$ for its row family.
In the source the element w059037 is the product

$$
B(\iota)=\prod_{\lambda\in\Lambda}
\det(\iota_{(\lambda,a)}(\psi_b))_{a,b}.
$$

The field $\Phi(k,\psi,\iota)$ is generated over $`k`$ by the ratios $B(\iota\circ\pi)/B(\iota)$ for all permutations $\pi$ of the row index type.
It is a field over $`k`$, which need not contain the coefficient field $`\Omega`$ merely by this definition.
The result w224932 has three clauses: nonvanishing of $B$, inclusion of the ratio fields associated with injected subfamilies, and the sampled-row representation when there are at least four blocks.
See [P.M69038 82–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69038.lean#L82-L86) and [the reading edition](../../Edition/P/AdditionalResults/W/WronskianCertificatesAndFiberPowerCriteria.lean#L88-L92).

The proof w190975 of P.M35460 supplies these clauses from w896348 and the preceding determinant lemmas.
See [P.M35460 7–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35460.lean#L7-L12) and [the reading edition](../../Edition/P/AdditionalResults/S/SamplingRankEmbeddingsFromTensorInput.lean#L13-L18).
Characteristic zero of $`\Omega`$ follows from the embedding of the characteristic-zero field $`k`$.
Apply the product-independence part of w896348 over $`\Omega`$ to the family $\psi$ and the independent compositum $\iota$.
Its output is precisely the product family $\prod_z p_z(J(z))$ required by w723057.
Use the index zero of $\operatorname{Fin}(r)$ supplied by $r>0$ as $o$.
The minor nonvanishing theorem then gives $d(s)\ne0$ for every injective row selection.
For the first clause of w224932, apply w573971 to the identity selection of the full family.
The resulting nonzero product is $B(\iota)$.

By the definition of $\Phi(k,\psi,\iota)$, every full-family permutation ratio is in this field.
See [P.M35460 13–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M35460.lean#L13-L20) and [the reading edition](../../Edition/P/AdditionalResults/S/SamplingRankEmbeddingsFromTensorInput.lean#L19-L26).
This supplies exactly the subfield $`F`$ and the hypothesis hF used in the determinant lemmas.
Given an injection $e:\Lambda'\times\operatorname{Fin}(r)\hookrightarrow\Lambda\times\operatorname{Fin}(r)$, apply the subfamily ratio theorem v121055.
Every generator $B((\iota\circ e)\circ\pi')/B(\iota\circ e)$ of the smaller ratio field belongs to $\Phi(k,\psi,\iota)$.
The coefficients of $`k`$ already belong there.
The field-generation property therefore gives inclusion of the two intermediate fields.
For the sampled-row clause take the subfield $T$ to be the join of the field ranges of the $r+1$ selected embeddings, viewed as a subfield of $`L`$.
Every sampled coordinate belongs to $T$ by construction.
Apply v761929 to get an invertible matrix $A$ with entries in $T$ and the representation of each row with a scalar in $`L`$ and a vector over $\Phi(k,\psi,\iota)$.
The row $p_z$ is $\iota_z\circ\psi$, so this is exactly the third clause in w224932.
No valuation bound is required in this application of the minor lemmas.

### Generation by one block over the ratio field

The next applications in P.M27906 use the block decomposition of the indexing type.
For the direct helper v749107 of P.M32617, let $\psi$ be a family in a field $K$ whose pairwise ratios generate $K$ over $`F`$.
See [P.M32617 197–208](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L197-L208) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L203-L214).
Let $\varphi:K\to L$ be an $`F`$-embedding and $`E`$ an intermediate field of $L/F$.
Assume that a matrix $A$ and vector $\nu$ over $`L`$ have all their entries in $`E`$, and that

$$
\varphi\circ\psi=c A\nu
$$

for some $c\in L$.
Each coordinate of $A\nu$ is a finite sum of products of elements of $`E`$, hence belongs to $`E`$.
For a generator $\psi_i/\psi_j$ of $K$, its image under $`\varphi`$ is the quotient of the corresponding coordinates of $cA\nu$.
If $c=0$, the quotient is zero using totalized division.
If $c\ne0$, cancel the common factor $c$ to obtain a quotient of two elements of $`E`$.
In either case the image lies in $`E`$.
Since the original ratios generate the whole field, the field range of $`\varphi`$ is contained in $`E`$.
The helper does not require invertibility of $A$ or a nonzero scalar in its own hypotheses.

Now write the complete embedding family as $\iota_{((l,s),a)}$, with $l\in\Lambda$, $s\in\operatorname{Fin}(s_0)$, $a\in\operatorname{Fin}(r)$.
Here the number $s_0$ of small blocks in one slice satisfies $s_0\ge4$.
The direct slice embedding v641011 is

$$
e_l:(s,a)\mapsto((l,s),a).
$$

See [P.M32617 226–229](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L226-L229) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L232-L235).
It is injective by equality of the last two components.
The lemma v602423 gives an injection of $\operatorname{Option}(\operatorname{Fin}(r))$ into $\operatorname{Fin}(s_0)\times\operatorname{Fin}(r)$ when $s_0\ge2$ and $r>0$.
See [P.M32617 217–218](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L217-L218) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L223-L224).
Indeed the source and target cardinalities are $r+1$ and $s_0r$, and the former is at most the latter.
Compose such an injection with $e_l$ to select the sample rows inside a single slice.

The theorem gen in P.M27906 fixes a slice $l$ and an intermediate field $E_0$ of $L/\Phi(F,\psi,\iota)$.
See [P.M27906 56–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L56-L63) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L62-L69).
Its hypothesis is that $E_0$ contains the images of all elements of $`R`$ under every embedding of that slice.
The field $`F`$ is the characteristic-zero ground field, and $`\Omega`$ is the coefficient field of the embeddings.
To use the ratio-generation property of $\psi$ over $`\Omega`$, view $E_0$ as an intermediate field $`E`$ of $L/\Omega$.
This is possible because $E_0$ contains the image of every element of $`\Omega`$: select any embedding in the slice, which exists by the chosen sample, and use its $`\Omega`$-algebra property.
The two intermediate fields have the same underlying subset of $`L`$.
The full number of blocks $|\Lambda\times\operatorname{Fin}(s_0)|$ is at least $s_0$, by the fixed $l$ and the injection $s\mapsto(l,s)$.
It is therefore at least four.
Apply the sampled-row clause of w224932 to the sample injection constructed inside this slice.

Every sampled field range belongs to $`E`$ by the hypothesis on $E_0$.
See [P.M27906 64–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L64-L70) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L70-L76).
Their join therefore lies in $`E`$.
In particular the sampled matrix $A$ has all entries in $`E`$.
For each row of the full family, the representation from w224932 uses a vector over $\Phi(F,\psi,\iota)$, which belongs to $E_0$ because it is the base field of $E_0$.
Thus the vector entries also lie in $`E`$.
Use v749107 with coefficient field $`\Omega`$ to conclude that the field range of every embedding of the full family lies in $`E`$.
By the field-generation component of v499093 their join is all of $`L`$.
Thus $E=L$, so $E_0$ is top as well.
In other words, adjoining the embeddings of one complete slice to the full ratio field generates $`L`$.
This does not assert that $`L`$ is generated over the smaller ratio field of that slice alone.
That stronger algebraicity issue is addressed by a later argument.

### Compatible slice embeddings and multiplication of ratios

The reindexing lemma w407911 in P.M27906 preserves v499093 under an equivalence of finite index types.
See [P.M27906 11–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L11-L12) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L17-L18).
The join of the field ranges is unchanged because the equivalence is surjective, and the degree condition is unchanged because the two finite types have equal cardinalities.

For a full family on $(\Lambda\times S)\times\operatorname{Fin}(r)$, w609303 is the product identity

$$
B(\iota)=\prod_{l\in\Lambda}B(\iota\circ e_l),
$$

where the smaller products on the right are indexed by $`S`$.
See [P.M27906 14–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L14-L18) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L20-L24).
This is just finite product decomposition over the two block indices.
For permutations $\pi_l$ of $S\times\operatorname{Fin}(r)$, let $\widetilde\pi$ be the permutation of the full row index set acting on each slice by $\pi_l$.
The construction v057790 uses the associativity equivalence for the product types and the permutation family in the second component.
Its defining slice identity is

$$
(\iota\circ\widetilde\pi)\circ e_l=(\iota\circ e_l)\circ\pi_l.
$$

Consequently w123544 rewrites $B(\iota\circ\widetilde\pi)$ as the product over $l$ of $B((\iota\circ e_l)\circ\pi_l)$.
The other elementary comparison w983049 notes that enlarging the coefficient field from $`k`$ to $`F`$ enlarges the field generated by the same ratios, after restricting scalars back to $`k`$.

The map lemma w608453 assumes an algebra map $\alpha:B\to L$ respecting two families of embeddings $j_i,j'_i$, in the sense $\alpha(j_i(a))=j'_i(a)$ for all $i,a$.
See [P.M27906 19–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L19-L26) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L25-L32).
The coefficient fields for these algebra maps are those in the source; no assumption is made that $\alpha$ acts identically on the ambient fields.
For each block, map its determinant along $\alpha$.
By preservation of determinants, the result is the determinant of the matrix of entry images.
The compatibility on each $j_i(\psi_b)$ identifies it with the matrix for $j'_i$.
The helper v797047 of P.M32617 multiplies these identities over the finite set of blocks, using preservation of products by the ring map.
See [P.M32617 212–215](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32617.lean#L212-L215) and [the reading edition](../../Edition/P/AdditionalResults/P/ProductEmbeddingReductionLemmas.lean#L218-L221).
This proves $\alpha(B(j))=B(j')$.
Apply the same identity to the families precomposed by a permutation $\pi$, and use preservation of totalized division.
The result w974397 is

$$
\alpha(B(j\circ\pi)/B(j))=B(j'\circ\pi)/B(j').
$$

Since $\alpha$ is an algebra map over $`k`$, its preimage of the target ratio field contains the coefficients and every generator of the source ratio field.
The intermediate-field generation argument w533356 therefore sends every member of $\Phi(k,\psi,j)$ to a member of $\Phi(k,\psi,j')$.

For v357690 of P.M27906, let $`j`$ be an independent compositum in a field $B$ on the smaller index type $\operatorname{Fin}(s_0)\times\operatorname{Fin}(r)$.
See [P.M27906 72–80](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L72-L80) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L78-L86).
Let $\iota$ be the full family in $`L`$, also an independent compositum.
Use the extension part of w896348 over $`\Omega`$ with the slice injection $e_l$.
It provides an $`\Omega`$-algebra map $\alpha:B\to L$ with $\alpha(j_i(a))=\iota_{e_l(i)}(a)$.
In particular the map agrees with the coefficient maps on $`\Omega`$.
Restrict its scalars to the ground field $`F`$ via the given scalar towers.
By w533356, $\alpha$ maps $\Phi(F,\psi,j)$ into $\Phi(F,\psi,\iota\circ e_l)$.
By the subfamily inclusion of w224932 the latter lies in $\Phi(F,\psi,\iota)$.
Thus the restriction of $\alpha$ to the source ratio field corestricts to a ring map $\beta$ between the two ratio fields.
The construction gives the compatibility

$$
\beta(a)\text{ mapped into }L=\alpha(a\text{ mapped into }B).
$$

The output retains both the compatibility on the indexed copies of $`R`$ and the compatibility on $`\Omega`$.
This pair of maps is used in the subsequent reduction when primitive elements over the ratio fields are transported to each slice.

Finally take a family $\alpha_l$ of such maps, one for each slice, and a family of permutations $\pi_l$ of the smaller index type.
See [P.M27906 83–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27906.lean#L83-L85) and [the reading edition](../../Edition/P/AdditionalResults/B/BlockMonomialProductFactorization.lean#L89-L91).
By w974397 and compatibility of the embeddings,

$$
\alpha_l(B(j\circ\pi_l)/B(j))
=\frac{B((\iota\circ e_l)\circ\pi_l)}{B(\iota\circ e_l)}.
$$

Multiply these equalities over the finite set of slices.
The product of the quotients is the quotient of the two products.
The numerator product is $B(\iota\circ\widetilde\pi)$ by w123544, while the denominator product is $B(\iota)$ by w609303.
This is the exact product identity w938532:

$$
\prod_l\alpha_l(B(j\circ\pi_l)/B(j))
=\frac{B(\iota\circ\widetilde\pi)}{B(\iota)}.
$$

The identity ties the independently selected block permutations to a single full-family permutation, with no alteration of the exponents or coefficients in the block product.
It is an algebraic input for the later valuation estimate in `reduction_main` of P.M27906, not a valuation estimate itself.

### Algebraic descent of linear relations

The relative transcendence degree of two embeddings $x,x':K\to L$ is the transcendence degree of the field generated by $x'(K)$ over $x(K)$.
The source uses that direction in the definition `w022064`.
Two elementary cardinal comparisons precede the field arguments.
First, an $A$-algebraically independent tuple contained in the relative algebraic closure of $N$ in $`M`$ has cardinality at most $\operatorname{trdeg}_A N$.
This follows by viewing the tuple in that algebraic closure and using additivity of transcendence degree together with the zero transcendence degree of an algebraic extension.
Second, let a finite tuple $v$ have cardinality at most $\operatorname{trdeg}_A A(S)$, where all elements of $`S`$ are algebraic over $A(v)$.
A transcendence basis of $A(S)/A$ lies in the relative algebraic closure of $A(v)$; the first comparison bounds its cardinality by $\operatorname{trdeg}_A A(v)$.
The tuple $v$ algebraically generates $A(v)$, so its own cardinality bounds this last degree from above.
Equality in these comparisons shows that $v$ is algebraically independent over $A$.

For the linear-relation descent `w231040`, use the original fields $F,K,A,E,L$ and the indicated maps, with $E/A$ algebraic, $`F`$ relatively algebraically closed in $K$, and $j:K\to L$ an $`F`$-embedding.
Let $z$ be the finite transcendence basis of $K/F$ supplied in the hypotheses.
Assume $|z|\le\operatorname{trdeg}_A A(j(K))$.
Every element of $j(K)$ is algebraic over $A(j(z))$: the polynomial algebra $F[z]$ maps into the relative algebraic closure of this field because the images of the $`F`$-coefficients are algebraic over $A$ and the images of the basis elements are already in the field.
The algebraicity of $K$ over the algebra generated by $z$ transfers along the injective maps.
The second cardinal comparison now proves that $j(z)$ is independent over $A$.
Since $E/A$ is algebraic, the tuple remains independent over $`E`$.
The tensor-product injectivity theorem invoked in the source makes the multiplication map $E\otimes_F K\to L$ injective under these hypotheses.
Hence an identity

$$
\sum_i j(g_i)e_i=0
$$

with $e_i\in E$ implies $\sum_i e_i\otimes g_i=0$ in the tensor product.
Apply $\varphi\otimes 1$ for an arbitrary $`F`$-linear form $\varphi:E\to F$, then use the scalar multiplication identification $F\otimes_F K\simeq K$.
This yields $\sum_i g_i\varphi(e_i)=0$ in $K$, which is the conclusion of the original declaration.
The linear form need not be multiplicative.
The independence of $j(z)$ over the coefficient field is essential to this argument; the proof does not assert injectivity of an arbitrary field multiplication map on a tensor product.

See `w886183`, `w361913`, `v777704`, `w231040`, `w022064` in [P.M19842, 25–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L25-L63) and [TranscendenceDegreeVanishingRelations, 31–69](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L31-L69).

### The common-field test for algebraicity

Let $\varepsilon:K\simeq_k A$, and let $E/A$ be algebraic and equipped with the specified $`F`$-structure.
Put $n=\operatorname{trdeg}_k K$ and $d=\operatorname{trdeg}_F K$.
Fix $x:K\to L$ and $f:F\to L$ as in `v939934`.
The hypothesis is a bound by $d$ for the relative transcendence degree of the pairs $(y,i\circ x)$ in every common-field diagram

$$
j:E\to M,\qquad i:L\to M,\qquad y=j\circ(A\to E)\circ\varepsilon,
$$

where $j|_F=i\circ f$.
The conclusion is that $`f(c)`$ is algebraic over $x(K)$ for each $c\in F$.

To prove it, suppose that some $`f(c)`$ is transcendental over $x(K)$.
Choose a transcendence basis $w$ of $E/F$; since $E/A$ is algebraic and $A\simeq_k K$, additivity gives $\operatorname{trdeg}_k E=n$.
The two tower identities for $E/F/k$ and $K/F/k$ give

$$
\operatorname{trdeg}_kF+|w|=n=\operatorname{trdeg}_kF+d.
$$

All these cardinalities are finite, and hence $|w|=d$.
Embed $`E`$ over $`F`$ into a common field $`M`$ with $`L`$, arranging that the image of $w$ is algebraically independent over $`L`$.
This is the use of the source's field-extension construction; the $`F`$-structure of $`L`$ is the one given by $f$.
If $t$ is the chosen transcendence basis of $K/k$, then $x(t)$ followed by $`f(c)`$ is independent over $`k`$ by the assumed transcendence.
Appending the image of $w$ preserves independence, by its independence over $`L`$.
The resulting tuple has $n+1+d$ elements.
On the other hand, in this common diagram each image of an element of $`E`$ is algebraic over $`y(K)`$ because $E/A$ is algebraic.
In particular this applies to the appended basis and to the image of $`f(c)`$, which agrees with the image of $c$ under $`j`$.
The image of $x(t)$ belongs to $i(x(K))$.
The whole independent tuple is therefore algebraic over the field generated by $i(x(K))$ and $`y(K)`$.
That field has transcendence degree at most $n+d$ over $`k`$, by the common-field hypothesis applied in the specified direction.
This contradicts the cardinality $n+1+d$ of the independent tuple.

See `v939934` in [P.M19842, 64–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L64-L106), [TranscendenceDegreeVanishingRelations, 70–112](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L70-L112).

### Obtaining the stable parameter

The finite-cardinal argument `w546767` concerns predicates $P_i(c)$ with a nonempty initial stage and $c<n$ whenever $P_i(c)$ holds and $i\le n$.
It produces natural numbers $i,d$, with $d<n$, such that $P_i(d)$ holds and every cardinal $c$ with $P_{i+1}(c)$ is at most $d$.
Indeed, if no such stage exists, inductively choose an allowed $c\ge i$ at each stage $i$.
For the induction step all cardinals in question are finite by the bound $c<n$.
Writing the chosen cardinal as a natural number $d\ge i$, the failure of the conclusion means some next cardinal exceeds $d$, and therefore is at least $i+1$.
At stage $n$ this contradicts the strict bound by $n$.

The application in `w938749` starts with a nonzero filtered series $S_\tau(u,c)$ in the space associated with $U$, of order at least $2^n a$, with $a>0$.
Suppose a pair of embeddings satisfying $R_{2^n a}$ had relative transcendence degree at least $n$.
At $j=1$, the order condition supplies the coefficient test for the tuple $u_i\in U$ and gives $\sum_i x'(u_i)x(c_i)=0$.
Use linear-relation descent with $F=k$, $A=E=x(K)$, and the basis $t$ of $K/k$.
The rank hypothesis for that descent is exactly the supposed lower bound $n$ on the relative transcendence degree.
We obtain, for every $`k`$-linear form $\varphi:x(K)\to k$, the identity $\sum_i u_i\varphi(x(c_i))=0$ in $K$.
Apply the ambient Taylor expansion, take any coefficient, and map the identity by $`x`$.
The resulting projected identities satisfy the hypotheses of the linear-form reconstruction lemma for every multi-index.
Reconstruction and injectivity of $`x`$ give $W_N(u,c)$ for every natural cutoff $N$.
Thus the original series has infinite order and is zero, a contradiction.
We have proved that all pairs satisfying $R_{2^n a}$ have relative transcendence degree strictly less than $n$.

Set $P_i(c)$ to mean that some pair satisfying $R_{2^i a}$ has relative transcendence degree $c$.
At stage zero the pair of identity embeddings is admissible, since the degree-zero coefficient of a Taylor expansion is the original element and $aj>0$ for $j>0$.
The monotonicity of $`R`$ gives the strict bound $c<n$ at every $i\le n$.
Applying `w546767` produces a pair $(x,x')$ of relative transcendence degree $d<n$ satisfying $R_b$, where $b=2^i a$, such that all pairs satisfying $`R_{2b}`$ have relative degree at most $d$.

The relation $R_b$ is invariant under simultaneous postcomposition by a field embedding: the identities defining it are preserved and reflected by an injective map.
The composition result above supplies the second relation $`R_{2b}`$ required by the source's intermediate-field input `w811979`.
Apply that input to obtain $F\subset K$, relatively algebraically closed in $K$, with $\operatorname{trdeg}_F K=d$, and such that every element of $x'(F)$ is algebraic over $x(K)$.
The inequality $d<n$ shows $F\ne k$ by the tower identity; it does not require the extension $K/F$ to be algebraic.

See `w546767` and the initial part of `w938749` in [P.M19842, 107–124](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L107-L124) and [194–228](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L194-L228); reading ranges [113–130](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L113-L130) and [200–234](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L200-L234).

### Transporting the vanishing implication to the new field

There is still an implication to prove on the Taylor frame of $`F`$: the construction of $`F`$ alone does not prove `w163397`.
The original helper `w440554` supplies this implication in the field diagram appearing in the previous two steps.
Let $\varepsilon:K\simeq_k A$, let $E/A$ be algebraic, and assume $`x`$ factors through these maps into $`L`$.
Let $x'$ be the underlying $`k`$-map of the given $`F`$-embedding $j':K\to L$.
Retain $R_b(x,x')$, $a\le b$, $`\operatorname{trdeg}_F K=d\le\operatorname{trdeg}_A A(j'(K))`$, and the universal relative-degree bound for $`R_{2b}`$.
Fix a Taylor frame $`\tau'`$ on $`F`$ and embeddings $`y:K\to L'`$, $`f:F\to L'`$ satisfying the vanishing implication in the premise of `w163397`.
To show $`f(c)`$ algebraic over $`y(K)`$, use the common-field test, now with $`L'`$ and $`y`$ in place of $`L`$ and $`x`$ in that test.
For any diagram $`j:E\to M`$, $`i':L'\to M`$, $`x_1=j\circ(A\to E)\circ\varepsilon`$, compatible over $`F`$, it suffices to prove $`R_{2b}(x_1,i'\circ y)`$.

Take a positive power index $\ell$, tuples $u_i\in U^\ell,c_i\in K$ and $W_{2b\ell}(u,c)$.
Set $e_i=(A\to E)(\varepsilon(c_i))$.
The propagated coefficient relation for the original $x,x'$ gives $\sum_i j'([X^\beta]\tau(u_i))e_i=0$ in $`L`$ whenever $|\beta|<b\ell$.
In particular this holds at every $|\beta|<a\ell$.
Linear-relation descent through any $`F`$-linear form $\varphi:E\to F$ gives

$$
\sum_i [X^\beta]\tau(u_i)\varphi(e_i)=0\qquad(|\beta|<a\ell).
$$

The Taylor coefficient test identifies this with the order condition for $`S_{\tau'}(u,(\varphi(e_i))_i)`$.
The hypothesis on $`y,f`$ now gives $`\sum_i y(u_i)f(\varphi(e_i))=0`$.
Map this identity into $`M`$ by $`i'`$; compatibility of the common diagram identifies $`i'f(\varphi(e_i))`$ with the image under $`j`$ of the corresponding $`F`$-scalar in $`E`$.
Reconstruct the sum with the unprojected $`e_i`$ using the linear-form lemma.
This is the required $`R_{2b}(x_1,i'\circ y)`$ relation.
The universal bound and the common-field test give the claimed algebraicity.

In `w938749` the field $A$ is the image $x(K)$ and $`E`$ is its relative algebraic closure in $`L`$.
The new $`F`$ embeds into $`E`$ by restriction of $x'$ precisely because the intermediate-field input supplied algebraicity of $x'(F)$ over $x(K)$.
These are the actual choices supplying the compatibility hypotheses of `w440554`.
Thus its conclusion is the first clause of the new-field statement `w250492`.
For the other clause, take any nonzero filtered series on $`F`$ associated with a positive power of $U$.
The equality of extended orders established above transports it to a nonzero filtered series in the ambient frame.
The ambient bound $Tj$ applies at the same power $`j`$, and hence is also a bound on the original series on $`F`$.
This proves the second clause, with the same $T$, without loss of a factor depending on the new field.

See `w440554` and the conclusion of `w938749` in [P.M19842, 173–228](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19842.lean#L173-L228), [TranscendenceDegreeVanishingRelations, 179–234](../../Edition/P/AdditionalResults/T/TranscendenceDegreeVanishingRelations.lean#L179-L234).
The two-clause interface `w250492` is [P.M32806, 53–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32806.lean#L53-L54), [TaylorExpansionBoxesAndVanishingOrders, 59–60](../../Edition/P/AdditionalResults/T/TaylorExpansionBoxesAndVanishingOrders.lean#L59-L60).

## Why a derivation acting by a matrix on the generators must be scalar

The determinant-ratio argument needs a restriction on derivations that act on a finite family by a matrix, up to a common multiple of the family.
The required statement is w226204, supplied by v821038 and used to construct w781405.
It is not an assumption that every derivation of a general-type field vanishes.
The restriction is on derivations satisfying a particular equation on a linearly independent family whose pairwise ratios generate the field.
The source proves the restriction by passing to an algebraically closed coefficient field and then excluding two ways a derivation could make that field rational over an intermediate field.

### Excluding a rational function field

The statement w275580 in P.M32657 says that if $t$ is transcendental over $K$ and $K(t)=L$, then $L/K$ is not of general type.
In v343061 the input is w710439, the general-type criterion giving a nonzero element satisfying the weighted derivation bounds.
Assume for a contradiction that $L/K$ is of general type.
The singleton tuple indexed by Unit, with value $t$, is a transcendence basis by w131110.
The dual-derivation result w979282 therefore gives a family $D$ indexed by Unit.
Its unique member has $D(t)=1$, by the diagonal part of the duality condition.
Apply the forward direction of w710439 to this basis and the singleton height tuple with value $t$.
It supplies $m>0$ and $g\ne0$.
For every discrete valuation ring $O$ over $K$, the criterion supplies an integral tuple $u$ and a bound on the valuation of $g$.
The multiplier on the right is the inverse of the height of the singleton tuple.
That height is at least one by its definition as a maximum with one.
Consequently its inverse is at most one, and the factor can be discarded in this upper bound.
The determinant w707046 has a single row and column, so its value is $D(u(*))$.
Thus the resulting assertion is a bound of the form

```math
v_O(g)\le v_O(D(u(*)))^m,\qquad u(*)\in O
```

for every such $O$, with the same positive $m$ and nonzero $g$.
The source applies w117377 from P.M48928 to precisely this assertion.
That theorem excludes it for the rational function field generated by $t$ and a derivation sending $t$ to one.
In particular, the conclusion is not obtained by assuming that a general-type field has no transcendental elements.
The contradiction uses the uniform local valuation condition over all discrete places.

See [P.M55691 9–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M55691.lean#L9-L17) and [the reading edition](../../Edition/P/AdditionalResults/R/RationalImageHeightAssembly.lean#L14-L22).

### Lifting a derivation to the algebraic coefficient extension

In P.M30056 the fields are $k,F,L,K$, with the specified tower of algebras $k\to F\to L$.
The embedding $j:K\to L$ is a $`k`$-algebra map.
Suppose $F/k$ is algebraic and the image of $K$ generates $`L`$ over $`F`$ as a field.
The first result w974392 lifts a $`k`$-derivation $\delta$ of $K$ to a $`k`$-derivation $d$ of $`L`$ satisfying

$$
d(j(a))=j(\delta(a)).
$$

To justify this lift, use $`j`$ itself to give $`L`$ its $K$-algebra structure.
The compatibility of $`j`$ with $`k`$ gives the scalar tower $k\to K\to L$.
The characteristic of $K$ is zero because the map from $`k`$ is injective.
The source must show that the resulting extension $L/K$ is algebraic before calling the derivation-extension theorem.
An arbitrary element of $`L`$ belongs to the field adjoined over $`F`$ by the range of $`j`$.
The proof uses field-adjoin induction on this membership.
An element in the range is the image of an element of $K$, so it is algebraic over $K$.
An element coming from $`F`$ is algebraic over $`k`$, and hence its image in $`L`$ is algebraic over $K$.
The algebraic elements are closed under addition, inversion and multiplication.
These cases prove algebraicity of the entire extension.
The original call w463765 then extends the derivation along the algebraic tower.
The resulting derivation is initially over $`k`$, not asserted to be over $`F`$ at this point.

See [P.M30056 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30056.lean#L8-L22) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralTypeExcludesSimpleTranscendental.lean#L14-L28).

The second result w252292 uses the general-type stability input w456900 and the exclusion w275580 just discussed.
Assume $K/k$ is of general type and $L=F(j(K))$.
For an intermediate field $K_0$ of $L/F$, suppose that $t\in L$ is transcendental over $K_0$.
The goal is to exclude $L=K_0(t)$.
If this equality held, $L/K_0$ would be finitely generated, with the single generator $t$.
The scalar tower $k\to K_0\to L$ is inherited from the prescribed algebra structures.
Since $F\subseteq K_0$, generation of $`L`$ by the image of $K$ over $`F`$ implies generation by that image over $K_0$.
The extension of the latter adjoined field to $`L`$ is therefore algebraic (it is the top intermediate field).
These are the hypotheses of the general-type base-change theorem w456900.
It gives general type of $L/K_0$.
But w275580 applied over $K_0$ excludes general type of the simple transcendental extension $K_0(t)$.
This is why the proof rules out every such intermediate field, not merely rationality over $`F`$ itself.

See [P.M30056 24–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30056.lean#L24-L30) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralTypeExcludesSimpleTranscendental.lean#L30-L36).

### The generalized eigenspaces of a derivation

Work now with a field extension $L/F$ and an $`F`$-derivation $d:L\to L$.
The proof in P.M80563 uses its underlying $`F`$-linear endomorphism, called v676901.
Write $`E`$ for this endomorphism, and write $A(c)$ for its maximal generalized eigenspace at $c\in F$.
An element of $A(c)$ is annihilated by $`(E-c\,\mathrm{id})^n`$ for some natural number $n$.
This is a generalized eigenspace, not just the kernel of $`E-c\,\mathrm{id}`$.
The distinction is necessary in the case where the restriction of $`E`$ to a finite-dimensional invariant space has a nontrivial nilpotent part.

There are two preliminary observations.
In characteristic zero, w084031 proves that $d$ annihilates an element $a$ algebraic over $`F`$.
Apply $d$ to the minimal polynomial evaluated at $a$.
The chain rule and the fact that $d$ kills coefficients give

```math
0=(\operatorname{minpoly}_F(a))'(a)\,d(a).
```

Irreducibility of the minimal polynomial and characteristic zero give separability.
Its derivative does not vanish at the root $a$.
Since $`L`$ is a field, $d(a)=0$.
The argument uses algebraicity of $a$; it does not say $d$ vanishes on all of $`L`$.

The result up permits a change of coefficient field for the same underlying function.
Suppose a field $`k`$ has an algebra structure on $`L`$ and $d$ annihilates the image of every element of $`k`$.
The source constructs a $`k`$-linear derivation $d'$ with $d'(a)=d(a)$.
Additivity and the product rule are inherited from $d$.
For $c\in k$ and $a\in L$, the product rule applied to the image of $c$ times $a$ gives

```math
d(ca)=c\,d(a),
```

because the other term is zero by the hypothesis on $`k`$.
This supplies exactly the new scalar-linearity condition.
The construction does not require changing the additive map or its Leibniz rule.

See [P.M80563 9–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L9-L20) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L15-L26).

The main multiplicative property of the generalized eigenspaces is proved by w918528.
For $c,e\in F$ suppose

```math
(E-c\,\mathrm{id})^m a=0,\qquad
(E-e\,\mathrm{id})^n b=0.
```

The conclusion is

```math
(E-(c+e)\,\mathrm{id})^{m+n}(ab)=0.
```

The induction is on the sum $s=m+n$, with the two exponents and the two elements varying.
If $s=0$, the exponent $m$ is zero.
The first assumption then says that $a=0$, and the desired product is zero.
For positive $s$, the proof separately handles $m=0$ and $n=0$.
In each of these cases one of the elements is zero, so the conclusion follows immediately.
In the remaining case write the exponents as $m'+1$ and $n'+1$.
The central identity is

```math
(E-(c+e)\,\mathrm{id})(ab)
=((E-c\,\mathrm{id})a)b+a((E-e\,\mathrm{id})b).
```

Indeed, expand the left-hand side using the Leibniz rule and distribute the scalar $(c+e)$.
Both terms on the right have one fewer shifted endomorphism left to apply to one factor.
The induction hypothesis applies to the first with exponents $m'$ and $n'+1$.
Its first annihilation condition is obtained by composing the power of the shifted endomorphism with one more application of the same endomorphism.
The second annihilation condition is unchanged from the original hypothesis on $b$.
The induction hypothesis applies to the second term with exponents $m'+1$ and $n'$.
Here it is the hypothesis on $b$ that loses one application, while that on $a$ is unchanged.
Both exponent sums are $s-1$.
By additivity the remaining power of the shifted operator kills the sum of the two terms.
This proves the displayed formula with exponent $m+n$.
There is no requirement that $d$ be diagonalizable.
Taking witnesses for membership in the maximal generalized eigenspaces gives w140705:

$$
a\in A(c),\ b\in A(e)\quad\Longrightarrow\quad ab\in A(c+e).
$$

The special case $c=0$ is characterized separately by w017836:

$$
a\in A(0)\quad\Longleftrightarrow\quad \exists n,\ E^n(a)=0.
$$

In this case the condition is local nilpotence on the individual element, not a single nilpotence index for the field.

See [P.M80563 22–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L22-L50) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L28-L56).

The obstruction encoded by w816339 is that there exist an intermediate field $K$ of $L/F$ and an element $t$ transcendental over $K$ with $K(t)=L$.
The helper w887455 allows one to prove the last equality by checking a generating set.
If $`S`$ generates $`L`$ as a field over $`F`$, and all of $`S`$ lies in $K(t)$, then $K(t)=L$.
The proof restricts scalars on the intermediate field $K(t)$ to $`F`$ and uses the universal property of field adjunction.
This is an equality of intermediate fields rather than of polynomial subalgebras.
It will be used in both of the following cases.

See [P.M80563 52–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L52-L55) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L58-L61).

### The locally nilpotent case produces a rational generator

First suppose the field is generated over $`F`$ by a set $`S`$ contained in $A(0)$.
Suppose that some $x\in S$ has $d(x)\ne0$.
The source constructs a transcendental generator over the constant field of $d$.

Define $`C=\{a\in L:d(a)=0\}`$, called v569334.
The proof defines $C$ as an intermediate field over $`F`$.
For two constants, the derivative of their product vanishes by the product rule.
The derivative of their sum vanishes by additivity.
The image of every coefficient of $`F`$ is constant by the defining property of an $`F`$-derivation.
The inverse formula for a derivation shows that the inverse of a constant is constant.
Thus $C$ contains the coefficient field and is closed under the field operations.
By up the function $d$ can also be viewed as a derivation over $C$.

The source needs polynomial antiderivatives over a field of characteristic zero.
The lemma v034485 proves their existence by induction on polynomials, using sums and monomials.
For a monomial $cX^n$, the chosen antiderivative is

$$
\frac{c}{n+1}X^{n+1}.
$$

The denominator is nonzero by characteristic zero.
The derivative of this polynomial is the original monomial.
In the additive case the sum of two antiderivatives differentiates to the sum of the two polynomials.
This argument gives an actual polynomial, not a formal infinite series.

See [P.M80563 57–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L57-L76) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L63-L82).

The theorem v509967 first uses local nilpotence of $`x`$ to find $s$ with

$$
d(s)\ne0,\qquad d^2(s)=0.
$$

Indeed, choose an exponent $n$ annihilating $`x`$.
Induct on that exponent with the element varying.
If the exponent is zero, then $x=0$ and the assumption $d(x)\ne0$ is impossible.
At a positive exponent, if $d^2(x)=0$, take $s=x$.
Otherwise apply the induction hypothesis to $d(x)$, whose annihilating exponent is one smaller and whose derivative is still nonzero.
The characteristic of $`L`$ is inherited from $`F`$.
With this choice of $s$, set

$$
t=s/d(s).
$$

The denominator is nonzero.
Its derivative vanishes since $d^2(s)=0$.
The product and inverse rules therefore give $d(t)=1$.
The derivation $d'$ over the constant field $C$ agrees with $d$ everywhere.
If $t$ were algebraic over $C$, w084031 applied to $d'$ would give $d(t)=0$.
This contradicts $d(t)=1$.
Consequently $t$ is transcendental over $C$.

It remains to show that $C(t)$ contains every generator $a\in S$.
Again choose an exponent $n$ with $E^n(a)=0$.
This time the source proves the stronger assertion that $a$ is a polynomial in $t$ with coefficients in $C$.
The proof is by induction on $n$.
For $n=0$, the equation gives $a=0$, represented by the zero polynomial.
For $n>0$, the induction hypothesis represents $d(a)$ as $p(t)$ for a polynomial $p\in C[X]$.
Choose $q\in C[X]$ with $q'=p$ by v034485.
Because the derivation over $C$ kills the coefficients, its chain rule gives

$$
d(q(t))=q'(t)d(t)=p(t)=d(a).
$$

Thus $a-q(t)$ belongs to the constant field $C$.
Adding that constant as the constant polynomial gives a polynomial representing $a$.
This completes the induction for each generator independently.
Polynomial evaluation at $t$ lies in the algebra adjoined by $t$, and hence also in the intermediate field $C(t)$.
The helper w887455 now gives $L=C(t)$.
Together with transcendence of $t$ over $C$, this proves w816339.
The locally nilpotent case does not use algebraic closedness of $`F`$.
It uses characteristic zero and the hypothesis that the generating set lies in the zero generalized eigenspace.

See [P.M80563 78–108](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L78-L108) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L84-L114).

### The nonzero generalized weight case produces a rational generator

The other case of the proof uses a finite family of eigenvalues and the presence of a nonzero eigenvalue with a nonzero generalized eigenvector.
The field $`F`$ has characteristic zero.
The weights used in the argument are rational numbers obtained from eigenvalues by an additive map $\ell:F\to\mathbb Q$.
The map need not respect multiplication.
The source defines two constructions G and H.

For a subset $S\subseteq\mathbb Q$, let

$$
G(S)=\sum_{\ell(c)\in S}A(c).
$$

This denotes the supremum of the indicated submodules, not the set-theoretic union of the generalized eigenspaces.
If $a\in A(c)$ and $\ell(c)\in S$, then $a\in G(S)$ by w813647.
If $S\subseteq T$, then $G(S)\subseteq G(T)$ by w359530.
For $a\in L$, the predicate $H(S,a)$ is defined by the existence of a rational weight $q$ and an element $b\ne0$ such that

```math
b\in G(\{q\}),\qquad ab\in G(\{p:p-q\in S\}).
```

The nonzero denominator $b$ allows a quotient of generalized weight spaces to be assigned a weight condition.
The denominator is itself in a single-weight subspace.
The numerator need not be in a single-weight subspace when $`S`$ has more than one element.
The definition does not assert uniqueness of the witness or identify $H(S,a)$ with $a\in G(S)$.

See [P.M80563 110–116](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L110-L116) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L116-L122).

Suppose that every sum of a weight in $`S`$ and a weight in $T$ lies in $U$.
The lemma w599162 proves

$$
a\in G(S),\ b\in G(T)\quad\Longrightarrow\quad ab\in G(U).
$$

First fix $c$ with $\ell(c)\in S$ and $a\in A(c)$.
Multiplication on the left by $a$ is an $`F`$-linear map.
For $e$ with $\ell(e)\in T$, multiplication carries $A(e)$ into $A(c+e)$ by w140705.
The latter generalized eigenspace is included in $G(U)$ since $\ell(c+e)=\ell(c)+\ell(e)\in U$.
The universal property of the supremum gives that all of $G(T)$ is carried into $G(U)$.
Next fix the element $b\in G(T)$.
Use multiplication on the right by $b$ as an $`F`$-linear map.
The first step shows that every summand $A(c)$ of $G(S)$ lies in the inverse image of $G(U)$.
Taking the supremum proves the claim for all $a\in G(S)$.
This two-step argument avoids assuming that every element of a sum of eigenspaces lies in an individual eigenspace.

The unit $1$ belongs to $`G(\{0\})`$ by w648397, since $d(1)=0$ and $\ell(0)=0$.
With denominator $1$ and weight $0$, any membership $a\in G(S)$ gives $H(S,a)$ by w258478.
In particular the zero element has this latter predicate for every weight set.
These facts supply both the base case for powers and the zero cases of later arguments.

See [P.M80563 117–123](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L117-L123) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L123-L129).

The multiplication rule w543634 extends w599162 to H.
Suppose $H(S,a)$ is witnessed by $q,u$ and $H(T,b)$ by $r,v$.
Use the product $uv$ as denominator; it is nonzero because both original denominators are nonzero.
It belongs to $`G(\{q+r\})`$ by w599162.
The numerator for the product is

$$
(ab)(uv)=(au)(bv).
$$

A weight of $au$ has difference from $q$ in $`S`$, and a weight of $bv$ has difference from $r$ in $T$.
The sum of these differences is in $U$ by hypothesis.
Applying w599162 to the two numerators proves $H(U,ab)$.

For addition, w063142 assumes the same set $`S`$ for both elements.
Use the same product denominator $uv$ and the same weight $q+r$.
The numerator splits as

$$
(a+b)uv=(au)v+u(bv).
$$

The first term has weight differences in $`S`$ because the second factor contributes the single weight $r$.
The second term has weight differences in $`S`$ because the first factor contributes the single weight $q$.
The corresponding $G$ is a submodule, so it contains their sum.
This proves $H(S,a+b)$ without assuming that $`S`$ itself is closed under addition.

See [P.M80563 124–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L124-L139) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L130-L145).

For inversion, w800684 assumes $`H(\{k\},a)`$.
If $a=0$, the inverse is zero and its membership follows from the zero submodule element.
Otherwise write the witness as $q,u$.
The numerator $au$ is nonzero.
It lies in the single-weight subspace $`G(\{k+q\})`$, since its weight difference from $q$ is $`k`$.
Use $au$ as a denominator for $a^{-1}$.
Multiplying that denominator by $a^{-1}$ gives $u$, which has weight $q$.
The difference from the new denominator weight $k+q$ is $-k$.
Thus $`H(\{-k\},a^{-1})`$ holds.
The zero case is included in the formal statement and is not used to supply a nonzero denominator for a nonzero homogeneous element.

Induction using multiplication gives w666543:

```math
H(\{k\},a)\quad\Longrightarrow\quad H(\{nk\},a^n)
```

for natural $n$.
The exponent-zero case uses $1$ with weight zero.
For a successor exponent, the weight of the product is the old weight plus $`k`$.
The integer-power version w592921 follows by writing an integer as a natural number or its negative.
In the negative case use w800684 on the natural power.
The integer exponents are essential below, where the grading subgroup is a subgroup of the integers rather than just the natural numbers.

See [P.M80563 140–161](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L140-L161) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L146-L167).

The proof must separate weight zero from nonzero weights.
The lemma w000454 says that $`H(\mathbb Q\setminus\{0\},1)`$ is false.
Suppose such a membership had a witness $q,u$.
The denominator lies in $`G(\{q\})`$.
Since multiplication by $1$ leaves it unchanged, the numerator condition puts the same element in the supremum of generalized eigenspaces with rational weights different from $q$.
The two sets of eigenvalues indexing these suprema are disjoint: their images under $\ell$ cannot be both equal to and different from $q$.
The maximal generalized eigenspaces of a linear endomorphism are independent.
Their suprema over disjoint index sets therefore intersect only in zero.
The denominator would be zero, contradicting its defining condition.
The argument works even if $\ell$ is not injective, since disjointness is checked on preimages of disjoint sets.

Define $C_\ell$ as the intermediate field v436134 whose carrier is

```math
\{a:H(\{0\},a)\}.
```

It is not defined as the constant field of $d$.
Multiplication preserves this set by the H multiplication rule with $0+0=0$.
Addition preserves it by the H addition rule.
Every coefficient of $`F`$ belongs to it because $`G(\{0\})`$ contains $1$ and is closed under $`F`$-scalar multiplication.
Inversion preserves it by the singleton-weight inverse rule with $-0=0$.
These properties construct the intermediate field in the original proof.

See [P.M80563 162–173](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L162-L173) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L168-L179).

The lemma w188619 proves transcendence over $C_\ell$ of any nonzero element $t$ with $`H(\{g\},t)`$ for $g\ne0$.
Assume instead that $t$ is algebraic.
Because $t\ne0$, choose an annihilating polynomial $p$ over $C_\ell$ whose constant coefficient is nonzero.
The nonzero constant coefficient matters: it will be inverted at the end.
Expanding polynomial evaluation and separating the constant term gives

$$
\sum_{i<p.\mathrm{natDegree}}p_{i+1}t^{i+1}=-p_0.
$$

Here the coefficients are viewed in $`L`$ by the intermediate field inclusion.
For each summand, its coefficient has H weight zero.
The integer $i+1$ is positive, so $(i+1)g\ne0$ in $\mathbb Q$.
The power rule places $t^{i+1}$ in H with singleton weight $(i+1)g$.
The product rule places the summand in $`H(\mathbb Q\setminus\{0\},-)`$.
The sum also lies in this predicate by induction using the addition rule; the empty sum is zero and satisfies the predicate.
The coefficient $(-p_0)^{-1}$ lies in $C_\ell$, hence has H weight zero.
Multiplying the sum by it keeps the weight set in the complement of zero.
The polynomial equation makes the resulting element exactly $1$.
This contradicts w000454.
Thus the nonzero homogeneous weight produces a transcendental element over the weight-zero field.
This is not merely a consequence of a nonzero derivative of $t$.

See [P.M80563 174–189](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L174-L189) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L180-L195).

The theorem tor combines these facts under a finite-eigenvalue hypothesis.
Assume a generating set $`S`$ for $L/F$ is contained in the supremum of $A(c)$ for $c$ in a finite set $\Lambda\subseteq F$.
Assume also there exist $c_0\in\Lambda$, $c_0\ne0$, and $x\in A(c_0)$ with $x\ne0$.
The proof chooses a $\mathbb Q$-linear functional on $`F`$ that does not vanish at $c_0$.
This is possible by separation of nonzero vectors by the algebraic dual of a vector space.
Because $\Lambda$ is finite, the values of this functional on $\Lambda$ have a common nonzero integer denominator.
Multiplying by that denominator gives an additive map $\ell:F\to\mathbb Q$ such that

$$
\ell(c_0)\ne0,\qquad
\ell(c)\in\mathbb Z\quad(c\in\Lambda).
$$

The source uses IsLocalization.exist_integer_multiples for this denominator choice.
The scaling does not annihilate the nonzero value at $c_0$.

Define an additive subgroup $\Gamma$ of $\mathbb Z$ by

```math
n\in\Gamma\quad\Longleftrightarrow\quad
\exists a\ne0,\ H(\{n\},a),
```

where the integer is cast into $\mathbb Q$ in the predicate.
The group addition law follows from multiplication of nonzero witnesses and the singleton-weight multiplication rule.
The zero weight has nonzero witness $1$.
The negative weight has nonzero witness $a^{-1}$ by the inversion rule.
The source uses cyclicity of subgroups of $\mathbb Z$ to choose an integer $g$ generating $\Gamma$.
Because $g$ belongs to $\Gamma$, choose a nonzero $t$ with H weight $g$.

For any $c\in\Lambda$ and any nonzero $a\in A(c)$, the integer representing $\ell(c)$ belongs to $\Gamma$.
Indeed, $a$ itself is a witness via inclusion in $`G(\{\ell(c)\})`$ and the implication from G to H.
Cyclicity gives an integer $`k`$ such that $\ell(c)=kg$.
Apply this fact to the specified nonzero element in $A(c_0)$.
Since $\ell(c_0)\ne0$, the generator $g$ cannot be zero.
By w188619, the element $t$ is transcendental over $C_\ell$.

It remains to prove that $C_\ell(t)=L$.
For a nonzero $a\in A(c)$ with $c\in\Lambda$, use the integer $`k`$ with $\ell(c)=kg$.
The integer power $t^k$ is nonzero and has H weight $kg$.
Its inverse has H weight $-kg$.
As $a$ has H weight $kg$, the product

$$
a(t^k)^{-1}
$$

has H weight zero and hence lies in $C_\ell$.
Multiplying this element by $t^k$ recovers $a$.
The field $C_\ell(t)$ contains all integer powers of $t$ and all elements of $C_\ell$.
It therefore contains $a$.
If $a=0$, containment is automatic.
The field, restricted to scalars in $`F`$, has an underlying $`F`$-submodule that contains every $A(c)$ for $c\in\Lambda$.
It contains their supremum, hence all of $`S`$.
The helper w887455 gives the desired field-generation equality.
This proves w816339.
No decomposition of arbitrary field elements into finitely many eigenvectors is assumed: only the generating set needs membership in the specified finite supremum.

See [P.M80563 192–220](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L192-L220) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L198-L226).

### A finite-dimensional invariant generating span must have zero derivative

The next result v537254 assumes $`F`$ algebraically closed and of characteristic zero.
Let $x:\iota\to L$ be a finite family generating $`L`$ over $`F`$ as a field.
Suppose $d(x_i)$ lies in the $`F`$-span of that family for every $i$.
Suppose also that w816339 is false.
The conclusion is $d(x_i)=0$ for every $i$.

Write $`V=\operatorname{span}_F\{x_i\}`$.
By the hypothesis on the generators and linearity, the endomorphism $`E`$ carries $V$ into $V$.
The submodule $V$ is finite-dimensional because the index type is finite.
Restrict $`E`$ to an endomorphism of $V$.
Over the algebraically closed field $`F`$, the supremum of the maximal generalized eigenspaces of this restricted endomorphism is all of $V$.
The inclusion of $V$ into $`L`$ maps each such generalized eigenspace into the corresponding $A(c)$ for $`E`$ on $`L`$.
Consequently every $x_i$ belongs to the supremum of all $A(c)$ in $`L`$.
This is the precise place where algebraic closedness is used to pass to generalized eigenspaces.
The argument does not require the restricted endomorphism to be semisimple.

Suppose $d(x_i)\ne0$ for some fixed $i$.
The source splits according to whether there exist $c\ne0$ and a nonzero element $a\in A(c)$.
In the affirmative case, each of the finitely many $x_j$ belongs to a finite supremum of generalized eigenspaces, by the finite-support property of membership in a supremum of submodules.
Choose a finite set of eigenvalues for each $`j`$.
Take their finite union and insert the eigenvalue $c$ with the given nonzero generalized eigenvector.
The resulting finite set meets the hypotheses of tor.
That theorem yields w816339, contrary to the assumed absence of a rational generator over an intermediate field.
In the negative case, every generalized eigenspace with $c\ne0$ contains only zero.
Thus the supremum containing all $x_j$ is contained in $A(0)$.
The generating family lies in the zero generalized eigenspace.
Apply v509967 with the selected generator whose derivative is nonzero.
It again yields w816339, a contradiction.
Both cases exclude the assumption $d(x_i)\ne0$.
In particular, the proof uses the absence of simple transcendental generation at precisely the two places where the preceding constructions produce it.

See [P.M80563 222–246](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L222-L246) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L228-L252).

### Removing a common scalar term by dividing by an eigenvector

The lemma w648953 works with a finite family $\psi$ whose pairwise ratios generate $`L`$ over $`F`$.
It assumes that at least one $`\psi_{i_0}`$ is nonzero.
For an element $\mu\in L$, suppose

```math
d(\psi_i)-\mu\psi_i\in\operatorname{span}_F\{\psi_j\}
```

for all indices.
Continue to assume that $`F`$ is algebraically closed of characteristic zero and w816339 is false.
The claim is that there exists a single $c\in F$ with

$$
d(\psi_i)-\mu\psi_i=c\psi_i
$$

for all $i$.

The linear endomorphism $`E-\operatorname{mul}_\mu`$ preserves the finite-dimensional span of the family.
The span is nontrivial because it contains the specified nonzero $`\psi_{i_0}`$.
Consequently its restricted endomorphism has an eigenvalue $c$ and a nonzero eigenvector $\phi$.
As an element of $`L`$, this means

$$
d(\phi)-\mu\phi=c\phi,\qquad\phi\ne0.
$$

For arbitrary $a\in L$, the product and inverse rules and this eigenvector identity give

$$
d(a\phi^{-1})=(d(a)-\mu a-ca)\phi^{-1}.
$$

The source uses $\phi$ as a common denominator for the family, not as a new field generator assumed independent of it.
Let the new family consist of $\psi_i\phi^{-1}$.
Multiplication by $\phi^{-1}$ carries the old span into the new span by linearity.
The displayed derivative identity and the hypothesis show that the derivative of every member of the new family lies in its span.
The new family generates $`L`$ as a field: for every pair of indices the quotient of the new elements is the original quotient $\psi_i/\psi_j$.
The common nonzero factor cancels, so the field generated by the new elements contains all the original ratios.
Their field generation hypothesis gives the equality with $`L`$.
The result v537254 now shows that every new generator has derivative zero.
Since $\phi^{-1}\ne0$, the derivative identity forces $d(\psi_i)-\mu\psi_i-c\psi_i=0$ for every $i$.
The same eigenvalue $c$ works for all of them.

See [P.M80563 248–270](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L248-L270) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L254-L276).

### Descending the scalar matrix from the algebraic coefficient extension

The theorem w443571 returns to the embedding $j:K\to L$ over $`k`$, with $F/k$ algebraic and $`F`$ algebraically closed.
It assumes $`k`$ has characteristic zero, $L=F(j(K))$, and the image family $j\circ\psi$ is linearly independent over $`F`$.
The original ratios $\psi_i/\psi_j$ generate $K$ over $`k`$.
The given equation for a $`k`$-derivation $\delta$ of $K$ is

$$
\delta(\psi_i)=\sum_l B_{il}\psi_l+\mu\psi_i,
\qquad B\in\operatorname{Mat}_r(k),\quad\mu\in K.
$$

A derivation $d_1$ over $`k`$ on $`L`$ is supplied, agreeing with $\delta$ on the image of $K$.
Also w816339 for $L/F$ is false.
The conclusion is $B=\operatorname{scalar}(c)$ for a coefficient $c$ in $`k`$, not merely in $`F`$.

First split on whether the index type $\operatorname{Fin}r$ is empty.
When it is empty all such matrices are equal, so the scalar matrix with coefficient zero suffices.
Otherwise choose an index $i_0$.
Characteristic zero of $`F`$ follows from the injection of $`k`$.
Since every element of $`F`$ is algebraic over $`k`$, w084031 shows that $d_1$ annihilates the image of $`F`$ in $`L`$.
Using up, view the same function as an $`F`$-derivation $d$.
By the lift identity and the original matrix equation,

```math
d(j(\psi_i))-j(\mu)j(\psi_i)
=\sum_l \operatorname{algebraMap}_{k,F}(B_{il})\,j(\psi_l).
```

The scalar tower accounts for the coefficient on the right.
The image of a ratio is the ratio of the images, because $`j`$ is a field homomorphism.
The field generated over $`F`$ by all image ratios contains $j(K)$: restrict scalars to $`k`$, take the inverse image under $`j`$, and use the original generation of $K$ by the ratios.
Since $j(K)$ generates $`L`$ over $`F`$, the image ratios generate $`L`$.
The image family has a nonzero member at $i_0$ by linear independence.
The displayed equation has its right-hand side in the span of the family.
All hypotheses of w648953 over $`F`$ are now satisfied.
It yields $c_F\in F$ with

$$
d(j(\psi_i))-j(\mu)j(\psi_i)=c_Fj(\psi_i)
$$

for each $i$.

Subtract this equation from the matrix equation row by row.
For a fixed $i$, linear independence of the image family implies that each coefficient in the relation vanishes.
Thus

```math
\operatorname{algebraMap}_{k,F}(B_{il})
=\begin{cases}c_F&i=l,\\0&i\ne l.\end{cases}
```

In particular $c_F$ is the image of the specific coefficient $B_{i_0i_0}$.
Choose $c=B_{i_0i_0}\in k$.
Injectivity of the scalar map from $`k`$ to $`F`$ proves equality of every matrix entry with the corresponding entry of $\operatorname{scalar}(c)$.
This final step is needed to get the scalar conclusion over the original coefficient field.

See [P.M80563 272–298](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80563.lean#L272-L298) and [the reading edition](../../Edition/P/AdditionalResults/G/GeneralizedEigenspaceGradingOfDerivations.lean#L278-L304).

The short assembly v821038 in P.M03046 supplies w226204.
It assumes the general-type base-change theorem w456900, the rational-field exclusion w275580, and the tensor/base-change result w357598.
For a general-type finitely generated field $K/F$ with $`F`$ relatively algebraically closed in $K$, it takes the algebraic closure of $`F`$ as a new coefficient field.
The second part of w357598 supplies a compatible ambient field $`L`$ and an embedding $`j`$ of $K$.
The generation property of that embedding is passed to w974392, giving a lift of the specified derivation of $K$.
The first part of w357598 supplies linear independence over the new coefficient field of the images of the original independent family.
The original field-generation condition on ratios and the original matrix identity are passed unchanged to w443571.
For its remaining hypothesis, any simple transcendental generation over an intermediate field would contradict w252292.
That result uses general type of the original field, the generation property of the embedding and the two general-type inputs.
Hence w443571 applies and gives the scalar matrix over the original field.
The original assembly neither strengthens the conclusion to the vanishing of every derivation nor assumes that the common scalar term $\mu$ is in the coefficient field.

See [P.M03046 7–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M03046.lean#L7-L11) and [the reading edition](../../Edition/P/AdditionalResults/S/ScalarDerivationMatrixAssembly.lean#L12-L16).

## Why the determinant-ratio field leaves only an algebraic extension

The conclusion w781405 is the next input in the general-type determinant-ratio construction.
It is proved by v905798 in P.M15605 from the dual-derivation theorem, the independent-embedding theorem, the matrix rigidity just established, and the product-embedding structure of w224932.
The key is to show that every derivation of the ambient field over the coefficient field which annihilates the determinant-ratio field is identically zero.
P.M57244 develops the required chain rule and transfers the matrix rigidity statement from the original field to the common ambient field.

### Derivations along an embedding and the chain rule

Fix fields $\Omega,R,L$ and an $`\Omega`$-algebra embedding $j:R\to L$.
The structure w665140 is a condition on a map $d:R\to L$.
It asks for additivity, the product rule along $`j`$, and vanishing on the image of $`\Omega`$:

$$
d(ab)=j(a)d(b)+j(b)d(a).
$$

The map is not a derivation from $`R`$ to itself.
Its kernel is the intermediate field w595371 of $R/\Omega$.
For elements of the kernel, the product rule gives vanishing on their product, and additivity gives vanishing on their sum.
The coefficient condition puts $`\Omega`$ in the kernel.
For the inverse, first handle $a=0$, where the inverse is zero.
For nonzero $a$ in the kernel, apply the product rule to $aa^{-1}=1$.
The image of $1$ from the coefficient field has derivative zero.
The term involving $d(a)$ vanishes.
This leaves $j(a)d(a^{-1})=0$.
Since $j(a)\ne0$, the inverse also belongs to the kernel.
The source thereby constructs an intermediate field, not only a subspace of $`R`$.

See [P.M57244 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L8-L22) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L14-L28).

The theorem v784864 says that if $`\Omega`$ has characteristic zero and $a$ is algebraic over the kernel field, then $d(a)=0$.
First the kernel field has characteristic zero by the inclusion of $`\Omega`$.
The proof establishes the polynomial chain rule for every polynomial $p$ over the kernel:

$$
d(p(a))=j(p'(a))d(a).
$$

For a constant polynomial, the coefficient belongs to the kernel and the derivative of the polynomial is zero.
For a sum, additivity of $d$, polynomial differentiation and the embedding prove the identity.
In the monomial induction step, write the next monomial as the previous monomial multiplied by $X$.
Apply the product rule along $`j`$ to its evaluation at $a$.
The induction hypothesis handles the derivative of the previous monomial.
The polynomial product rule and the fact that $X'=1$ give the claimed identity.
Now apply it to the minimal polynomial of $a$ over the kernel.
Its evaluation vanishes, so the left side is $d(0)=0$.
Its derivative is nonzero at $a$ by irreducibility and separability in characteristic zero.
The embedding sends that nonzero derivative to a nonzero element of $`L`$.
The displayed identity therefore implies $d(a)=0$.

The result w732350 gives one important example of a map along an embedding.
For an $`\Omega`$-derivation $\delta:L\to L$, the function $a\mapsto\delta(j(a))$ satisfies w665140.
The additivity and product rule follow by applying the homomorphism identities for $`j`$ before the derivation identities for $\delta$.
The map kills the coefficients because $`j`$ respects the scalar map and $\delta$ is over $`\Omega`$.

See [P.M57244 23–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L23-L41) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L29-L47).

Assume $`\Omega`$ has characteristic zero and keep the $`\Omega`$-derivation $\delta:L\to L$. For a finite transcendence basis $y:\sigma\to R$ over $`\Omega`$, take dual $`\Omega`$-derivations $D_a:R\to R$ with

```math
D_a(y_b)=\begin{cases}1&a=b,\\0&a\ne b.\end{cases}
```

The theorem v113546 proves the formula

```math
\delta(j(f))=\sum_{a\in\sigma}\delta(j(y_a))\,j(D_a f).
```

The source proves this by studying the difference between the two sides as a map of $f$.
The difference is additive because $\delta\circ j$ and each $D_a$ are additive.
For a product $fg$, apply the Leibniz rule to each $D_a(fg)$ and the multiplicativity of $`j`$.
The sum of those terms splits into $j(f)$ times the sum for $g$ and $j(g)$ times the sum for $f$.
Subtracting from the Leibniz formula for $\delta(j(fg))$ gives the product rule along $`j`$ for the difference.
On coefficients every term vanishes.
Thus the difference is a map of the type w665140.
On $f=y_b$, duality makes all terms in the sum vanish except the term at $a=b$.
That term is exactly $\delta(j(y_b))$.
The kernel field of the difference therefore contains the whole subalgebra generated over $`\Omega`$ by the basis.
Every $f\in R$ is algebraic over this subalgebra by the transcendence-basis hypothesis.
It is consequently algebraic over the larger kernel field as well.
The preceding algebraicity argument v784864 annihilates the difference at $f$.
This proves the formula for arbitrary elements of the field, not only polynomials in the basis.

See [P.M57244 42–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L42-L58) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L48-L64).

### Descending a relation using independent products

The coefficient-descent lemma v467982 is about a family of embeddings $\iota_z:R\to L$ indexed by a finite type $I$.
It assumes the independent-product condition used in the compositum theorem:
for every linearly independent family $\omega:\kappa\to R$ over $`\Omega`$, the family

$$
J\longmapsto\prod_{z\in I}\iota_z(\omega_{J(z)})
$$

indexed by functions $J:I\to\kappa$ is linearly independent over $`\Omega`$ in $`L`$.
Let $N$ be another finite type with an embedding into $I$.
Take $v:N\to R$ and coefficients $B:N\to L$ satisfying

$$
\sum_{p\in N}B_p\iota_z(v_p)=0
\qquad(z\in I).
$$

For an arbitrary $`\Omega`$-linear functional $\ell:L\to\Omega$, the conclusion is the relation

$$
\sum_{p\in N}\ell(B_p)v_p=0
$$

in $`R`$, with the coefficients mapped to $`R`$.
There is no assertion that the functional is multiplicative, or that one may simply apply it to the original relation and pull $\iota_z(v_p)$ out.

Choose an independent subfamily $\omega$ of $v$ spanning the same subspace over $`\Omega`$.
The indexing type $`\kappa`$ embeds into $N$ by the chosen subfamily, and hence into $I$.
Call the resulting embedding $e:\kappa\hookrightarrow I$.
The index type $`\kappa`$ is finite because it embeds into the finite type $N$.
Write each $v_p$ in this basis:

$$
v_p=\sum_{s\in\kappa}c_{ps}\omega_s,\qquad c_{ps}\in\Omega.
$$

These coefficients are chosen by membership in the span.

The proof now shows that the square matrix with entries

$$
M_{sb}=\iota_{e(b)}(\omega_s)
$$

has nonzero determinant.
If $`\kappa`$ is empty, the determinant is one.
Otherwise choose a distinguished element $b_0\in\kappa$.
For each permutation $\pi$ of $`\kappa`$, extend the assignment $e(b)\mapsto\pi(b)$ to a function on $I$ by the constant value $b_0$ outside the image of $e$.
The extension is injective as a function of the permutation: evaluating at $e(b)$ recovers $\pi(b)$.
Assume the determinant is zero.
Expand it by permutations and multiply the zero determinant by the common product

$$
\prod_{z\notin e(\kappa)}\iota_z(\omega_{b_0}).
$$

The determinant expansion, with this extra product, is an $`\Omega`$-linear relation among the independent products indexed by the distinct extended assignments.
Its coefficients are the signs of the permutations, cast into $`\Omega`$.
The identity permutation has coefficient one.
Independence would force that coefficient to be zero.
This proves $\det M\ne0$.

See [P.M57244 59–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L59-L83) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L65-L89).

Substitute the basis expansions of $v_p$ into the original relation at $z=e(b)$.
Interchanging the finite sums gives

$$
\sum_s\left(\sum_p c_{ps}B_p\right)M_{sb}=0
\qquad(b\in\kappa),
$$

where scalars in $`\Omega`$ act on $`L`$.
This says the row vector with entries $\sum_p c_{ps}B_p$ multiplied by $`M`$ is zero.
Since the determinant of $`M`$ is nonzero, that row vector itself is zero.
Apply $\ell$ to each entry of the zero vector.
Linearity over $`\Omega`$ gives

$$
\sum_p c_{ps}\ell(B_p)=0
\qquad(s\in\kappa).
$$

Finally expand $\sum_p\ell(B_p)v_p$ using the same basis expansion and interchange the finite sums.
The coefficient of each $\omega_s$ is the last zero sum.
This proves the desired relation in $`R`$.
The proof has used independent products to solve the relations over $`L`$ first, and only then applied the linear functional to scalar coefficients.

See [P.M57244 84–93](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L84-L93) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L90-L99).

### Writing the ratio equations as linear relations in matrix entries

The next helpers organize the quotient rule.
For a family $\psi:\operatorname{Fin}r\to R$, two indices $i,i'$, and a pair $p=(p_1,p_2)$ of indices, define

```math
q_{ii',p}=
\begin{cases}\psi_{p_2}/\psi_{i'}&p_1=i,\\0&\text{otherwise}\end{cases}
-
\begin{cases}\psi_i\psi_{p_2}/\psi_{i'}^2&p_1=i',\\0&\text{otherwise}.\end{cases}
```

This is v407895.
The two contributions select rows $i$ and $`i'`$ of a matrix, respectively.
For any coefficients $B_{ab}\in L$, w169351 proves

$$
\sum_p B_{p_1p_2}j(q_{ii',p})
=\frac{\sum_l B_{il}j(\psi_l)}{j(\psi_{i'})}
-\frac{j(\psi_i)\sum_l B_{i'l}j(\psi_l)}{j(\psi_{i'})^2}.
$$

The proof rewrites the sum over index pairs as two successive finite sums.
The indicator at $p_1=i$ collapses the first row sum, and that at $p_1=i'$ collapses the second.
The embedding respects subtraction, products, powers and division.
Distributing the coefficients and moving the denominator outside the sum gives the displayed expression.
This identity itself is expressed using field division; the nonzero denominators required for the derivative manipulations will be checked in the applications.

A second sum identity w743629 will isolate the correction terms in the chain rule.
For a finite family $g_p\in R$, corrections $g'_{ap}\in R$ and coefficients $c_a\in R$, it states

```math
\sum_p B_p j\left(g_p-\sum_a g'_{ap}c_a\right)
=\sum_p B_p j(g_p)-\sum_a\left(\sum_p B_p j(g'_{ap})\right)j(c_a).
```

Expand the homomorphism across sums, differences and products.
Distribute multiplication over the sums and use associativity to regroup $`B_p(j(g'_{ap})j(c_a))`$ as $`(B_p j(g'_{ap}))j(c_a)`$.
The finite double sum can be interchanged, giving the stated result.
The next helper w075181 realizes a finite weighted sum of derivations as a derivation.
For weights $c_a\in R$ and a finite subset of indices $`S`$, there is an $`\Omega`$-derivation with value

$$
g\longmapsto\sum_{a\in S}c_aD_a(g).
$$

The source inducts on the finite set, taking the zero derivation for the empty set and adding $c_aD_a$ for each inserted index.
This uses the module structure on derivations with values in the field $`R`$.

See [P.M57244 96–112](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L96-L112) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L102-L118).

### Matrix rigidity in the common field forces constancy on every copy

The theorem v537254 of P.M57244 uses a family $\psi$ with all entries nonzero, a distinguished index $o$, and the family of embeddings with independent products above.
It assumes an embedding of the pair-index type $\operatorname{Fin}r\times\operatorname{Fin}r$ into $I$.
Take a finite transcendence basis of $R/\Omega$ of the form

$$
y_a=\psi_{u(a)}/\psi_{u'(a)}
$$

and its dual derivations $D_a$.
The input vec is precisely the scalar matrix rigidity statement over the original field:
any derivation of $R/\Omega$ acting on $\psi$ by an $`\Omega`$-matrix plus a common multiple of $\psi$ must have a scalar matrix.
Now consider an $`\Omega`$-derivation $\delta:L\to L$ with coefficients $B_{ij}\in L$ and $\mu_z\in L$ satisfying

$$
\delta(\iota_z(\psi_i))
=\sum_j B_{ij}\iota_z(\psi_j)+\mu_z\iota_z(\psi_i)
$$

for every $z$ and $i$.
The matrix is common to all embeddings, whereas the multiple $\mu_z$ may vary with $z$.
The conclusion is $\delta(\iota_z(a))=0$ for every $z$ and $a\in R$.
It is stronger than constancy of the individual ratio expressions, but it will be deduced from them using the chain rule.

First apply the quotient rule to $\iota_z(\psi_i)/\iota_z(\psi_{i'})$.
The denominator is nonzero since $\psi_{i'}\ne0$ and $\iota_z$ is injective.
Substituting the equations for the two derivatives makes the common term involving $\mu_z$ cancel.
Use w169351 to express the remaining terms as

$$
\delta(\iota_z(\psi_i/\psi_{i'}))
=\sum_p B_{p_1p_2}\iota_z(q_{ii',p}).
$$

Call this equation hw, as in the source.
The terms involving $B$ are now linear in its entries.

See [P.M57244 113–125](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L113-L125) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L119-L131).

Fix an arbitrary $`\Omega`$-linear functional $\ell:L\to\Omega$.
The proof constructs a derivation $\delta'$ of $R/\Omega$ using w075181 on the entire finite basis index set.
Its coefficient at $D_a$ is

$$
c_a=\sum_p\ell(B_{p_1p_2})q_{u(a),u'(a),p}\in R.
$$

In particular $\delta'$ is an actual derivation of $`R`$, with

$$
\delta'(g)=\sum_a c_a D_a(g).
$$

The goal is to show it acts on $\psi$ with matrix entries $\ell(B_{ij})$ and a common multiple.
This cannot be inferred by applying $\ell$ to the products in the ambient derivation equation.

For a fixed $i$ use the chain rule v113546 for the function $g=\psi_i/\psi_o$ at each $\iota_z$.
Replace the derivatives of both this function and the basis ratios by hw.
Using the finite sum identity w743629 gives a relation

$$
\sum_p B_{p_1p_2}\iota_z
\left(q_{io,p}-\sum_a q_{u(a),u'(a),p}D_a(\psi_i/\psi_o)\right)=0
$$

for every $z$.
The index type of the coefficients is the pair-index type, which embeds into $I$ by hypothesis.
Thus the coefficient-descent lemma v467982 applies.
It gives

$$
\sum_p\ell(B_{p_1p_2})
\left(q_{io,p}-\sum_a q_{u(a),u'(a),p}D_a(\psi_i/\psi_o)\right)=0
$$

in $`R`$.
Use w743629 again, now for the identity embedding of $`R`$.
The definition of $\delta'$ expresses the second part of this sum as $\delta'(\psi_i/\psi_o)$.
The first part is the quotient-rule matrix expression by w169351.
Consequently

$$
\delta'(\psi_i/\psi_o)
=\frac{\sum_j\ell(B_{ij})\psi_j}{\psi_o}
-\frac{\psi_i\sum_j\ell(B_{oj})\psi_j}{\psi_o^2}.
$$

All coefficients on this right side lie in the original field.

The proof differentiates $(\psi_i/\psi_o)\psi_o=\psi_i$ using $\delta'$.
Substitute the last formula and use $\psi_o\ne0$ to cancel denominators.
The result is

$$
\delta'(\psi_i)=\sum_j\ell(B_{ij})\psi_j+\mu'\psi_i,
\qquad
\mu'=\frac{\delta'(\psi_o)-\sum_j\ell(B_{oj})\psi_j}{\psi_o}.
$$

The expression $\mu'$ depends on the chosen row $o$ but not on $i$.
The matrix has entries in $`\Omega`$ because $\ell$ takes values in $`\Omega`$.
The original rigidity input vec therefore applies to $\delta'$.
It gives a scalar matrix, so there exists $c_\ell\in\Omega$ such that

```math
\ell(B_{ij})=\begin{cases}c_\ell&i=j,\\0&i\ne j.\end{cases}
```

This conclusion holds for every linear functional $\ell$, even though the value $c_\ell$ can depend on it.

See [P.M57244 126–144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L126-L144) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L132-L150).

To recover the matrix over $`L`$, compare each entry $B_{ij}$ with the candidate scalar matrix having diagonal entry $B_{oo}$.
Every $`\Omega`$-linear functional annihilates

```math
B_{ij}-\begin{cases}B_{oo}&i=j,\\0&i\ne j.\end{cases}
```

Indeed the two diagonal entries have the same value under the functional, while off-diagonal entries have value zero.
The algebraic dual separates elements of the $`\Omega`$-vector space $`L`$.
Therefore the difference itself is zero, for all entries.
The original matrix over $`L`$ is scalar with coefficient $\beta=B_{oo}$.

Return to the chain rule for $\delta(\iota_z(a))$ along the basis ratios.
For each basis ratio $y_s$, hw and w169351 write its derivative as the difference of the two quotient terms coming from the matrix $B$.
After replacing $B$ by the scalar matrix, these are

$$
\frac{\beta\iota_z(\psi_{u(s)})}{\iota_z(\psi_{u'(s)})}
\quad\text{and}\quad
\frac{\iota_z(\psi_{u(s)})\beta\iota_z(\psi_{u'(s)})}
{\iota_z(\psi_{u'(s)})^2}.
$$

They coincide because the denominator is nonzero.
Thus $\delta(\iota_z(y_s))=0$ for every basis index.
Every term in the chain rule for $\delta(\iota_z(a))$ is zero.
This proves the required vanishing on the whole image of each embedding.

See [P.M57244 145–155](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L145-L155) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L151-L161).

### The derivative of the compatible matrix factorization

The final local identity v957874 produces the common-matrix equation from the compatible factorization given by the determinant-ratio theorem.
Suppose an invertible square matrix $A$ over $`L`$, vectors $x,\nu$, and a nonzero scalar $c$ satisfy

$$
x=cA\nu,\qquad \delta(\nu_j)=0\text{ for every }j.
$$

Here invertibility is supplied by the hypothesis $\det A\ne0$.
Write $\delta A$ for the matrix obtained by applying $\delta$ to each entry.
The result states

$$
\delta(x_i)=\sum_j((\delta A)A^{-1})_{ij}x_j+
\frac{\delta c}{c}x_i.
$$

First multiply $x=cA\nu$ by $(\delta A)A^{-1}$.
The nonsingular inverse identity gives

$$
((\delta A)A^{-1})x=c(\delta A)\nu.
$$

The $i$-th component is the matrix sum on the right of the claimed equation.
The original factorization also gives $x_i=c\sum_b A_{ib}\nu_b$.
Differentiating the sum and using $\delta(\nu_b)=0$ leaves $\sum_b\delta(A_{ib})\nu_b$.
Differentiating the product with $c$ yields

$$
\delta c\sum_b A_{ib}\nu_b+c\sum_b\delta(A_{ib})\nu_b.
$$

Replace the second sum using the inverse-matrix identity and the first using the original factorization.
Since $c\ne0$, the factor $\delta c/c$ is legitimate.
The displayed formula follows.
The matrix part depends on $A$ alone, not on the particular scalar or vector attached to a copy of the original field.

The final helper w580646 chooses a transcendence basis from a field-generating set $`S`$.
The equality $\Omega(S)=R$ gives algebraicity of $`R`$ over the adjoined field.
Equivalently the set adjoins a subalgebra over which $`R`$ is algebraic.
The standard existence result for a transcendence basis inside an algebraically generating set then supplies a subset $t\subseteq S$ whose subtype inclusion is a transcendence basis.
The proof will use this helper twice: first on the ratios of the original family and then on a finite generating set of the ambient field.

See [P.M57244 156–171](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M57244.lean#L156-L171) and [the reading edition](../../Edition/P/AdditionalResults/D/DerivationKernelsAndConstancy.lean#L162-L177).

### The eventual algebraicity theorem

The assembly v905798 in P.M15605 proves w781405.
Use the characteristic-zero setup of w189009 in P.M69038, including finite generation of $R/\Omega$ and relative algebraic closedness of $`\Omega`$ in $`R`$.
The family $\psi:\operatorname{Fin}r\to R$ satisfies w450223:
$r>0$, linear independence over $`\Omega`$, and generation of $`R`$ over $`\Omega`$ by all ratios $\psi_i/\psi_j$.
Assume $R/\Omega$ is of general type.
For the number $s$ of blocks the theorem chooses the explicit threshold

$$
s_0=r+4.
$$

For every $s\ge s_0$, let $`L`$ carry the family $\iota$ indexed by $\operatorname{Fin}s\times\operatorname{Fin}r$ satisfying the compositum hypothesis v499093.
The target is algebraicity of $`L`$ over the field adjoined over $`\Omega`$ by the elements of $\Phi(k,\psi,\iota)$.
The source does not claim $L=\Phi(k,\psi,\iota)$.

Characteristic zero passes from $`k`$ to $`\Omega`$.
The independent-compositum theorem w896348 gives finite generation of $L/\Omega$ and the independent-product condition for the family of embeddings.
Since $r>0$ and $s\ge r+4$, the index set has sufficient cardinality for an embedding of $\operatorname{Option}(\operatorname{Fin}r)$.
The original code constructs such an embedding by comparing cardinalities.
The previously established determinant-ratio theorem w224932 is applied to this embedding and the family $\psi$.
It supplies a matrix $A$ with nonzero determinant and, for every index $z$, a scalar $c_z$ and a vector $\nu_z$ such that

$$
\iota_z\circ\psi=c_z A\nu_z
$$

in vector notation.
Every coordinate of $\nu_z$ belongs to $\Phi(k,\psi,\iota)$.
These are the determinant-ratio factorization outputs used here, not additional assumptions on the derivation.

See [P.M15605 8–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15605.lean#L8-L19) and [the reading edition](../../Edition/P/AdditionalResults/D/DomainAutomorphismAssembly.lean#L13-L24).

Choose a transcendence basis inside the set of all ratios $\psi_i/\psi_j$ by w580646.
This set is finite because the pair-index type is finite.
The chosen subset $t$ is therefore finite.
For each basis element choose indices $u(a),u'(a)$ witnessing its expression as a ratio.
The subtype inclusion of $t$ is identified pointwise with this chosen family of ratios.
The dual-derivation theorem w846000 gives the corresponding family $D_a$ on $`R`$.
The duality property transfers to the ratio family using the pointwise equality.
Linear independence of $\psi$ ensures every $`\psi_i`$ is nonzero.

Now take any $`\Omega`$-derivation $\delta:L\to L$ that annihilates every member of $\Phi(k,\psi,\iota)$.
The coordinates of every $\nu_z$ are killed by $\delta$ by their membership in that field.
Each $c_z$ is nonzero: if it were zero, the factorization at any coordinate would imply $\iota_z(\psi_i)=0$, contrary to injectivity and nonvanishing of $`\psi_i`$.
The source chooses the index of $\operatorname{Fin}r$ supplied by positivity of $r$ for this contradiction.
The matrix derivative formula v957874 applies to each factorization.
It gives the common matrix $(\delta A)A^{-1}$, together with a scalar term $\delta(c_z)/c_z$ depending on $z$.
The pair-index embedding into $\operatorname{Fin}s\times\operatorname{Fin}r$ is obtained from the inclusion $\operatorname{Fin}r\hookrightarrow\operatorname{Fin}s$ and the identity on the second factor.
That inclusion is available from the threshold on $s$.
Apply the vanishing theorem v537254 of P.M57244 to these data.
Its scalar rigidity input is w226204 over $`\Omega`$ and $`R`$, using their general-type, relative algebraic closedness, independence and ratio-generation hypotheses.
The vanishing theorem yields

$$
\delta(\iota_z(a))=0
\quad\text{for all }z\text{ and }a\in R.
$$

The kernel of $\delta$ along the identity embedding of $`L`$ is an intermediate field over $`\Omega`$ by w732350 and w595371.
It contains every field range of $\iota_z$.
Their supremum is the top field by v499093.
Thus the kernel is all of $`L`$, which proves the key assertion that any such derivation $\delta$ is identically zero.

See [P.M15605 20–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15605.lean#L20-L35) and [the reading edition](../../Edition/P/AdditionalResults/D/DomainAutomorphismAssembly.lean#L25-L40).

The last step converts this vanishing assertion into algebraicity.
Let

$$
E=\Omega(\Phi(k,\psi,\iota))\subseteq L.
$$

The characteristic of $`E`$ is zero.
The finite generation of $L/\Omega$ obtained earlier gives a finite set $`S`$ generating $`L`$ over $`\Omega`$.
The same set generates $`L`$ over the larger coefficient field $`E`$:
the intermediate field adjoined over $`E`$ by $`S`$, after restriction of scalars to $`\Omega`$, contains the field generated over $`\Omega`$ by $`S`$.
The latter is all of $`L`$.
Therefore $L/E$ is finitely generated.
Use w580646 to choose a transcendence basis of $L/E$ from $`S`$.
This basis is finite, being a subset of the finite set of generators.

If the basis had an index $a$, the dual-derivation theorem over $`E`$ would give a derivation $D'_a$ of $L/E$ taking the corresponding basis element to one.
Restrict scalars of that derivation to $`\Omega`$.
It annihilates every element of $\Phi$ because $\Phi$ is contained in the adjoined field $`E`$, whose elements are constants for an $`E`$-derivation.
The key assertion just proved applies to this restricted derivation.
Its value at the chosen basis element is zero.
This contradicts the diagonal duality equation asserting that its value is one.
Hence the basis index type is empty.
The transcendence-basis criterion for algebraicity now gives that $L/E$ is algebraic.
This finishes w781405 with its precise threshold and coefficient field.
The original assembly P.M30292 uses the rational-function exclusion at line 110, the matrix rigidity at line 111 and this eventual algebraicity conclusion at line 112.
They enter the subsequent determinant-ratio construction through the stated interfaces; no converse to the algebraicity result is used.

See [P.M15605 36–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M15605.lean#L36-L48) and [the reading edition](../../Edition/P/AdditionalResults/D/DomainAutomorphismAssembly.lean#L41-L53).

---

Previous · [Determinant ratios and graded spans](DeterminantRatios.md)

Next · [Order of vanishing and the box estimate](OrderOfVanishing.md)
