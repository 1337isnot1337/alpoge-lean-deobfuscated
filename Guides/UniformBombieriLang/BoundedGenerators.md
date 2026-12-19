# Generators of bounded degree

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Bounded coefficients for the generators of a general-type subfield

The output of [P.M89462 12–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M89462.lean#L12-L32) (original `w352420`, reading `subfield_param_main`) is the predicate `BoundedSubfieldGenerators` in P.M16746 44–46. For a generic tuple $\xi$ of the parameter fibre, let $W$ be a general-type intermediate field contained in $K(\xi)$. The conclusion represents $W$ by at most $N+1$ ratios of evaluations of polynomials over $`K`$, with a common denominator nonzero at $\xi$. It bounds not only the degrees of those polynomials but the algebraic descriptions of their coefficients over the original parameters $\kappa$.

The proof first applies [P.M87057 74–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L74-L90) (original `v040221`) to replace the ambient field by $K(\xi)$. The same evaluations, regarded in this smaller field, have exactly the original vanishing relations. The restriction of $W$ is isomorphic to $W$ over $`K`$, so the base-change input transfers its general-type property. The resulting generators lift back along the inclusion into the original ambient field. The remainder of the assembly therefore works with $K(\xi)=L$.

The parameterization lemma P.M87057 178–241 (original `v537254`) supplies finite sets of monomials $V,\tau$, a number $d\le N$, and a coefficient tuple $p_0$. The ratios represented by $p_0$ generate $W$. For any coefficient tuple $p$ in the same bounded polynomial-equivalence class as $p_0$ with $\kappa$ fixed, the lemma supplies a nonzero common denominator, a nonzero defining relation with the distinguished-variable degree bound, and independent coordinates indexed by `some`. The assembly uses the budgets

$$
b=\operatorname{ackIterate}(7,12,s),\qquad
u=U(27,b),\qquad
B=\operatorname{ackIterate}(7,100^4,s).
$$

The combined parameter count and both monomial degree bounds are at most $`b`$. In lines 21–24 the source uses the indexed `Control` arithmetic to show $b\le B$, $C(u)\le B$, and $2\le B$, where $C$ is the bounding function supplied by the minimal-prime input (P.M16746, original `w681509`). No monotonicity of $C$ is needed.

In lines 25–29, choose a minimal prime $q$ of the vanishing ideal of the bounded equivalence class in the coefficient variables such that $p_0$ lies in its zero locus. This zero locus is irreducible by P.M87057 67–72. The minimal-prime input gives another tuple $p$ in the class, with $q\subseteq I(p)$, and with every coordinate of $p$ satisfying [`BoundedAlgebraicOver`](../../Edition/P/UniformPoints/E/EffectivePointBoundStatements.lean#L27-L28) at $C(u)$. Thus $p$ and $p_0$ both lie in the chosen irreducible zero locus. The admissibility and defining-relation lemmas verify the hypotheses of `ConstancyOfGeneralTypeSubfields` on this locus. The ratios for $p$ still generate $W$. Thus the replacement bounds the coefficients while preserving the subfield itself.

Finally [P.M87057 40–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L40-L65) converts the coefficient arrays into actual polynomials. For an array $`c`$ indexed by $V$, the polynomial is

$$
A_c(X)=\sum_{\alpha\in V}c_\alpha X^\alpha.
$$

Its evaluation is exactly the linear combination of the monomial values at $\xi$ used in the ratio presentation. Its total degree is at most the monomial degree bound, and its coefficients are the given entries on $V$ and zero outside $V$. The lemma `fin` uses an embedding $\operatorname{Option}(\operatorname{Fin}d)\hookrightarrow\operatorname{Fin}(N+1)$ and a surjective inverse function to repeat numerator indices if necessary, without changing the range of the ratios. The denominator index remains `none` in the outer option. This preserves its nonvanishing.

In P.M89462 30–32 the coefficient predicate is instantiated at $B$. For zero coefficients the source uses the polynomial $X_{\mathrm{none}}$, which takes the value zero at zero and one at one. For the other coefficients the proof enlarges their supplied algebraic bound from $C(u)$ to $B$. Hence all coefficients, including those absent from the support, satisfy the required predicate. The field equality from the irreducible family is composed with the equality from `fin` to finish the assembly. See the [reading assembly](../../Edition/P/UniformPoints/S/SubfieldParametrizationAssembly.lean#L18-L38) and [coefficient conversion and field restriction](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L46-L96).


## How coefficient replacement bounds the relation degree from below

The parameterization step cited above is [P.M87057 178–241](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L178-L241), original `v537254`, reading [`exists_bounded_parametrization_of_general_type`](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L184-L247). The argument requires an algebraically closed field $`K`$ over $\overline{\mathbb Q}$, a compatible extension $L/K$, a tuple $\xi$ generic for the fibre at $\kappa$ in the sense of the full polynomial-vanishing equivalence over $`K`$, and $K(\xi)=L$. The size hypothesis is $|\iota|+N\le g$, and the number $d$ of independent ratios is at most $`N`$. The earlier bounded-rational-basis and minimal-relation inputs give ratios generating the general-type subfield and bounded defining relations for algebraically dependent tuples with an independent subtuple.

### From finite rational fibres to the bound on a principal relation

The minimal-relation input of the coefficient parameterization controls
the distinguished-variable degree and the total degree separately.
The auxiliary proof in P.M13486 first identifies a prime relation
with a minimal polynomial over a fraction field, then bounds field
degrees using isolated points of rational-map fibres.
The numerical bound on isolated points is an input of lines 50–51;
finiteness of a single fibre does not imply this uniform bound.

**Prime relations and minimal polynomials.**
In [P.M13486 7–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L7-L31), take an algebraically independent
tuple $v:\tau\to L$ over $k$, with $\tau$ finite, and $a\in L$.
Write $A=k[X_i:i\in\tau]$ and $E=k(v)$.
The equivalence `optionEquivLeft` views a polynomial $G$
on the option indices as a univariate polynomial $G^*(Y)$ over $A$,
with $`Y`$ corresponding to `none`.
The evaluation identity `opt` is

```math
G(a,v)=G^*(Y)\big|_{X_i=v_i,\;Y=a}.
```

Polynomial induction treats constants, addition, and multiplication
by a variable, distinguishing the two option cases.
Algebraic independence makes the coefficient evaluation $A\to E$
injective; every element of $`E`$ is a quotient of two evaluations
of polynomials in $A$. This supplies the fraction-ring structure.
The algebra map into $`E`$ followed by its inclusion into $L$
is evaluation at $`v`$. Consequently mapping $G^*$ to $E[Y]$
and evaluating at $`a`$ agrees with evaluating $G$ at $(a,v)$.

Suppose $R$ is prime in the combined polynomial ring and
$R(a,v)=0$. The polynomial $`R^*`$ is irreducible in $`A[Y]`$.
If it had degree zero in $`Y`$, its constant coefficient
would vanish at $`v`$, so independence would make that coefficient
zero, contrary to irreducibility.
The primitive-polynomial criterion gives primitivity of $`R^*`$.
The fraction-field irreducibility criterion then gives
irreducibility of its image $`\widetilde R\in E[Y]`$.
As $\widetilde R(a)=0$, its monic normalization is

$$
m_{a,E}=\operatorname{lc}(\widetilde R)^{-1}\widetilde R.
$$

Multiplication by this nonzero scalar preserves the degree.
The injective coefficient map preserves degree, and the option
equivalence identifies the degree in $`Y`$ with $\deg_{\mathrm{none}}R$.
For a polynomial $G$ with $G(a,v)=0$, the minimal polynomial
divides the image of $G^*$ in $E[Y]$.
The normalization identity yields divisibility by $\widetilde R$.
Primitivity descends this divisibility to $`A[Y]`$, and the
option equivalence transports it back to $R\mid G$.
These are the two conclusions of `v780494`.
Since $R$ vanishes itself, the divisibility assertion implies
that the full kernel is generated by $R$.
The proof does not start by assuming that the full kernel is principal.

**Transferring a relation between rational tuples.**
In [P.M13486 32–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L32-L48), take $\xi:\iota\to L$
and $x:\iota\to M$ with $I_k(\xi)\subseteq I_k(x)$.
For finite $\tau$ let $p_i,q_i\in k[X_\iota]$ satisfy
$q_i(x)\ne0$ for all $i\in\tau$.
The kernel inclusion implies $q_i(\xi)\ne0$.
Write $r_i(t)=p_i(t)/q_i(t)$ for $t=\xi,x$.
The induction in `w029846` chooses $H,S\in k[X_\iota]$
for each polynomial $G$ in the ratio variables such that

$$
S(x)\ne0,\qquad H(t)=S(t)G(r(t))\quad(t=\xi,x).
$$

The pair is chosen simultaneously for both tuples.
For a constant $`c`$ choose $(H,S)=(c,1)$.
For the sum of two polynomials represented by $(H,S)$
and $(H',S')$, use

```math
(HS'+H'S,\;SS').
```

For multiplication by $X_i$ use $(Hp_i,Sq_i)$.
The denominators remain nonzero at $x$.
The addition identities follow by distribution;
the multiplication identities use nonvanishing at both tuples.
If $G(r(\xi))=0$, then $H(\xi)=0$, and kernel inclusion
gives $H(x)=0$. The identity at $x$ and $S(x)\ne0$
give $G(r(x))=0$.
This relation transfer does not require a field embedding between
the fields generated by the two tuples.

**Finiteness of the rational fibre.**
In [P.M13486 49–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L49-L68), take $k$ algebraically
closed, finite $\iota$, and a system $T\subseteq k[X_\iota]$.
The full generic-point condition is

$$
P(\xi)=0\quad\Longleftrightarrow\quad
P(t)=0\text{ for every }t\in V_k(T).
$$

Assume $L$ is algebraic over the $k$-subalgebra generated by
$r_i(\xi)$, and take an algebraically independent tuple
$y:\tau\to M$ over $k$.
The fibre of `w308860` consists of the tuples $x$ satisfying

$$
A(x)=0\ (A\in T),\qquad
p_i(x)=y_iq_i(x),\qquad q_i(x)\ne0\ (i\in\tau).
$$

For each $j\in\iota$ choose a nonzero option-variable polynomial
$G_j$ with

$$
G_j(\xi_j,r(\xi))=0.
$$

If there were no such relation, the option tuple would be
algebraically independent. The option independence criterion
would make $\xi_j$ transcendental over the algebra generated
by the ratios, contrary to the assumed algebraicity of $L$.
Apply the option equivalence to $G_j$ and map its coefficients
by evaluation at $y$, obtaining $g_j(Y)\in M[Y]$.
It is nonzero: the option equivalence is injective, as is
the coefficient evaluation by independence of $y$.

At a point $x$ of the fibre the prime evaluation kernel
contains the ideal generated by $`T`$, hence its radical.
By genericity and the Nullstellensatz over $k$,
every polynomial vanishing at $\xi$ is in that radical.
This proves $I_k(\xi)\subseteq I_k(x)$ even though $x$
takes values in the extension field $M$.
Apply the relation-transfer lemma with the option tuple
whose distinguished numerator is $X_j$ and denominator is $1$;
the other numerators and denominators are $p_i,q_i$.
The fibre equations and nonvanishing give

$$
G_j(x_j,r(x))=G_j(x_j,y)=g_j(x_j)=0.
$$

Consequently every point of the fibre lies in the product
of the finite root sets of the nonzero univariate polynomials
$g_j$, over the finite coordinate set $\iota$.
The fibre is finite. No numerical uniform count is yet obtained.

**Separating a point of a finite set.**
In [P.M13486 70–78](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L70-L78), let $Y\subseteq M^\iota$
be finite and $x$ be any point.
For $y=x$ choose the constant polynomial $1$.
For $y\ne x$ choose $`j`$ with $x_j\ne y_j$, and use $X_j-y_j$.
The polynomial selected for each $y$ is nonzero at $x$,
and for $y\ne x$ it vanishes at $y$.
Taking their product produces a polynomial $l$ satisfying

$$
l(x)\ne0,\qquad
y\in Y,\ l(y)\ne0\ \Longrightarrow\ y=x.
$$

This is `w454632`. There is no degree restriction on $l$.
Given a degree bound on the equations, the isolated-point input bounds
the number of isolated points. The separating polynomial can have any degree.

**Counting the embeddings of a finite extension.**
In [P.M13486 80–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L80-L107), take a tower
$k\to E\to L$ of characteristic zero with $k$ algebraically closed, $[L:E]<\infty$
and $E(\xi)=L$. Let $u_i\in E$ be algebraically independent
over $k$ with images in $L$ equal to $p_i(\xi)/q_i(\xi)$,
and all $q_i(\xi)\ne0$.
Keep both index sets finite and retain the full generic-point equivalence
for $\xi$ and $`T`$ above. Also retain algebraicity over the algebra generated
by the ratios.
Assume $p_i,q_i$ and the equations in $`T`$ all have degree
at most $`c`$.
The input `iso` bounds by $B$ the number of points of
any such degree-$`c`$ zero locus over an algebraically closed
field of characteristic zero that admit a separating polynomial
in the full zero locus. The conclusion of `w361913`
is $[L:E]\le B$.

Choose an algebraic closure $\Omega$ of $`E`$.
The images $y_i$ of the $u_i$ there remain independent.
Consider over $\Omega$ the equations

```math
T'=\operatorname{map}_{k\to\Omega}(T)
\cup\{\,p_i^\Omega-y_iq_i^\Omega:i\in\tau\,\}.
```

The support of a polynomial cannot grow under coefficient
mapping. Multiplication by a scalar cannot increase degree,
and the degree of a difference is bounded by the maximum
of the two degrees.
Thus each equation of $T'$ has degree at most $`c`$.
The part $`Y`$ of its zero locus with all denominators nonzero
is finite by `w308860`.

Every $`E`$-embedding $\phi:L\to\Omega$ gives a tuple
$x=\phi\circ\xi$ in $`Y`$.
For the original equations use genericity to obtain
$A(\xi)=0$ for $A\in T$, and apply $\phi$.
The added equations follow from the ratio identities:

$$
\phi(p_i(\xi))=y_i\phi(q_i(\xi)).
$$

Here $\phi$ fixes $`E`$, and injectivity preserves nonvanishing
of $q_i(\xi)$. Different embeddings give different tuples,
since agreement on the tuple and on $`E`$ implies agreement
on the whole field generated by them.

For $x=\phi\circ\xi$, choose a separating polynomial $l$
for the finite set $`Y`$. To isolate $x$ in the full zero locus
of $T'$ the proof multiplies by the denominator product:

$$
f=\left(\prod_i q_i^\Omega\right)l.
$$

The value $f(x)$ is nonzero. At any $z\in V_\Omega(T')$,
nonvanishing of $f(z)$ implies that all denominators are nonzero,
so $z\in Y$, and then $l(z)\ne0$ forces $z=x$.
This does not insert an additional equation into $T'$,
so the degree bound on its equations remains $`c`$.
The map $\phi\mapsto\phi\circ\xi$ injects the embeddings
into the isolated points counted by `iso`.
In characteristic zero finite extensions are separable, hence

$$
[L:E]=|\operatorname{Hom}_E(L,\Omega)|\le B.
$$

**A minimal-polynomial bound for any bounded basis.**
In [P.M13486 109–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L109-L119), assume $k(\xi)=L$.
Take a finite transcendence basis $`v`$ of $L/k$ given by ratios
at $\xi$, with numerators and denominators of degree at most
$`c`$ and nonzero denominator values.
For $E=k(v)$, $L/E$ is algebraic by the basis property.
The finite family $\xi$ generates $L$ over $`E`$, so $L/E$
is finite. The elements of the basis, regarded as a tuple in
$`E`$, remain independent over $k$ and map to the required ratios.
The previous lemma gives $[L:E]\le B$.
For any $a\in L$, the usual degree bound on its minimal
polynomial gives

$$
\deg m_{a,E}\le[L:E]\le B.
$$

This is `v957260`. The basis can include ratios, not only
coordinates of the original tuple.

**Bounding each variable degree of the same relation.**
The theorem [P.M13486 120–152](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M13486.lean#L120-L152) takes a
dependent tuple $w:\operatorname{Option}(\sigma)\to L$
whose `some` coordinates are independent.
Keep the algebraically closed base of characteristic zero, the generic-point
equivalence for $\xi$, the hypothesis $L=k(\xi)$ and the finite index sets.
Each entry is a ratio at $\xi$ of two polynomials of degree at most $`c`$, with
denominator nonzero at $\xi$ and $c\ge1$.
The evaluation kernel is a nonzero prime ideal.
The prime-element existence theorem used at line 124 gives
a prime polynomial $R$ belonging to that ideal.
Apply `v780494` with $a=w_{\mathrm{none}}$ and
$v=w\circ\mathrm{some}$ to obtain

```math
I_k(w)=(R),\qquad
\deg_{\mathrm{none}}R
=\deg m_{w_{\mathrm{none}},\,k(w\circ\mathrm{some})}.
```

The remaining task is to bound total degree, not just the
degree in the distinguished variable.

Fix any index $o$ of the option set.
If $\deg_o R=0$, its bound by $B$ is immediate.
If $\deg_o R>0$, the family $(w_j)_{j\ne o}$ is independent.
Indeed, a nonzero relation on this family would rename to
a nonzero relation $G$ on the entire tuple with $o$ absent
from its variables. The principal-kernel assertion gives
$G=RQ$ with $Q\ne0$.
Individual variable degrees add for a nonzero product, yielding

$$
0=\deg_oG=\deg_oR+\deg_oQ>0,
$$

which is impossible.

Extend the independent family of other coordinates to a
transcendence basis $S$ inside its union with $\xi$;
that union is algebraically generating because $\xi$ generates $L$.
The source chooses $S$ as a finite set containing the other
coordinates and contained in the union.
For each basis entry from $w$, use its given ratio representation;
for each entry $\xi_j$, use $X_j/1$, of degree at most $`c`$
by the assumption $1\le c$.

There is an injection from the old option-variable set
to $\operatorname{Option}(S)$ sending $o$ to `none`
and every other $`j`$ to its value $w_j$ in the `some` part.
The latter assignment is injective by independence.
The extended tuple with distinguished entry $w_o$ and remaining
entries $S$ restricts along this injection to the old tuple.
Rename $R$ along the injection. Primality is preserved by
the prime-renaming criterion, and the evaluation identity
for renaming shows that the renamed polynomial vanishes on
the extended tuple. Injectivity preserves the individual
degree, so its degree in `none` equals $\deg_oR$.
Apply `v780494` with $S$ and $w_o$.
The result, followed by `v957260`, gives

$$
\deg_oR=\deg m_{w_o,k(S)}\le B.
$$

This bounds the variable degree of the original $R$ itself;
no different relation is chosen for the different indices.

Finally $|\sigma|\le\operatorname{trdeg}_kL\le|\iota|$,
by independence of the original subtuple and generation by $\xi$.
Each monomial in the support of $R$ has exponent at most
$\deg_oR$ in the variable indexed by $o$.
Summing the individual bounds over the option indices gives

$$
\deg R\le (|\sigma|+1)B\le (|\iota|+1)B.
$$

This is the total-degree bound of `v044035`, alongside the
kernel and distinguished-degree equalities.
The factor counting variables is distinct from the numerical
isolated-point input $B$.

The [application to a shared denominator](../../Edition/P/UniformPoints/I/IsomorphismDrivenDegreeBound.lean#L12-L21)
in P.M12507 6–15 uses $`N`$ variables and the degree bound $c+1$. With
$B=(c+2)^N$ the resulting total-degree bound is $D=(N+1)(c+2)^N$.
If the common denominator vanishes at $\xi$, all the ratios are zero
by Lean's convention for division by zero. The proof then represents
each value by $0/1$ to meet the nonvanishing hypothesis.

See the [reading prime relation and transfer proof](../../Edition/P/UniformPoints/R/RationalFunctionFiberFiniteness.lean#L13-L54),
[finite fibre and separation](../../Edition/P/UniformPoints/R/RationalFunctionFiberFiniteness.lean#L55-L84),
[embedding count and minimal-polynomial bound](../../Edition/P/UniformPoints/R/RationalFunctionFiberFiniteness.lean#L86-L125),
and [principal-relation bound](../../Edition/P/UniformPoints/R/RationalFunctionFiberFiniteness.lean#L126-L158).

### Applying the bounded-relation input to coefficient replacement

**Adjoining the same generic coordinates (lines 124–147).** First, specializing the parameter variables of the equations $`T`$ at $\kappa$ gives polynomials in the fibre coordinates with total degree at most the original bound (original `v036057`). Write $\sim_h$ for agreement on vanishing of every polynomial over $\overline{\mathbb Q}$ satisfying `productCoeff h`. Under its variable-count and size hypotheses, [`equiv_append_generic_point`](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L144-L153) (original `w124429`) proves

$$
(\kappa,p)\sim_{U(9,g)}(\kappa,p')
\quad\Longrightarrow\quad
(\kappa,p,\xi)\sim_g(\kappa,p',\xi).
$$

In one direction the equivalence-extension input gives a tuple $x$ over $`K`$ for the second parameter array, such that the joint arrays with $\xi$ and $x$ agree at size $`g`$. The renamed equations of $`T`$ vanish at $(\kappa,\xi)$ by genericity and therefore vanish at $(\kappa,x)$. For a size-$`g`$ polynomial vanishing at $(\kappa,p',\xi)$, first specialize its parameter and coefficient variables at $(\kappa,p')$. Genericity over $`K`$ says that this specialized polynomial vanishes at every point of the fibre, in particular at $x$. The equivalence on the joint arrays transfers that relation back to $(\kappa,p,\xi)$. Exchange $p,p'$ for the converse. This step does not assert that the two full relation ideals are equal.

**Clearing denominators within the size bound (lines 150–176).** For a coefficient array $p$, define $a_o(p,\xi)=\sum_{\ell\in V}p_{o,\ell}\xi^\ell$. The denominator is $a_{\mathrm{none}}$ and the ratios are $w_i=a_{\mathrm{some}(i)}/a_{\mathrm{none}}$. In the application $\sigma=\operatorname{Option}(\operatorname{Fin}(d))$. The outer `none` labels the common denominator. The numerator for the distinguished ratio is indexed by `some(none)`. Let $R_p$ be the polynomial with coefficients given by the second block of $p$ and monomial index set $\tau$. Suppose both monomial degree bounds are at most $`D`$, and the total variable and auxiliary index counts satisfy the inequality at line 151. The polynomial-representation lemmas of P.M87057 20–34 give a representation of each $a_o$ at size $U(4,g)$ and of the expression

$$
H(p,\xi)=\sum_{\gamma\in\tau}p_\gamma
\left(\prod_i a_{\mathrm{some}(i)}^{\gamma_i}\right)
a_{\mathrm{none}}^{D-\sum_i\gamma_i}
$$

at size $U(9,g)$. The exponent in the last factor is nonnegative by the monomial degree bound. If $a_{\mathrm{none}}\ne0$, this is exactly $a_{\mathrm{none}}^D R_p(w)$. Therefore, by applying the preceding joint-array lemma at size $U(9,g)$, agreement of the parameter arrays at size $U(18,g)$ transfers nonvanishing of the denominator and vanishing of the relation. It also transfers nonvanishing of $R_p$. If every new coefficient in $\tau$ were zero, the corresponding coordinate-polynomial tests would force every old coefficient to be zero. This is the three-part conclusion of `v159054` (reading [`transfer_ratio_relation`](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L156-L182)).

**Detecting independence by the distinguished-variable degree (lines 91–120).** If a dependent tuple has principal evaluation kernel generated by $R$, then $R\ne0$ and $R$ vanishes at the tuple (`nz`). If the coordinates indexed by `some` are independent, the degree of $R$ in the distinguished coordinate `none` is positive (`v585129`). Otherwise the polynomial could be renamed from the independent coordinates alone. Conversely, [`independent_and_degree_ge_of_relation_bounds`](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L105-L126) (original `v777704`) assumes that the whole tuple is dependent and every nonzero vanishing polynomial of degree at most $`D`$ has distinguished-variable degree at least a positive integer $e$. Its additional input provides a principal relation of total degree at most $`D`$ for each dependent reindexing $w\circ f$ whose `some` coordinates are independent, where $f:\operatorname{Option}(\operatorname{Fin}(m))\to\operatorname{Option}(\operatorname{Fin}(d))$ is arbitrary, with the distinguished-variable degree equal to the source's minimal-relation degree. To prove independence of the original `some` coordinates, induct on the length of an injectively chosen subfamily. At the first dependent subfamily the input supplies a relation. Rename its variables injectively into the original `some` indices. This relation is nonzero, vanishes, and has degree at most $`D`$, but has distinguished-variable degree zero. This contradicts $e>0$. Finally apply the input to the whole tuple to bound its minimal-relation degree below by $e$.

**Putting the bounds together (lines 185–241).** For the original rational generators the source takes

$$
c=(g+2)^{2^{N+16}},\qquad D=(N+1)(c+2)^N.
$$

The monomial sets for the numerators and denominator lie in the degree-$`c`$ box $V$, and a principal relation $R$ has total degree at most $`D`$. The proof bounds $c,D$ and the cardinalities of the monomial boxes by $y=\operatorname{ackIterate}(7,9,g)$ using the indexed growth estimates. The larger budget $G=\operatorname{ackIterate}(7,12,g)$ accommodates the coefficient arrays and an additional relation support of cardinality at most $y$. The original coefficient array $p_0$ consists of the ratio-polynomial coefficients in $V$ and the coefficients in $\operatorname{supp}R$. It realizes exactly the original ratios and the relation $R$.

The transfer lemma now uses $G$ as its budget and $y$ as its clearing exponent (line 209). The cutoff for the test relations $Q$ remains $`D`$.

Take $p'$ with $(\kappa,p_0)\sim_{U(27,G)}(\kappa,p')$. The transfer lemma first gives the new nonzero denominator and new nonzero vanishing relation. Set $e=\deg_{\mathrm{none}}R>0$. To use the independence criterion, consider any nonzero polynomial $Q$ of total degree at most $`D`$ vanishing at the new ratios. Extend the bounded equivalence to the coefficients of $Q$ (lines 233–237), obtaining coefficients on the same monomial index set $\operatorname{supp}Q$ for a polynomial $Q_0$ at the original ratios. The preceding transfer lemma ensures that $Q_0\ne0$ and that it vanishes there. Its distinguished-variable degree is at most that of $Q$, since no monomial outside $\operatorname{supp}Q$ was introduced. The original evaluation kernel is the principal ideal $(R)$, so $Q_0=RH$ for some nonzero $H$. Additivity of the degree in the distinguished variable gives

$$
e=\deg_{\mathrm{none}}R\le\deg_{\mathrm{none}}Q_0
\le\deg_{\mathrm{none}}Q.
$$

The criterion now gives independence of the new `some` coordinates and the required lower bound on the minimal-relation degree of the new whole tuple. The universal relation polynomial built from $\operatorname{supp}R$ has distinguished-variable degree at most $e$. Thus it satisfies the degree condition used by the subsequent constancy theorem. No equality of full kernels for the coefficient arrays or of their specialized relation polynomials is needed. Compare the [reading independence and transfer lemmas](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L97-L182) and the [parameterization assembly](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L184-L247).

## The valuation-intersection description of the graded section spaces

The graded-section criterion requires the exact valuation description w867926, stated in [P.M61470 57–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L57-L58) and proved by w993186 in [P.M23314 9–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23314.lean#L9-L67).
Let $K/k$ be finitely generated in characteristic zero, with finite transcendence basis $z$ and dual frame $`D`$. Equip $M=K(y)$ with the frame $`E`$ dual to $(y,\iota z)$ ([P.M32657 11–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L11-L14), [P.M61470 39–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L39-L41)).
Let $R_a$ be the weighted section submodule for $D,\mu$.
The submodule $W_c=v844034(D,\mu,y,c)$ is the span over $k$ of the monomials $\iota(h)y^a$ with $a\le c$ and $h\in R_a$.
Here $\iota:K\to M$ is the coefficient embedding.
The result constructs a family $\mathcal V$ of relative discrete valuation rings and a distinguished relative discrete valuation ring $I$ with uniformizer $y^{-1}$.
Each ring in $`\mathcal V\cup\{I\}`$ has the degree-one determinant bound

$$
v_O(g)\le v_O(y^{-2})
\quad\text{if }w588642(E,O,1,g,1).
$$

The claimed membership equivalence is

$$
f\in W_c\quad\Longleftrightarrow\quad
(\forall O\in\mathcal V,\ f\in O)
\ \land\ v_I(f)\le v_I(y)^c .
$$

The weight $\mu$ can take the value zero in this theorem.
The proof handles that case separately in constructing the Gauss valuation at a coefficient-field place.
The family of rings need not be finite.
The proof first establishes the weighted Gauss valuation and derivative estimates in P.M06717, then uses them to recover every coefficient of a polynomial.

### The weighted value of a polynomial

Start with a valuation $V$ on $`K`$ with values in a linearly ordered commutative group with zero $\Gamma$ and a parameter $t\in\Gamma$.
In [P.M06717 10–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L10-L23), w902116 defines

$$
G_t(p)=\sup_{a\in\operatorname{supp}p} V(p_a)t^a
$$

for a polynomial $p=\sum_a p_a T^a$.
Here the supremum is over the finite support, with empty supremum zero.
Every coefficient term is bounded by $G_t(p)$.
For an index in the support this is the finite-supremum inequality.
For an index outside the support the coefficient is zero, so the term is zero.
Conversely, a common upper bound on all coefficient terms bounds $G_t(p)$.
Applying both inequalities to a monomial $cT^a$ gives $G_t(cT^a)=V(c)t^a$.
The lower bound comes from the coefficient at $`a`$.
The upper bound uses the fact that every other coefficient is zero.
This includes $c=0$ and gives $G_t(0)=0$.

For $t>0$ and $p\ne0$, the lemma top in [P.M06717 24–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L24-L30) proves that $G_t(p)>0$.
Indeed the leading coefficient is nonzero and its weighted value is positive.
Among the indices whose terms attain the finite supremum choose the largest index $`i`$.
The set of such indices in the support is nonempty by attainment of the finite supremum.
For any $a>i$ the term at $`a`$ is strictly below $G_t(p)$.
If equality held, positivity of the supremum would force $p_a\ne0$.
Thus $`a`$ would be another index in the filtered support attaining the maximum, contrary to maximality of $`i`$.
This choice of the *largest* maximizing index is what prevents cancellation in a particular coefficient of the product.

For $a+b=n$, the lemma term (lines 31–33) rewrites a term of the convolution as

$$
V(p_aq_b)t^n=(V(p_a)t^a)(V(q_b)t^b).
$$

The coefficient of $T^n$ in $pq$ is the sum of $p_aq_b$ over the finite antidiagonal $a+b=n$.
By the valuation inequality for sums and positivity of $t^n$, its weighted value is at most $G_t(p)G_t(q)$.
The common-upper-bound property then proves $G_t(pq)\le G_t(p)G_t(q)$.
This direction does not need a maximizing pair of coefficients.

For the reverse inequality in [P.M06717 38–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L38-L59), the zero-polynomial cases are discharged first.
Choose the largest maximizing indices $`i`$ for $p$ and $`j`$ for $q$.
At degree $i+j$ the pair $(i,j)$ contributes weighted value $G_t(p)G_t(q)>0$.
Every other pair $(a,b)$ with $a+b=i+j$ has either $a>i$ or $b>j$.
If $a>i$, the strict bound for the $p$ term combines with the upper bound for the $q$ term and positivity of $G_t(q)$.
If $a\le i$, then $b>j$ unless $(a,b)=(i,j)$; use the strict bound for the $q$ term and positivity of $G_t(p)$.
Thus each other summand has strictly smaller weighted value than the selected summand.
Since $t^{i+j}>0$, the unweighted coefficient terms have the same strict comparison.
The sum of the other terms has value strictly smaller than that of $p_iq_j$ by the strict finite-sum inequality.
The valuation of the sum of a larger term and a strictly smaller term equals that of the larger term.
It follows that the coefficient of $pq$ at $i+j$ has weighted value $G_t(p)G_t(q)$.
In particular $G_t(pq)$ is at least this value.
Together the two inequalities give multiplicativity.
The additive valuation inequality follows coefficientwise from $V(p_a+q_a)\le\max(V(p_a),V(q_a))$.
The monomial formula at $1$ and the zero formula supply the other valuation axioms.
This constructs w991681 in lines 34–64, under precisely the positivity assumption on $t$.

### Extension to the rational-function field and integrality at finite places

The predicate w413139 in [P.M06717 68–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L68-L83) means that every evaluated monomial of a polynomial has valuation at most that of the entire polynomial.
It is stated for $W:M\to\mathbb Z^{\mathrm m0}$ and the chosen generator $y$.
In this ordered multiplicative group with zero, $\exp(m)$ is the nonzero element with integer logarithm $m$.
In particular $\exp(0)=1$ and multiplication adds integer exponents.
Zero is not $\exp(m)$ for any integer $m$.

When $y$ is transcendental over $`K`$ and $K(y)=M$, polynomial evaluation at $y$ is injective.
Use the evaluation homomorphism to make $M$ an algebra over $K[T]$.
The simple-adjunction characterization expresses every element of $M$ as a quotient of polynomial evaluations.
This is exactly the fraction-ring structure established by w348245.
It identifies the polynomial algebra map with evaluation, rather than with a separately chosen isomorphism.
For a valuation $V$ of $`K`$ with values in $\mathbb Z^{\mathrm m0}$ and an integer $\tau$, take $t=\exp(\tau)$ in the polynomial construction.
The nonzero elements of $K[T]$ have positive weighted value by top, so their values are not zero.
The condition for extending the valuation to the localization at nonzero divisors therefore holds.
Using the fraction-ring structure gives a valuation $W$ on $M$.
On polynomial evaluations its value is the weighted supremum.
In particular

$$
W(\iota(c)y^a)=V(c)\exp(\tau)^a .
$$

The coefficient upper bound gives w413139 for this $W$.
This is the extension theorem w290733; the integer $\tau$ can be negative, zero or positive.

A separate integrality statement v185148 in [P.M06717 84–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L84-L91) concerns arbitrary valuations $W$ on $M$ with values in $\mathbb Z^{\mathrm m0}$, not just the constructed Gauss valuations.
Suppose an element $f$ has value at most one for every such $W$ satisfying the following three conditions:
some element has value $\exp(-1)$;
every polynomial evaluation has value at most one;
and every $x$ with $W(x)\le1$ has an expression $`x\,q(y)=p(y)`$ with $W(q(y))=1$.
Then $f$ is a polynomial evaluation.
To prove this use the same fraction-ring structure over $K[T]$.
The height-one prime valuation of this Dedekind domain has an element of value $\exp(-1)$ and is at most one on its polynomials.
Every element in its valuation ring can be multiplied by a denominator from the complement of the prime to lie in $K[T]$.
That denominator has valuation exactly one.
Thus the assumed bound on $f$ applies to each height-one prime valuation.
The Dedekind-domain intersection theorem gives membership of $f$ in the image of $K[T]$.
This proves the stated conclusion without requiring the test valuations to be listed explicitly.

The normalized-value facts in [P.M06717 93–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L93-L106) will allow use of the local differential theorem with these valuations.
If $W$ takes the value $\exp(-1)$, it is nontrivial and its valuation subring is discrete.
For every $\gamma<1$ in $\mathbb Z^{\mathrm m0}$ one has $\gamma\le\exp(-1)$.
For zero this follows from the order bottom.
For nonzero $\gamma$ write it as $\exp(m)$; the strict inequality gives the integer inequality $m<0$, hence $m\le-1$.
Conversely a discrete valuation subring $P$ of $`K`$ has a normalized valuation $`v`$ into this group.
The source obtains it from the maximal ideal of the DVR and its height-one-prime valuation.
It has a uniformizing element with value $\exp(-1)$.
Its valuation ring is $P$: membership in $P$ gives a value at most one, and the lifting statement for the DVR gives the reverse implication.
Equivalence of the valuations follows from agreement of their at-most-one conditions.
This equivalence, rather than a chosen identification of their value groups, is used in the later comparisons.

### From monomial differential bounds to bounds on arbitrary rational functions

The next lemmas in [P.M06717 109–126](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L109-L126) fix a derivation $\delta$ of $M/k$ and a valuation $W$ satisfying monomial dominance w413139.
To prove a property of all nonzero rational functions it is enough to prove it for nonzero polynomial evaluations and to show closure under quotients of nonzero elements.
Indeed $K(y)=M$ gives such a quotient representation and nonzero quotient implies both numerator and denominator are nonzero.
This is the reduction v777704.
The logarithmic derivative quotient identity

$$
\frac{\delta(a/b)}{a/b}=\frac{\delta(a)}a-\frac{\delta(b)}b
$$

holds for nonzero $a,b$ by Leibniz for division and cancellation of denominators.
The evaluation formula v751435 writes every polynomial evaluation as the sum of its evaluated monomials over its support.

Assume $W(\delta m)\le W(m)$ for every monomial $m=\iota(c)y^a$.
For a nonzero polynomial evaluation $p(y)$, apply $\delta$ to its finite support sum.
The valuation of each differentiated monomial is bounded by its original value, and then by $W(p(y))$ by monomial dominance.
The valuation sum inequality therefore bounds $W(\delta(p(y)))$ by $W(p(y))$.
Equivalently the logarithmic derivative has value at most one.
This latter property is stable under nonzero quotients by the quotient identity and the valuation inequality for subtraction.
The reduction v777704 extends it to every nonzero rational function.
Multiplying by its positive valuation gives $W(\delta f)\le W(f)$.
The zero case is immediate from additivity.
This proves v925712.

There is a stronger version strict in [P.M06717 127–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L127-L153).
Assume that for every nonzero monomial $m$,

$$
W\left(\delta(m)/m+\log W(m)\right)<1.
$$

Integer logarithms here are cast into $M$ inside the sum.
Every such integer has value at most one.
For a nonzero polynomial evaluation $f$, let $z=\log W(f)$.
The numerator of its corrected logarithmic derivative is $\delta(f)+zf$.
For a nonzero monomial $m$ in its expansion, write the corresponding numerator term as

$$
\delta(m)+zm
=(\delta(m)/m+\log W(m))m
 +(z-\log W(m))m .
$$

The first term has value strictly below $W(m)$ by the strict hypothesis and positivity of $W(m)$.
It is therefore strictly below $W(f)$.
For the second term there are two cases.
If $W(m)=W(f)$, their integer logarithms agree and the second term is zero.
Otherwise monomial dominance gives $W(m)<W(f)$; the integer difference has value at most one, so the second term still has value strictly below $W(f)$.
The zero monomial contributes zero.
The strict finite-sum inequality gives a numerator of value strictly below $W(f)$.
After division this proves the corrected logarithmic bound for a polynomial evaluation.
For a nonzero quotient, the corrected logarithmic derivatives subtract, using the quotient identity and $\log W(a/b)=\log W(a)-\log W(b)$.
The two terms have value strictly below one, hence so does their difference.
Consequently the corrected logarithmic bound holds for all nonzero $f$.

If now $W(f)\le1$, write

$$
\delta(f)=\bigl(\delta(f)/f+\log W(f)\bigr)f-(\log W(f))f .
$$

The first term has value strictly below one.
If $W(f)=1$, then $\log W(f)=0$, so the second term is zero.
If $W(f)<1$, the bound on integer values again makes the second term strictly below one.
The strict subtraction inequality gives $W(\delta(f))<1$.
For $f=0$ the same conclusion holds directly.
This proves that the corrected logarithmic hypothesis on monomials is sufficient to send the valuation ring into its maximal ideal.

### The determinant test and the distinguished valuation at infinity

The determinant lemma w571971 in [P.M06717 171–180](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L171-L180) uses a matrix $`T`$ indexed by the derivation frame.
Suppose $W$ has an element of value $\exp(-1)$ and the image of $k$ has valuation at most one.
Suppose that every row of $`T`$ defines a derivation combination preserving the valuation ring, in the sense that

$$
W(x)\le1\Longrightarrow W\left(\sum_a T_{ra}E_a(x)\right)\le1 .
$$

Let $s\ne0$ with $W(s)\le W(\det T)$.
Then the valuation subring satisfies w534867 for the factor $s^{-1}$.
Indeed it is a relative discrete valuation ring by the normalization fact.
A degree-one local determinant witness for $`g`$ is a tuple $u$ in that ring with $v(g)\le v(\Delta_E(u))$.
The entries of the matrix $T(E_a(u_i))$ all lie in the ring by the row assumption.
Its determinant belongs to the ring by the determinant expansion into sums of signed products.
This determinant equals $\det T\cdot\Delta_E(u)$.
Thus $W(s)W(g)\le W(\det T)W(\Delta_E(u))\le1$.
Divide by $W(s)>0$ and use equivalence of the valuation of the subring with $W$.
This gives the required inequality $v(g)\le v(s^{-1})$.

The auxiliary determinant identity w838509, [P.M06717 155–159](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L155-L159), factors the determinant of an option-indexed matrix whose none row is zero on the some columns.
Reindexing by the sum of the original index set and a singleton makes the matrix block triangular.
Its determinant is the none-none entry times the determinant of the some-some submatrix.
The source uses this factorization for the non-diagonal matrix at a weighted coefficient place.

For the given two frames the compatibility calculation in [P.M06717 185–198](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L185-L198) is
$E_{\rm none}(\iota(c))=0$ and $E_{\rm some(b)}(\iota(c))=\iota(D_b c)$.
It follows by expanding the restriction of $E_r$ in the original dual frame.
The coefficients in that expansion are its evaluations on the original basis and therefore the prescribed Kronecker symbols.
Also $E_r(y)$ is one for none and zero for some.
Polynomial induction using these identities shows that differentiation by each $E_r$ carries polynomial evaluations to polynomial evaluations.
For the none index the resulting polynomial is exactly the formal derivative.
If $y$ were algebraic over $`K`$, evaluating the derivative of its minimal polynomial would therefore give zero.
Separability in characteristic zero contradicts that equality.
Thus y is transcendental and in particular nonzero (lines 199–204).

The finite-place result fin in [P.M06717 206–214](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L206-L214) strengthens v185148 for use with the determinant bound.
It suffices to test integrality at every relative DVR satisfying w534867 for $E,y^{-2}$ and containing the polynomial evaluations.
For a valuation in v185148, the denominator condition gives $xq(y)=p(y)$ with $W(q(y))=1$ whenever $W(x)\le1$.
Differentiate this equality by $E_r$.
The polynomial derivative result supplies polynomial representatives of $E_r(p(y))$ and $E_r(q(y))$.
Both have valuation at most one by the finite-place hypothesis.
The equation

$$
E_r(x)q(y)=E_r(p(y))-xE_r(q(y))
$$

then gives $W(E_r(x))\le1$ after using $W(q(y))=1$.
Apply w571971 with the identity matrix and $s=y^2$.
The determinant is one and $W(y^2)\le1$ because $y$ is a polynomial evaluation.
Thus every test valuation in v185148 has the required differential bound.
The given integrality assumption implies the condition of that lemma, yielding a polynomial representative of $f$.

For the distinguished valuation $W_\infty$ constructed by v467638 in [P.M06717 215–237](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L215-L237), use the trivial coefficient valuation and the weight $\exp(1)$.
The Gauss formula gives $W_\infty(\iota(c)y^a)=\exp(a)$ for $c\ne0$.
It has monomial dominance, $W_\infty(y)=\exp(1)$ and $W_\infty(y^{-1})=\exp(-1)$.
The original coefficient field has value at most one.
To obtain the differential bound take the diagonal matrix with none entry $y^2$ and every some entry one.
Its determinant is $y^2$.
For each some index $`b`$, the derivative on a monomial is $\iota(D_b c)y^a$.
With trivial coefficient valuation, its value is at most that of the original monomial, including when $c=0$.
The non-strict derivative lemma therefore shows that $E_{\rm some(b)}$ preserves the ring.
For the none row take $\delta=-yE_{\rm none}$.
Its logarithmic derivative on a nonzero monomial of degree $`a`$ is $-a$.
Since the value of that monomial is $\exp(a)$, the corrected logarithmic derivative is zero.
The strict derivative lemma gives $W_\infty(\delta f)<1$ whenever $W_\infty(f)\le1$.
By discreteness this is at most $\exp(-1)$.
Multiplying by $W_\infty(y)=\exp(1)$ gives $W_\infty(y^2 E_{\rm none}(f))\le1$.
Hence all rows of the diagonal matrix satisfy the determinant test.
The resulting differential bound is w534867 for $E,y^{-2}$, as desired.
The normalized value formula measures polynomial degree, not the weighted degree of a coefficient.

### Constructing the weighted valuation over an adapted coefficient place

The principal construction v439092 in [P.M06717 239–356](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L239-L356) fixes a valuation subring $P$ of $`K`$ and an adapted transcendence basis $u$ with distinguished coordinate $u_i$ a uniformizer.
Choose a dual frame $D'$ for $u$ using w846000.
The frame comparison gives a nonzero determinant $J_0=\Delta_D(u)$ and the identity

$$
\Delta_D(u)\Delta_{D'}(z)=1.
$$

This follows by applying the comparison to the original dual coordinates $z$ whose determinant in $`D`$ is one.
The adapted-basis theorem supplies a relative DVR, membership of all $u_j$ in $P$, and the determinant estimates for the adapted frame.
Choose a normalized valuation $`v`$ equivalent to the valuation of $P$.
Every uniformizer $\pi$ of $P$ has $v(\pi)=\exp(-1)$:
the strict inequality gives the upper bound by the normalized-value fact, and maximality among elements of value below one gives the reverse bound using the normalized uniformizing element.
This applies in particular to $u_i$.

Define $\rho_b=u_i$ at $b=i$ and $\rho_b=1$ otherwise.
Then $\prod_b\rho_b=u_i$.
The source proves

$$
v(\rho_bD'_b(c))\le v(c)\qquad(c\in K).
$$

For this use the first adapted-basis determinant estimate on the tuple obtained by replacing coordinate $`b`$ of $u$ by $`c`$.
The determinant in the dual frame is $`D'_b(c)`$ by the identity matrix with one replaced column.
The product of the tuple entries is $`c\prod_{j\ne b}u_j`$.
For $b=i$, the adapted estimate and the at-most-one values of the other coordinates give the bound with the extra factor $u_i$.
For $b\ne i$, the product includes $u_i$; cancel its positive valuation after bounding the remaining factors by one.
This yields the bound without an extra factor on $`D'_b(c)`$.
Equivalence of $`v`$ and the original valuation transfers these inequalities.

The stronger bound at the distinguished index is proved in lines 265–279.
For $c\ne0$ set $m=\log v(c)$, an integer which can be negative.
Then $v(cu_i^m)=1$ by normalization.
The tuple obtained by replacing coordinate $`i`$ of $u$ with $cu_i^m$ belongs to $P$.
Apply the strict part of the adapted-basis estimate to this tuple.
The replaced-coordinate determinant identity and integer-power Leibniz rule give

$$
u_iD'_i(cu_i^m)=(u_iD'_i(c)/c+m)(cu_i^m).
$$

The last factor has value one.
Consequently the strict estimate becomes

$$
v(u_iD'_i(c)/c+\log v(c))<1.
$$

This proves the precise logarithmic hypothesis needed for the rational-function derivative lemma.

Let $\mu$ be the weight at $P$.
Choose positive integer $`\alpha`$ and nonnegative integer $\beta$ as follows:
if $\mu=0$ use $\alpha=1,\beta=0$;
if $\mu>0$ use $\alpha=\mu,\beta=1$.
Write $v(J_0)=\exp(j)$, possible because $J_0\ne0$.
Set $\tau=\beta-\alpha(j+1)$.
Use the Gauss extension for the coefficient valuation $v^\alpha$ and the weight $\exp(\tau)$.
The power map on the value group is order preserving because $\alpha>0$.
It gives a valuation $W$ with monomial dominance and

$$
W(\iota(c)y^a)=v(c)^\alpha\exp(a\tau).
$$

For nonzero $`c`$ with $v(c)=\exp(m)$ this becomes $\exp(\alpha m+a\tau)$.
The restriction to coefficients is $W(\iota(c))=v(c)^\alpha$, including zero.
The image of $k$ has value at most one because $P$ is relative over $k$.
Integers also belong to the valuation ring.

Define $Y=\iota(J_0/u_i)y$.
The coefficient quotient has value $\exp(j+1)$ under $`v`$, so $W(Y)=\exp(\beta)$ by the definition of $\tau$.
For each original index $`b`$ introduce the derivation on $M$ given by

$$
\delta_b=\sum_a\iota(\rho_bD'_b(z_a))E_{\rm some(a)}.
$$

It kills $y$ because all the some derivations kill $y$.
On $\iota(c)$ it agrees with $`\iota(\rho_b D'_b(c))`$ by expanding $`D'_b`$ in the original dual frame $`D`$ and using the compatibility of $`E`$ with the coefficient embedding.
The non-strict derivative lemma applied to $`y E_{\rm none}`$ shows $`W(yE_{\rm none}(x))\le W(x)`$.
On monomials this derivation multiplies by the natural degree, whose valuation is at most one.
The same lemma applied to $\delta_b$ gives $W(\delta_b(x))\le W(x)$.
On monomials the coefficient inequality is the one proved for $\rho_b D'_b$, raised to the positive power $`\alpha`$.
Multiplication by the unchanged $y^a$ factor preserves it.

The derivation for the strict estimate is

$$
\Lambda=\alpha\delta_i-\tau y E_{\rm none}.
$$

For a nonzero monomial $q=\iota(c)y^a$ the corrected logarithmic derivative is

```math
\Lambda(q)/q+\log W(q)
=\alpha\,\iota(u_iD'_i(c)/c+\log v(c)).
```

Indeed the $-\tau a$ from differentiation cancels the $a\tau$ in the logarithm of $W(q)$.
The valuation of the right-hand side is at most the $`\alpha`$th power of the value of the inner coefficient, because the natural scalar $`\alpha`$ has value at most one.
It is strictly below one by the distinguished coefficient bound and positivity of $`\alpha`$.
Hence $W(\Lambda x)<1$ on the valuation ring.

There is an element of value $\exp(-1)$ in both weight cases.
For $\mu=0$ use $\iota(u_i)$ since $\alpha=1$.
For $\mu>0$ use $Y^{-1}$ since $\beta=1$.
This checks the discrete-valuation hypothesis of the determinant test without assuming that a scaled valuation on the coefficient field alone is normalized.

The matrix $`T`$ used in lines 323–346 has row none given by the derivation $yE_{\rm none}$.
Its some rows at $b\ne i$ are the $\delta_b$.
The row at $`i`$ is $Y\Lambda$.
These rows have the required non-strict bounds on the valuation ring.
For the exceptional row, if $\beta=0$ its multiplier has value one and the strict bound suffices.
If $\beta=1$, discreteness gives $W(\Lambda x)\le\exp(-1)$ and multiplication by $W(Y)=\exp(1)$ gives the at-most-one bound.
The none row vanishes in the some columns.
The block determinant identity therefore gives the none entry $y$ times the determinant of the some block.
The row factors in that block are $\iota(\rho_b)$ and, at the distinguished row, $Y\alpha$.
Their product is $`Y\alpha\,\iota(u_i)`$.
The remaining block is the embedded matrix $(D'_b(z_a))$.
Consequently

```math
\det T=yY\alpha\,\iota(u_i)\iota(\Delta_{D'}(z))
=\alpha y^2 .
```

The last identity uses the definition of $`Y`$ and $J_0\Delta_{D'}(z)=1$.
The source rewrites $y^2$ as the determinant times the inverse of the nonzero scalar $`\alpha`$ from $k$.
This scalar inverse has value at most one, so $W(y^2)\le W(\det T)$.
Apply w571971 with $s=y^2$.
It gives the differential bound for $W$ and $y^{-2}$.
The construction has established the relative DVR and its determinant control as well as the coefficient-weight formula.

### The exact ceiling-division test on a monomial

The last part of v439092, lines 347–356, proves the equivalence

$$
v_P(c\pi^{a-\lceil a/\mu\rceil})
\le v_P(J_0^a)
\quad\Longleftrightarrow\quad W(\iota(c)y^a)\le1
$$

for every uniformizer $\pi$ of $P$.
The source's ceiling division by zero is zero, and the natural-number subtraction is the truncated one.
If $c=0$, both inequalities are immediate.
For $c\ne0$ write $v(c)=\exp(m)$.
The comparison on the left, transported to the normalized valuation, is the integer inequality

$$
m-(a-\lceil a/\mu\rceil)\le aj.
$$

For $\mu=0$ this is $m\le a(j+1)$.
The exponent on the right is then $m-a(j+1)$, since $\alpha=1,\beta=0$.
Thus the two conditions agree.
For $\mu>0$ use $\lceil a/\mu\rceil\le a$, which follows from positivity of $\mu$.
The truncated subtraction can consequently be cast as ordinary integer subtraction.
The left inequality is equivalent to $\lceil a/\mu\rceil\le a(j+1)-m$.
The lemma v952775, [P.M06717 160–164](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06717.lean#L160-L164), states that for a positive $\mu$ and integer $x$, this ceiling bound by $x$ is equivalent to $a\le\mu x$.
If $x<0$, both inequalities are false since $a\ge0$ and $\mu>0$.
For nonnegative $x$, lift it to a natural number and apply the usual ceiling-division inequality.
With $x=a(j+1)-m$ the latter inequality becomes
$\mu m+a(1-\mu(j+1))\le0$.
This is exactly the nonpositive logarithm condition on $W(\iota(c)y^a)$ for $\alpha=\mu,\beta=1$.
The proof preserves the zero-weight case and does not replace ceiling division by real division.

### Assembling the forward membership implication

Return to w993186 in [P.M23314 9–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23314.lean#L9-L32).
The section-properties input identifies $s\in R_a$ with the adapted local inequality at every relative DVR of $`K`$ and every uniformizer.
The source records a span lemma: for any valuation $W$ on $M$ into $\mathbb Z^{\mathrm m0}$ with value at most one on the image of $k$, if each generator of $W_c$ has value at most $\gamma$, then every member of $W_c$ has value at most $\gamma$.
The generator case is the assumed bound.
The zero case is automatic.
Addition uses the valuation sum inequality, and scalar multiplication uses the at-most-one bound on scalars.
No finite basis of the submodule is required in this argument.
Let $I$ be the valuation ring of $W_\infty$ and $v_I$ its intrinsic valuation.
For all $f$ the inequality for the intrinsic valuation of its valuation subring
$v_I(f)\le v_I(y)^c$ is equivalent to the normalized inequality $W_\infty(f)\le\exp(c)$.
This follows by valuation equivalence and $W_\infty(y)=\exp(1)$.
Also $y^{-1}$ is nonzero and has value $\exp(-1)$.
By the strict-value fact every value strictly below one is bounded by that value.
Thus $y^{-1}$ satisfies the uniformizer predicate for the intrinsic valuation.

Take $\mathcal V$ to be the set of valuation subrings having the differential bound w380270 for $E,y^{-2}$ and containing $W_b$ for every natural number $`b`$.
In particular its definition is independent of the cutoff $`c`$ being tested.
The determinant condition for all members of $`\mathcal V\cup\{I\}`$ follows from this definition and the construction of $I$.
If $f\in W_c$, then by definition $f$ is integral in every member of $\mathcal V$.
For a generator $\iota(s)y^a$, the degree valuation gives zero for $s=0$ and $\exp(a)$ otherwise.
As $a\le c$, this value is at most $\exp(c)$.
The span lemma gives the same bound for every member of $W_c$.
Transport it to the intrinsic valuation to obtain the second condition.

### Recovering a polynomial and its weighted coefficients

For the converse in [P.M23314 33–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23314.lean#L33-L49), suppose $f$ belongs to every ring in $\mathcal V$ and satisfies the degree bound at $I$.
First apply the finite-place lemma fin.
Every relative valuation subring with the differential bound and containing all polynomial evaluations also contains all of $W_b$ for each $`b`$.
This follows by span induction: a generator $\iota(s)y^a$ is a polynomial evaluation, and addition and multiplication by the image of $k$ preserve membership in the ring.
Such a valuation subring is therefore in $\mathcal V$.
The integrality of $f$ in these rings gives the hypothesis of fin.
Hence $f=p(y)$ for some polynomial $p\in K[T]$.
The degree valuation and monomial dominance give, for each nonzero coefficient $p_a$,

$$
\exp(a)=W_\infty(\iota(p_a)y^a)\le W_\infty(p(y))\le\exp(c).
$$

The integer exponent comparison gives $a\le c$.
Thus it remains only to show $p_a\in R_a$.

Consider a coefficient-field relative DVR $P$ for which there is an adapted basis $u$ and distinguished coordinate $u_i$ a uniformizer.
Construct the weighted valuation $W$ using $\mu(P)$ as above.
It has the differential bound.
By the local Jacobian input w931621, the local determinant predicate of degree $`a`$ with factor one at $P$ is equivalent to the valuation bound with $\Delta_D(u)^a$.
The monomial equivalence just proved turns this into

$$
w588642(D,P,a,s\pi^{a-\lceil a/\mu(P)\rceil},1)
\quad\Longleftrightarrow\quad W(\iota(s)y^a)\le1 .
$$

This equivalence holds for every uniformizer $\pi$ of $P$.
For each $s\in R_a$ the left side follows from the section-properties input.
Hence every monomial generator of every $W_b$ has value at most one for this valuation.
The span lemma gives integrality of the entire submodule at its valuation subring.
This subring consequently belongs to $\mathcal V$, and the assumed integrality gives $W(p(y))\le1$.
Monomial dominance yields $W(\iota(p_a)y^a)\le1$.
The reverse direction of the displayed equivalence gives the needed adapted inequality for $p_a$ at $P$.
This constructs the local bound w269440 in the source; it treats every degree including zero at an adapted place.

For a general relative DVR $P$, the dichotomy input w999701 gives either such an adapted basis or degree-one control for every element of $`K`$.
In the first case apply the local bound just obtained.
In the second case, for positive degree $a=b+1$, degree-one control of the desired twisted element and degree-$`b`$ control of one give degree-$`a`$ control by multiplication.
The degree-$`b`$ control of one is the $`b`$th power of its degree-one control.
The product of the two controlled elements is the desired element, and the value factors remain one.
The remaining case is degree zero.
There the local control predicate is equivalent to membership of $p_0$ in $P$, because the twist exponent is zero.
For each basis coordinate $z_j$ choose either $z_j$ or $z_j^{-1}$ belonging to $P$, using the valuation-ring property.
Let $S$ be the finite set of chosen elements.
The intermediate field generated by $S$ contains all $z_j$, since each $z_j$ is either a chosen element or its inverse.
Consequently $`K`$ is algebraic over $k(S)$ by the original basis property and enlargement of the coefficient field.
Use the support-from-adapted-valuations theorem w560818 with this finite set and $p_0$.
For every valuation ring in its adapted-basis test, the adapted-basis theorem supplies a uniformizer and permits replacement of the distinguished coordinate by that uniformizer.
The local bound w269440 at degree zero then gives membership of $p_0$ in that test ring.
The support theorem concludes membership in $P$ because $P$ contains the image of $k$ and the finite set $S$.
This handles degree zero in the second branch without deriving degree-zero control by dividing positive degrees.

We have obtained the required local adapted inequality for each coefficient at all relative DVRs and uniformizers.
The reverse section-membership equivalence of w605964 now gives $p_a\in R_a$.
For every index in the polynomial support its degree is at most $`c`$, as already proved using $I$.
The finite polynomial evaluation sum therefore lies in the span $W_c$.
This finishes the reverse implication of w867926 in [P.M23314 33–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23314.lean#L33-L67).
It uses the published support-from-adapted-valuations result and the published Jacobian dichotomy as inputs; it does not assume all coefficient valuations admit an adapted uniformizing basis.
The ring conditions and the bound at infinity play different roles in the membership proof.

See [the weighted Gauss value and its extension](../../Edition/P/UniformPoints/W/WeightedGaussValuations.lean#L15-L96),
[normalization and derivative estimates](../../Edition/P/UniformPoints/W/WeightedGaussValuations.lean#L98-L169),
[the determinant criterion and infinity valuation](../../Edition/P/UniformPoints/W/WeightedGaussValuations.lean#L172-L242),
[the weighted adapted-place construction](../../Edition/P/UniformPoints/W/WeightedGaussValuations.lean#L244-L361),
and [the valuation-intersection assembly](../../Edition/P/UniformPoints/G/GradedSpacesAsValuationIntersections.lean#L14-L72).

## From bounded ratios to a bounded general-type presentation

The next two assembly inputs connect bounded generators to the fibre-power obstruction. The first is [P.M05357 10–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M05357.lean#L10-L95), original `w033404` (reading [height_basis_change_of_bounds](../../Edition/P/UniformPoints/T/TraceHeightBoundAssembly.lean#L15-L100)). Its target P.M16746 47–53 is a bounded presentation of a positive-transcendence-degree general-type subfield of $R/\Omega$. Here $k$ has characteristic zero and $\Omega$ is relatively algebraically closed in $R$. The starting ratios $w_i$ generate a nontrivial general-type subfield of $L/F$, where $F$ is an algebraic closure of $\Omega$ and $j:R\to L$ is the supplied compatible embedding. The hypotheses give $L=F(j(R))$ and $`\operatorname{trdeg}_F L=\operatorname{trdeg}_\Omega R`$. The ratios lie in the field generated over $\Omega$ by $j(R)$ and $\omega\in F$. The tuple $z$ is a transcendence basis of $R/k$ with the additional height and primitive-element data in the hypothesis. Write $H(k,z,b,x)$ for the source's valuation height predicate at exponent $`b`$.

**Trace generators (P.M05357 20–45).** Each of $\omega$, the ratios $w_i$, and the images of the generators $e_i$ of $\Omega/k$ satisfies a nonzero polynomial relation over the coordinates $j(z)$ of total degree at most $s$. The leading-coefficient lemma gives integrality over $k(j(z))$, minimal polynomial degree at most $s$, and a nonzero multiplier $j(\phi_a)$ with both $j(\phi_a)$ and $j(\phi_a)a$ satisfying $H$ at exponent $s$. The multiplier can be taken in $j(R)$ since $k(j(z))\subseteq j(R)$. Apply this also to $\omega$, with multiplier $\phi_1$.

The trace lemma [P.M67306 30–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L30-L107), original `w911475`, extends the embeddings of $\Omega(\omega)$ in $F$ to maps $\alpha_a$ of $L$ fixing $j(R)$. There are at most $s$ such embeddings. Their distinct values on $\omega$ are roots of the supplied nonzero polynomial of degree at most $s$. For $m<s$, form elements $c_{i,m}$ of $R$ satisfying

$$
j(c_{i,m})=\sum_a\alpha_a(\omega^m w_i),
$$

where $\omega$ denotes its image in $L$ on the right. Existence follows by expressing the summands in the simple algebraic extension of $j(R)$ and using the trace of powers of $\omega$. Lagrange interpolation on the distinct conjugates of $\omega$ expresses each $\alpha_a(w_i)$ in the $F$-linear span of the $j(c_{i,m})$. Thus the compositum of the conjugate subfields over $F$ is exactly $F(j(\Omega(c)))$. The lemma also proves that not all $c_{i,m}$ are algebraic over $\Omega$, using the nontriviality of $F(w)$ and algebraic closedness of $F$. The general-type base-change input applies to each conjugate subfield. The supplied compositum input and descent input then show that $D=\Omega(c)$ itself is of general type.

**A single bounded multiplier (P.M05357 46–66).** Height predicates transfer across the embeddings in the argument, by P.M67306 12–28. For a trace generator, multiply by $\phi_1^m\phi_{w_i}$. Its height and the height of its product with $c_{i,m}$ are bounded by $sm+s\le s^2+s+1$, using the sum formula and the fact that the conjugate maps fix $j(R)$. Use each generator’s own multiplier for $e_i$, the supplied $\phi_0$ for the original primitive element and $1$ for each coordinate of $z$. The common-multiplier lemma in [P.M86469 9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L9-L15) takes the product of the nonzero multipliers. There are at most $s+s^2+(s+1)$ entries in the combined tuple, so the uniform exponent is

$$
b=(s+s^2+(s+1))(s^2+s+1).
$$

The multiplier itself and all scaled entries satisfy $H$ at exponent $`b`$.

**A bounded equation for the descended field (P.M05357 67–95).** The relative-generator lemma [P.M86469 51–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L51-L74) selects a transcendence basis $u$ of $D/\Omega$ from the trace generators and a primitive element $\theta$ in the $k$-linear span of the $e_i$ and $c_{i,m}$ in $`D`$. The tuple consisting of $\theta$, the given basis $t$ of $\Omega/k$, and $u$ generates $`D`$ over $k$. The combined basis $(t,u)$ has size $q+d\le s$ by the transcendence degree of $R/k$. The inequality $d>0$ follows from the nonalgebraic trace generator. If $\phi$ is the common multiplier, the height bound applies to $\phi\theta$ by closure of the height submodule under linear combinations (P.M05357 83–87). The source also scales the original primitive element of $R$ by a nonzero element of $k(z)$, preserving generation and bounding its height at exponent $s^2+s$. Now the bounded-relation lemma [P.M86469 23–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L23-L50) applies to the algebraically dependent tuple $(\theta,t,u)$ and gives a nonzero vanishing polynomial $P$ over $k$. Its degree and the number of basis coordinates satisfy

$$
q+d+\deg P
\le s+(s+1)s\bigl(2(s+1)b+(s^2+s)s+1\bigr)^s
\le \operatorname{ackIterate}(7,100^2,s).
$$

The last inequality is the separate growth lemma P.M86469 75–78. This is the bounded presentation, with the field equality inside $R$ as well as the degree bound.

## The integer relation among scaled logarithmic derivatives

The graded section criterion uses the integer relation w246220. The wrapper in [P.M30658 6–6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M30658.lean#L6-L6) obtains it from the frame hypothesis w846000 by w059844 in [P.M06180 59–126](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L59-L126).
It is a theorem about a finite transcendence basis $\xi$ of a finitely generated characteristic-zero extension $K/k$, with the dual derivations $D_i$.
For $J\in K^\times$, put $\gamma_i=\xi_iD_i(J)/J$.
If $\operatorname{trdeg}_{k(\gamma)}K\ge2$, then for any prescribed index $i_0$ there are integers $a_i$, not all zero, and an integer $C$ satisfying

$$
a_{i_0}=0,\qquad \sum_i a_i\gamma_i=C.
$$

The proof constructs a derivation over $k$ whose logarithmic derivatives on the $\xi_i$ are rational numbers, one of them equal to one and another equal to zero.
It also proves that its logarithmic derivative on $J$ is rational.
The integer coefficients arise at the end by simultaneous denominator clearing.
Neither algebraic closedness of $k$ nor a rationality assumption on the original $\gamma_i$ is required.

### Transferring algebraicity and passing to the field of constants

The coefficient-field lemma up in [P.M06180 8–11](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L8-L11) allows fields $A,B$ with algebra maps to $`K`$.
It assumes that the image of $A$ is contained in the image of $B$.
There is no need to specify an algebra structure of $B$ over $A$ in that statement.
Suppose $x\in K$ is algebraic over $A$, witnessed by a nonzero polynomial $P\in A[T]$ with $P(x)=0$.
Map $P$ to $K[T]$.
Every coefficient of the resulting polynomial belongs to the image of $B$, by the coefficient-map identity and the image inclusion.
The polynomial lifting theorem used in line 10 consequently supplies $Q\in B[T]$ whose image in $K[T]$ is that same polynomial.
The image of $P$ is nonzero since the algebra map from the field $A$ is injective.
Thus $Q$ cannot be zero.
Evaluating the equality of the mapped polynomials at $x$ proves that $Q(x)=0$.
This proves algebraicity over $B$ without choosing a compatible tower of all three fields.

The lemma up' in lines 12–13 applies this to a set $S\subset K$ contained in $`\{t\}\cup A`$, where now $A$ is an intermediate field of $K/k$.
The field $A(t)$ contains $A$ and $t$, hence contains $S$.
By the intermediate-field adjoin property it contains $k(S)$.
Thus the image-inclusion hypothesis of up holds for the fields $k(S)$ and $A(t)$.
Algebraicity of any $x$ over $k(S)$ implies algebraicity over $A(t)$.
The lemma w389279 in lines 14–17 uses this kind of algebraicity for a single adjoined element:
if every $x\in K$ is algebraic over $k(t)$, then $2\le\operatorname{trdeg}_k K$ is impossible.
In the proof the algebraicity over the intermediate field is converted to algebraicity over the algebra generated by the singleton.
The cardinality bound on transcendence degree for an algebraic extension of a generated algebra is then at most the cardinality one of that singleton.
This argument covers an algebraic $t$ as well as a transcendental $t$.

For a derivation $\eta$ of $`K`$ over $k$, the definition w220534 in [P.M06180 18–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L18-L25) constructs the intermediate field

```math
F_\eta=\{u\in K:\eta(u)=0\}.
```

The product rule shows that the product of two elements of this set is again in it.
Additivity gives closure under addition.
The image of $k$ belongs to the set by the defining scalar condition of a $k$-derivation.
The inverse derivative identity gives closure under inverses, including the field convention at zero.
These are the closure fields of the intermediate-field structure in the source.
The next definition v957874 equips the same function $\eta:K\to K$ with the structure of a derivation over $F_\eta$.
For $a\in F_\eta$ and $u\in K$ one has
$\eta(au)=a\eta(u)+u\eta(a)=a\eta(u)$.
Together with the unchanged additive and Leibniz laws this verifies the new scalar condition.
There is no change to the values of the derivation.

The vanishing lemma w684590 in [P.M06180 27–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L27-L32) assumes that $`K`$ is algebraic over $k(S)$ and that $\eta$ vanishes on $S$.
Because $S$ is contained in $F_\eta$, the coefficient-field lemma gives algebraicity of $`K`$ over $F_\eta$.
This is applied to each $x\in K$ separately to obtain integrality over that field.
The field $F_\eta$ has characteristic zero by inheritance from the ambient characteristic-zero fields.
Use the derivation over $F_\eta$ and the minimal polynomial $p$ of $x$ over $F_\eta$.
Differentiating the equality $p(x)=0$ gives

$$
p'(x)\eta(x)=0.
$$

The minimal polynomial is irreducible, and in characteristic zero it is separable, so $p'(x)\ne0$.
Consequently $\eta(x)=0$.
Extensionality for derivations gives $\eta=0$ on all of $`K`$.
The generating set is only assumed to generate a field over which $`K`$ is algebraic; it need not generate the whole field $`K`$.
That distinction is important when the lemma is later applied to the enlarged coordinate set rather than to the original basis.

### Rational eigenvalues in a one-variable algebraic extension

The lemma w117377, [P.M06180 33–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L33-L53), starts with nonzero $t,x\in K$, a derivation $\delta$ over $k$ and $\lambda\in k$ satisfying

$$
\delta(t)=t,\qquad \delta(x)=\lambda x .
$$

Here and below a scalar from the coefficient field in a product is understood to be mapped into $`K`$.
Assume every element of $`K`$ is algebraic over $k(t)$.
The lemma proves $\lambda\in\mathbb Q$ inside $k$.
Suppose instead that $\lambda$ is not equal to the image of any rational number.
For nonnegative integer exponent pairs $\alpha=(\alpha_0,\alpha_1)$, consider the scalars

$$
\lambda_\alpha=\alpha_0+\alpha_1\lambda.
$$

The source indexes these pairs by finitely supported functions on $\operatorname{Fin}(2)$.
If $\lambda_\alpha=\lambda_\beta$ and $\alpha_1\ne\beta_1$, the denominator $\alpha_1-\beta_1$ is nonzero in $k$ by characteristic zero.
Solving the equality gives
$\lambda=(\beta_0-\alpha_0)/(\alpha_1-\beta_1)$.
The quotient is the image of a rational number, contrary to the assumption.
Thus $\alpha_1=\beta_1$.
Cancelling the equal second summands and using injectivity of natural-number casts gives $\alpha_0=\beta_0$.
Equality of both coordinates gives equality of the finitely supported functions.
Hence the map from exponent pairs to eigenvalues is injective.

Each element $t^{\alpha_0}x^{\alpha_1}$ is nonzero because $t,x$ are nonzero.
The source uses the power derivative rule in the form
$`\delta(u^m)=mc\,u^m`$ whenever $\delta(u)=cu$, with $m$ a natural number.
The zeroth-power case is the derivative of one.
Combining the two power formulas with Leibniz gives

$$
\delta(t^{\alpha_0}x^{\alpha_1})
=(\alpha_0+\alpha_1\lambda)t^{\alpha_0}x^{\alpha_1}.
$$

Thus the displayed family consists of nonzero eigenvectors of the $k$-linear endomorphism underlying $\delta$, with pairwise distinct eigenvalues.
The eigenvector independence theorem gives linear independence over $k$.
In particular every finite linear relation among the monomials has all its coefficients zero.
If a polynomial in two variables vanishes at $(t,x)$, expand its evaluation as the sum of its coefficients times these monomials over the finite support.
Linear independence forces each coefficient on that support to vanish.
Every coefficient off the support already vanishes.
By polynomial extensionality the polynomial is zero.
This proves algebraic independence of $(t,x)$ over $k$.
It implies $2\le\operatorname{trdeg}_k K$, contradicting w389279 under the hypothesis of algebraicity over $k(t)$.
Therefore the original $\lambda$ is rational.

The companion lemma v343061, [P.M06180 54–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L54-L57), permits an eigenvalue $\lambda\in K$ rather than initially in $k$.
Its extra hypothesis is $\delta(\lambda)=0$.
The algebraicity hypothesis is now over $F_\delta(t)$.
Regard $\lambda$ as an element of $F_\delta$, and regard $\delta$ as a derivation over that field by v957874.
The equations on $t$ and $x$ are unchanged.
The characteristic-zero structures are inherited by $F_\delta$ and $`K`$.
Apply w117377 with coefficient field $F_\delta$.
It gives a rational number whose image in the constant field is $\lambda$ as a member of that field.
Mapping the equality into $`K`$ and commuting the map with rational casts proves the desired equality there.
The condition that the eigenvalue be constant for $\delta$ is essential to this invocation.

### Choosing a maximal coordinate subset and a distinguished derivation

In the proof of w059844, write $G=k(\gamma)$.
The original frame hypothesis gives finite generation of $K/k$, algebraicity over $`k(\xi)`$ and the duality equations $D_i(\xi_j)=\delta_{ij}$.
Every $\xi_j$ is nonzero by algebraic independence.
The finite set of indices is denoted by $`\sigma`$ as in the original.
For $T\subseteq\sigma$, put

```math
G_T=k(\{\gamma_j:j\in\sigma\}\cup\{\xi_j:j\in T\}).
```

Consider subsets $`T`$ for which $`K`$ is not algebraic over $`G_T`$.
The singleton $`\{i_0\}`$ has this property.
Otherwise the coefficient transfer up' would give algebraicity of $`K`$ over $G(\xi_{i_0})$.
The single-adjunction bound w389279, with base field $G$, would contradict the given $`\operatorname{trdeg}_G K\ge2`$.
Since $`\sigma`$ is finite, there exists a maximal such $`T`$ containing $`\{i_0\}`$.
It is not all of $`\sigma`$:
if every index belonged to $`T`$, then $`G_T`$ would contain $`k(\xi)`$.
The original algebraicity over $`k(\xi)`$ and the coefficient-transfer lemma would contradict the defining property of $`T`$.
Choose $`i\notin T`$.
By maximality, $`K`$ is algebraic over $`G_{T\cup\{i\}}`$.
The new index is distinct from the prescribed $i_0$.

In lines 71–72 the source derives the following stronger consequence:
for every intermediate field $A$ containing all $\gamma_j$ and all $\xi_j$ with $j\in T$, the extension $K/A(\xi_i)$ is algebraic.
Indeed the generating set of $`G_{T\cup\{i\}}`$ is contained in $`\{\xi_i\}\cup A`$.
Apply up' to each element of $`K`$.
In particular $K/G_T(\xi_i)$ is algebraic.
The element $\xi_i$ is transcendental over $`G_T`$, since algebraicity of $\xi_i$ over $`G_T`$ would make $G_T(\xi_i)/G_T$ algebraic and then make $K/G_T$ algebraic.
This would violate the maximal-subset property.
It follows that the singleton tuple $\xi_i$ is a transcendence basis of $K/G_T$.
Finite generation of $K/G_T$ follows from finite generation over $k$ by retaining a finite generating set under extension of the coefficient field.
Apply the original frame-existence theorem w846000 to this singleton basis.
Its dual derivation $D'$ over $`G_T`$ satisfies $D'(\xi_i)=1$.
After restricting scalars to $k$, set $\delta=\xi_iD'$.
Then

$$
\delta(\xi_i)=\xi_i,\quad
\delta(\xi_j)=0\ (j\in T),\quad
\delta(\gamma_j)=0\ (j\in\sigma).
$$

These are the only defining equations required of $\delta$ at this step.
The stronger algebraicity consequence above will later be used for its field of constants, rather than just $`G_T`$.

### Commuting Euler derivations and the coefficients of $\delta$

Define $\theta_j=\xi_jD_j$, a $k$-derivation.
The duality equations give

```math
\theta_j(\xi_b)=
\begin{cases}\xi_b&j=b,\\0&j\ne b.\end{cases}
```

Also $\gamma_j=\theta_j(J)/J$.
For any coefficient family $c_j\in K$, the sum of scaled derivations $\sum_j c_j\theta_j$ evaluates on $\xi_b$ to $c_b\xi_b$.
In particular, for any $k$-derivation $\eta$ let its coefficient at $`j`$ be $\eta(\xi_j)/\xi_j$.
The difference between $\eta$ and the sum of the scaled $\theta_j$ with those coefficients vanishes on every $\xi_b$.
Apply the vanishing lemma w684590 with $S=\operatorname{range}(\xi)$ and the original algebraicity over $`k(\xi)`$.
It gives the expansion

$$
\eta(f)=\sum_j\frac{\eta(\xi_j)}{\xi_j}\theta_j(f)
\qquad(f\in K).
$$

The expansion uses nonvanishing of the basis elements, not just the derivation-frame existence theorem.
It holds for arbitrary derivations over $k$.

The commutator of two Euler derivations is also a derivation over $k$.
It vanishes on every $\xi_b$: if neither index equals $`b`$, both iterated derivatives vanish; if exactly one equals $`b`$, the second application by the other index vanishes; if both equal $`b`$, the two iterated derivatives agree.
The vanishing lemma therefore proves $[\theta_a,\theta_b]=0$.
Apply it at $J$.
The quotient rule gives

$$
\theta_a(\gamma_b)
=\frac{\theta_a\theta_b(J)}{J}
 -\frac{\theta_b(J)\theta_a(J)}{J^2}.
$$

The analogous expression with $a,b$ exchanged is equal, by the commutator identity and commutativity of multiplication.
Hence $\theta_a(\gamma_b)=\theta_b(\gamma_a)$.
This symmetry, proved in lines 87–91, is the relation needed to differentiate the coefficient equations.

Set $c_j=\delta(\xi_j)/\xi_j$.
Then the expansion above gives $\delta=\sum_j c_j\theta_j$.
We have $c_j=0$ for $j\in T$ and $c_i=1$ from the defining equations of $\delta$.
For each index $`a`$, the expansion applied to $\gamma_a$ gives

$$
0=\delta(\gamma_a)=\sum_j c_j\theta_j(\gamma_a)
=\sum_j c_j\theta_a(\gamma_j).
$$

The last equality uses the symmetry just established.
In fact, for every derivation $\eta$ over $k$,

$$
\sum_j c_j\eta(\gamma_j)=0.
$$

To prove this stronger equation, expand $\eta$ in the $\theta_a$ basis.
Distribute the finite sums, exchange their order and factor out the coefficient $\eta(\xi_a)/\xi_a$.
The inner sum is the preceding zero sum for $\theta_a$.
This proves the assertion without assuming $\eta$ commutes with $\delta$.

### Constancy of the logarithmic coefficients

The next step proves $\delta(c_j)=0$ for all $`j`$, not merely for the indices already in $`T\cup\{i\}`$.
Consider the derivation

$$
\zeta=\sum_j\delta(c_j)\theta_j.
$$

The source uses the enlarged generating set $`\operatorname{range}(\gamma)\cup\{\xi_j:j\in T\cup\{i\}\}`$.
On each $\xi_j$ with $j\in T$, $\zeta(\xi_j)=\delta(c_j)\xi_j=0$ since $c_j=0$.
For $\xi_i$ this holds because $c_i=1$ and the derivative of one is zero.
For a generator $\gamma_a$, differentiate the equation $\sum_j c_j\theta_a(\gamma_j)=0$ by $\delta$.
By the product rule this gives

$$
\sum_j\delta(c_j)\theta_a(\gamma_j)
+\sum_jc_j\delta(\theta_a(\gamma_j))=0.
$$

Use the stronger equation for the derivation $\eta=[\delta,\theta_a]$.
Since $\delta(\gamma_j)=0$ for every $`j`$, its commutator value on $\gamma_j$ is $\delta(\theta_a(\gamma_j))$.
Thus the second sum in the displayed equality vanishes.
By the symmetry of the derivatives of $\gamma$, the first sum is precisely $\zeta(\gamma_a)$.
Consequently $\zeta$ vanishes on all the generators of $`G_{T\cup\{i\}}`$.
Maximality had shown that $`K`$ is algebraic over this field.
The vanishing lemma gives $\zeta=0$.
Evaluating this on each $\xi_j$ gives $\delta(c_j)\xi_j=0$.
Since $\xi_j\ne0$, we obtain $\delta(c_j)=0$, as required.
The proof in [P.M06180 100–112](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L100-L112) is what upgrades the coefficient family from arbitrary elements of $`K`$ to constants of the constructed derivation.

### Rationality and clearing a single common denominator

Now take $F=F_\delta$.
It contains every $\gamma_j$ and every $\xi_j$ for $j\in T$, since $\delta$ vanishes on those elements.
The stronger algebraicity consequence of maximality shows that $K/F(\xi_i)$ is algebraic.
Set $t=\xi_i$; it is nonzero and $\delta(t)=t$.
For each $`j`$, set $x=\xi_j$ and eigenvalue $\lambda=c_j$.
The equation $\delta(\xi_j)=c_j\xi_j$ follows from the definition of $c_j$ and the nonzero coordinate.
The previous step gives $\delta(c_j)=0$.
All hypotheses of v343061 are therefore satisfied.
It yields $q_j\in\mathbb Q$ with $c_j=q_j$ in $`K`$.

Apply the same lemma to $x=J$.
By the derivation expansion and the definition of $\gamma_j$,

$$
\delta(J)=\left(\sum_j c_j\gamma_j\right)J .
$$

The eigenvalue $\sum_j c_j\gamma_j$ belongs to $F$:
each of its factors is killed by $\delta$ and the finite sum is killed as well.
The nonzero element $J$ satisfies the required eigenvalue equation.
Consequently there is $q_*\in\mathbb Q$ such that

$$
\sum_j c_j\gamma_j=q_*.
$$

These rationality conclusions are obtained before any integer coefficients are selected.

The source uses a finite family indexed by $\operatorname{Option}(\sigma)$ to include both $`q_*`$ at none and the $`q_j`$ at some indices.
The localization lemma for $`\mathbb Q`$ over $`\mathbb Z`$ gives a single nonzero integer $`N`$ and integers $`A_o`$ satisfying
$`A_{\mathrm{none}}=Nq_*`$ and $A_{\mathrm{some}(j)}=Nq_j$ after mapping to $`\mathbb Q`$.
Transport the equalities to $`K`$ by the rational cast.
Define $a_j=A_{\mathrm{some}(j)}$ and $C=A_{\mathrm{none}}$.
Then $a_j=Nc_j$ in $`K`$.
Since $c_i=1$, we have $a_i=N$ after the integer cast.
The integer cast is injective in characteristic zero, so $a_i$ is nonzero.
The prescribed index $i_0$ belongs to $`T`$; hence $c_{i_0}=0$ and injectivity of the same cast gives $a_{i_0}=0$.
Finally multiply the rational eigenvalue equation by $`N`$ and distribute across the finite sum.
The resulting identity is

$$
\sum_j a_j\gamma_j=C.
$$

This supplies the three requirements of w059844 in [P.M06180 113–126](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M06180.lean#L113-L126).
In particular the relation is nontrivial even though it is required to vanish at a specified coordinate.
The wrapper w162504 takes w846000 as an argument. The [assembly](../../Edition/P/UniformPoints/U/UniformCertificateAssembly.lean#L72-L73) (P.M22716 66–67) supplies the frame proof w803620.Top.w018664 and passes the resulting relation to the graded criterion.
It is the integer relation used to construct the obstructing valuation in the graded section proof.

See [coefficient transfer and constants](../../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L13-L37),
[rational eigenvalues](../../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L38-L62),
[the maximal subset and distinguished derivation](../../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L64-L91),
[the commutator and constancy arguments](../../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L92-L117),
[the integer relation](../../Edition/P/UniformPoints/D/DerivationConstantsAndIntegerRelations.lean#L118-L131),
and [the specialization](../../Edition/P/UniformPoints/I/IntegerRelationCriterion.lean#L10-L12).

## The valuation and trace estimates inside the bounded presentation

Here are the intermediate arguments behind the bounded presentation in P.M05357. Throughout this subsection put $F_0=k(z)$ when $z$ is a transcendence basis of a characteristic-zero extension $K/k$. In the trace-descent application the ambient field, the parameter field and its algebraic closure play different roles; the notation $F_0$ here is only for the rational function field of a height calculation.

**The height submodule and pullback of valuations.** In [P.M82018 13–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L13-L17), $H(k,z,c,a)$ is the assertion $v_O(a)\le h_z(O)^c$ for every valuation subring $O$ of $`K`$ containing the image of $k$. Here $h_z(O)$ is the maximum of one and the valuations of all coordinates of $z$. In [P.M63374 14–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L14-L35), the ultrametric sum inequality and the fact that scalars from $k$ have valuation at most one give the height submodule.
In particular, a finite sum of elements of the same height exponent retains that exponent; it does not incur a factor equal to the number of summands. Products, on the other hand, add the exponents. A polynomial of total degree at most $`c`$ evaluated at $z$ belongs to this submodule at exponent $`c`$, by expanding into monomials and applying the product estimate and closure under scalar multiplication.

The maximum $h_z(O)$ is attained at $1$ or a coordinate $\beta=z_i$, and the chosen $\beta$ is nonzero. For an embedding $f:K\to L$ over $k$, [P.M67306 12–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L12-L28) (original `w428092`) compares valuations on $L$ and on the preimage valuation subring $f^{-1}O$ of $`K`$ through the equivalence

$$
v_{f^{-1}O}(a)\le v_{f^{-1}O}(b)
\iff a/b\in f^{-1}O
\iff v_O(f(a))\le v_O(f(b)),\qquad b\ne0.
$$

This comparison does not identify the value groups of the two valuations. Using the chosen $\beta$ and the comparisons with $1,z_i$, the proof finds $v_O(f(\beta))=h_{f(z)}(O)$. Apply the comparison to $b=\beta^c$. The condition of containing $k$ is also invariant under taking this preimage. One implication of the height equivalence now holds for every $O$ on $L$; the converse uses the extension theorem for valuation subrings to realize every valuation subring on $`K`$ as such a preimage. Thus

$$
H(k,f(z),c,f(a))\iff H(k,z,c,a).
$$

This is the precise reason that the trace-height proof may move estimates between the smaller field and its embeddings without changing their exponents. See the [reading proof](../../Edition/P/UniformPoints/E/EmbeddingInvarianceAndConjugateFields.lean#L17-L33).

**A multiplier from a vanishing polynomial.** The lemma `lead` in [P.M63374 60–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L60-L88) starts with a nonzero polynomial $P$ of degree at most $`c`$ in one distinguished variable and a tuple of algebraically independent coordinates $u$; assume $P(a,u)=0$. Separate that variable to write

$$
P(T,U)=\sum_i P_i(U)T^i,\qquad q(T)=\sum_i P_i(u)T^i\in k(u)[T].
$$

The map $P_i\mapsto P_i(u)$ is injective by independence of $u$, so $q\ne0$. The proof verifies $q(a)=0$ by polynomial induction through the option-indexed variable equivalence. Put $d=\deg q$ and $r=P_d(u)$.
The coefficient-degree estimates and the height-submodule argument give $H(k,u,c,P_i(u))$ for all $`i`$, including $r$. Moreover $r\ne0$ and the minimal polynomial of $`a`$ over $k(u)$ has degree at most $d\le c$.

To prove $H(k,u,c,ra)$, fix a valuation $v=v_O$ containing the base field. If $v(a)\le1$ the result follows from the bound on $r$. In the other branch the identity

$$
ra^{d+1}=-\sum_{i<d}P_i(u)a^{i+1}
$$

and $v(a)\ge1$ imply

$$
v(ra)v(a)^d\le h_u(O)^c v(a)^d.
$$

The factor $v(a)^d$ is positive, so cancellation gives the bound. The source uses this argument rather than bounding $v(a)$ by itself; the multiplier must be in $k(u)$ so that multiplication by it preserves simple field generation. Compare [reading `lead`](../../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L65-L93).

**The finite-dimensional space behind the trace-height estimate.** We next use the hypotheses of [P.M63374 92–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L92-L143): $[K:F_0]\le s$, a primitive element $`b`$ of $K/F_0$ with $H(k,z,c',b)$, and the valuation-to-degree input. That input implies that any element of $F_0$ satisfying $H(k,z,h,-)$ equals a polynomial evaluation at $z$ of degree at most $h$; the proof treats a zero element and an empty coordinate set separately before invoking the input at second exponent zero.

In the proof of `v800205`, choose the power basis $1,b,\dots,b^{d-1}$ of $K/F_0$, where $d=[K:F_0]$. The $k$-linear map

$$
T(a)=\bigl(\operatorname{Tr}_{K/F_0}(ab^i)\bigr)_{0\le i<d}
$$

takes values in $F_0^d$ (in Lean the coordinates are embedded in $`K`$). It has zero kernel by nondegeneracy of the trace pairing: if the trace against every power-basis vector vanishes, it vanishes against every element of $`K`$, hence $a=0$. The characteristic-zero hypothesis is used for this pairing.

For $`a`$ satisfying $H(k,z,c,a)$, the product $ab^i$ satisfies the height condition with exponent $h=c+c's$ since $i<d\le s$. To bound its trace the proof uses the minimal-polynomial coefficient estimate in [P.M82018 58–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L58-L76). If $m_a(X)$ denotes the minimal polynomial of the element under consideration, of degree $r$, this gives

$$
v_O((m_a)_j)\le h_z(O)^{h(r-j)}
$$

for $j\le r$. In particular the next-to-leading coefficient has height exponent at most $h$.
The trace is the negative of this coefficient multiplied by $[K:F_0(a)]$, with $`a`$ here denoting the element whose trace is taken. That positive integer has valuation at most one in every valuation ring. Thus the trace has height exponent $h$, and because it belongs to $F_0$, it is a polynomial in $z$ of degree at most $h$.

All these trace values therefore lie in the $k$-span of the evaluations of the exponent box with each exponent at most $c+c's$. This span has dimension at most $(c+c's+1)^{|\iota|}$, where $\iota$ indexes $z$. The product of $d$ copies has dimension at most $s(c+c's+1)^{|\iota|}$. Applying the injective trace map to any finite independent family $(a_\lambda)$ of height exponent $`c`$ proves

```math
|\{\lambda\}|\le s(c+c's+1)^{|\iota|}.
```

This uses the span of the whole exponent box as an upper bound, rather than asserting that its monomials all have total degree at most $c+c's$. See [reading `card_linear_independent_height_le`](../../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L119-L148).

**Producing the conjugate fields without assuming the ratios are fixed.** The trace-descent lemma [P.M67306 30–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M67306.lean#L30-L107) uses the finite set $A$ of embeddings of $\Omega(\omega)$ in its algebraic closure $F$ over $\Omega$. Extend each embedding to $F$, and then use the supplied extension property to obtain $\alpha_a:L\to L$ fixing $j(R)$. Put $\rho_a=a(\omega)\in F$. The $\rho_a$ are pairwise distinct by extensionality on the power basis of the simple extension. Their images in $L$ are roots of the given nonzero polynomial; hence $|A|\le s$.
For any $x\in\Omega(j(R),\omega)=j(R)(\omega)$, express $x$ as a polynomial in $\omega$ with coefficients in $j(R)$; this is possible since $\omega$ is algebraic. For a term $j(r)\omega^\ell$,

$$
\sum_{a\in A}\alpha_a(j(r)\omega^\ell)
=j(r)\sum_{a\in A}\rho_a^\ell
=j(r)\operatorname{Tr}_{\Omega(\omega)/\Omega}(\omega^\ell)
$$

with the indicated embeddings into $L$. This belongs to $j(R)$. By linearity the same holds for $x$. In particular this proves the existence of $c_{i,m}\in R$ for the elements $\omega^m w_i$ used in the assembly; it does not require a prior trace map from all of $L$ to $R$.

For each $b\in A$, use the Lagrange interpolation polynomial $\ell_b\in F[T]$ with values $\ell_b(\rho_a)=\delta_{ab}$. Its degree is $|A|-1<s$. Inserting the sums defining the trace generators into

```math
\sum_{m=0}^{s-1}[\ell_b]_m\,j(c_{i,m})
=\sum_{a\in A}\ell_b(\rho_a)\alpha_a(w_i)
=\alpha_b(w_i)
```

gives the necessary membership in the $F$-linear span of the images of the trace generators. Terms beyond the degree of $\ell_b$ are zero, not additional conjugates.

For the field equality, one inclusion follows by induction on the field generated by the $w_i$ over $F$: the conjugate maps send $F$ into $F$ and each conjugated generator belongs to that span. For the reverse inclusion, every summand of $j(c_{i,m})$ is the image under some $\alpha_a$ of an element $\omega^m w_i$ of $F(w)$, hence belongs to the compositum of the conjugate fields. Adjoining all the trace generators over $\Omega$ and then extending to $F$ gives the same compositum.

If all $c_{i,m}$ were algebraic over $\Omega$, each $j(c_{i,m})$ would be integral over $F$, and the interpolation formula would make $\alpha_b(w_i)$ integral over $F$ for the embedding corresponding to the canonical inclusion of $\Omega(\omega)$. Transitivity of integrality through $F/\Omega$, followed by reflection through the injective map $\alpha_b$, shows $w_i$ algebraic over $\Omega$ and then over $F$. Since $F$ is algebraically closed, this contradicts nontriviality of $F(w)$. This gives a nonalgebraic trace generator, the precise input needed for positive relative transcendence degree. See [reading `exists_conjugates_and_generators`](../../Edition/P/UniformPoints/E/EmbeddingInvarianceAndConjugateFields.lean#L35-L112).

## Extracting a bounded-degree basis witness from graded sections

The algebraicity-to-witness input w485410 is the result assembled in [P.M26442 6–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26442.lean#L6-L14).
Work in characteristic zero with the given finite transcendence bases and dual derivation frames on $`K`$ and $M=K(y)$. The six inputs of the assembly are supplied at [P.M22716 66–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L66-L67).
In dimension zero the proof applies this input directly ([P.M17768 39–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M17768.lean#L39-L43)). In positive dimension it first transfers a box to the whole field $M$ ([P.M17768 52–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M17768.lean#L52-L55)).
It says that if the weights are positive and the field $M=K(y)$ is algebraic over the field generated by the truncated graded section space of cutoff $`c`$, then there is a basis witness of degree at most

$$
2(1+(n+1)c),\qquad n=|\sigma|.
$$

Concretely, a [basis witness](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L17-L18) consists of a positive degree $m$, a transcendence basis $z'$ of $K/k$ and $g\ne 0$ with $`g`$ and every $g z'_i$ in $R_m$.
The main argument is v537254 in [P.M08700 141–223](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L141-L223).
It uses an integer relation among logarithmic derivatives to produce a valuation at which the claimed control of a monomial becomes impossible.
The valuation is constructed for a particular derivation; it is not chosen arbitrarily among the valuations defining the original section space.

### Derivations and a valuation adapted to a logarithmic relation

Fix a derivation $\delta$ of $M$ over $k$.
The preliminary lemma v159054 in [P.M08700 8–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L8-L16) applies to any characteristic-zero coefficient field $F$ mapping to $M$ on which $\delta$ vanishes.
If $\delta(f)\ne0$, then $f$ is transcendental over $F$.
For a polynomial $P\in F[T]$, the chain-rule identity is

$$
\delta(P(f))=P'(f)\delta(f).
$$

The source proves it by polynomial induction on sums and monomials.
On a monomial the derivative of its coefficient vanishes by the hypothesis on $F$, leaving the power rule.
If $f$ were algebraic, apply the identity to its minimal polynomial.
That polynomial is irreducible and separable in characteristic zero.
Its derivative does not vanish at $f$.
The left side is $\delta(0)=0$ and the right side is a product of two nonzero elements, a contradiction.
This proof also works when $F$ is the field of constants of $\delta$, not just the original base $k$.

The logarithmic derivative rules in [P.M08700 17–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L17-L25) concern nonzero elements.
They give

$$
\frac{\delta(ab)}{ab}=\frac{\delta a}{a}+\frac{\delta b}{b},
\qquad
\frac{\delta(a^m)}{a^m}=m\frac{\delta a}{a}\quad(m\in\mathbb Z).
$$

The first follows from Leibniz and cancellation of the two nonzero denominators.
The second uses the integer-power derivative rule, so negative exponents are permitted.
Inducting over a finite set and applying the product rule gives the logarithmic derivative of a finite product as the sum.
The empty product has logarithmic derivative zero.
These rules are invoked for integer Laurent monomials in the valuation obstruction.

The lemma v233583, [P.M08700 46–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L46-L98), starts with a derivation frame $`E`$ on $M/k$, a coordinate tuple $\xi$ with nonzero entries and nonzero determinant $\Delta_E(\xi)$, and integers $a_i$ such that
$\delta(\xi_i)/\xi_i=a_i$.
Choose an index $`j`$ with $a_j\ne0$ and an integer $s$.
The goal is to find a relative discrete valuation ring $O$ and uniformizer $\pi$ such that every nonzero $f$ with $\delta(f)/f=r\in\mathbb Z$ satisfies

$$
r\ne0\ \Longrightarrow\ v_O(f)\ne1,\qquad
r=s\ \Longrightarrow\ 1\le v_O(f).
$$

In addition, for every tuple $u$ in $O$ the desired determinant bound is

```math
v_O(\Delta_E(u))\le
v_O(\pi)\,v_O\left(\frac{\Delta_E(\xi)}{\prod_i\xi_i}\right).
```

The sign of $s$ is arbitrary; it determines a sign in the integer matrix construction.

Replace row $`j`$ of the identity matrix by the row $a=(a_i)$, obtaining an integer matrix $B$.
Its determinant is $a_j$ by the Cramer identity for the identity matrix.
Choose $`\epsilon\in\{1,-1\}`$ such that $s\epsilon a_j\le0$.
Let $N=\epsilon\operatorname{adj}(B)$ and $b=\epsilon a_j$.
Then $\det N\ne0$, $b\ne0$ and $sb\le0$.
The $`j`$th row of $B\operatorname{adj}(B)=(\det B)I$ gives

```math
\sum_l N_{li}a_l=
\begin{cases}b&i=j,\\0&i\ne j.\end{cases}
```

Define $\eta_i=\prod_l\xi_l^{N_{li}}$.
These are nonzero because each $\xi_l$ is nonzero, including for negative exponents.
For any derivation $d$ over $k$, the logarithmic rules give

$$
\frac{d\eta_i}{\eta_i}=\sum_l N_{li}\frac{d\xi_l}{\xi_l}.
$$

In particular $\delta(\eta_j)/\eta_j=b$ and $\delta(\eta_i)=0$ for $i\ne j$.
Multiplying the matrix of logarithmic derivatives by $`N`$ and restoring the coordinate factors gives

$$
\Delta_E(\eta)
=\left(\prod_i\eta_i\right)
  \frac{\Delta_E(\xi)}{\prod_i\xi_i}\det N.
$$

Each factor is nonzero; the integer determinant stays nonzero in characteristic zero.
The Jacobian criterion for a dual derivation frame therefore shows that $\eta$ is a transcendence basis over $k$.
It is this basis, rather than the original $\xi$, that is adapted to the valuation.

The kernel of $\delta$ is an intermediate field $F$ of $M/k$.
The source constructs it using the sum, product and inverse derivative rules and vanishing on the image of $k$.
The lemma above makes $\eta_j$ transcendental over $F$, since $\delta(\eta_j)=b\eta_j\ne0$.
Apply the valuation-ring existence result w609828 to evaluation of $F[T]$ at $\eta_j$ and the prime element $`T`$.
The ring obtained has $v_O(\eta_j)<1$.
For any nonzero constant $f$ of $\delta$, use the nonzero constant polynomial with value $f$.
It is not divisible by $`T`$, giving $v_O(f)=1$.
In particular all $\eta_i$ for $i\ne j$ have valuation one.
More generally any nonzero polynomial in those coordinates over $k$ has valuation one, because its derivative is zero.
The nonvanishing of the polynomial evaluation follows from independence of the basis $\eta$.
These are exactly the conditions of the adapted-basis input w866873 for $\eta$ and index $`j`$.
It supplies the relative discrete valuation condition, a uniformizer $\pi$, and the local determinant comparison for a derivation frame dual to $\eta$.

For nonzero $f$ with logarithmic derivative $r$, the element $f^b\eta_j^{-r}$ has logarithmic derivative zero.
Its valuation is therefore one.
Consequently

$$
v_O(f)^b=v_O(\eta_j)^r.
$$

If $v_O(f)=1$, this equality forces $r=0$ because $0<v_O(\eta_j)<1$.
If $r=s$ and $v_O(f)<1$, raise the equality to the integer power $`b`$.
The left side is strictly below one, since $b^2>0$.
The right side is at least one because $sb\le0$.
This contradiction proves the second valuation assertion.
For the determinant assertion, choose the dual frame to $\eta$ and apply the local adapted-basis comparison to a tuple in $O$.
After change back to $`E`$, use the displayed determinant identity.
All factors $\eta_i$ except $\eta_j$ have valuation one, as does the nonzero integer determinant $\det N$.
For an integral tuple $u$, the adapted-basis comparison gives $v_O(\eta_j\Delta_{\rm dual}(u))<1$ ([P.M32657 44–45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L44-L45)). By the definition of a uniformizer, this value is at most $v_O(\pi)$ ([P.M32657 24–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L24-L25), [P.M08700 95–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L95-L98)).
This gives the stated determinant bound with exactly one factor $v_O(\pi)$.
It is not a bound by a power depending on the integer entries of $`N`$.

### Coefficients in the rational-function extension

For the main argument consider the tower $k\subset K\subset M=K(y)$ with the frames $`D`$ dual to $z$ and $`E`$ dual to $(y,z)$.
The compatibility lemma w568829 in [P.M08700 119–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L119-L127) computes $E_s$ on the image of $g\in K$:

$$
E_{\mathrm{none}}(\iota(g))=0,\qquad
E_{\mathrm{some}(j)}(\iota(g))=\iota(D_jg).
$$

It expands a derivation on the image of $`K`$ in the dual basis and uses the matrix of coordinate evaluations of $`E`$.
Also $E_{\mathrm{none}}(y)=1$.
Applying v159054 to this derivation shows that $y$ is transcendental over $`K`$.
The nonzero derivative of $y$ is why the field of coefficients can be taken to be $`K`$.

The coefficient-recovery lemma v804236 in [P.M08700 101–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L101-L113) concerns any family $R_a$ of $k$-submodules of $`K`$.
Let

```math
W_c=\operatorname{span}_k\{\iota(g)y^a:a\le c,\ g\in R_a\}.
```

If $\iota(g)y^m\in W_c$, then $g\in R_m$.
To see this, prove by induction on span membership that every element of $W_c$ is the value of a polynomial over $`K`$ whose coefficient at degree $m$ belongs to $R_m$.
For a generator use a single monomial; its coefficient is the given $`g`$ if its degree equals $m$, and zero otherwise.
For zero use the zero polynomial.
For addition use the sum of the polynomial representatives and add their coefficients.
For scalar multiplication use the image of the scalar in $`K`$ and closure of $R_m$ under the original $k$-scalar multiplication.
The resulting polynomial evaluating to $\iota(g)y^m$ must be the monomial of degree $m$ with coefficient $`g`$, by injectivity of evaluation at the transcendental $y$.
Hence its coefficient belongs to $R_m$ as claimed.
This argument does not require that the family $R_a$ be nested.

The auxiliary lemma v447657, [P.M08700 26–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L26-L36), assumes a discrete valuation ring $I$ in which $y^{-1}$ is a uniformizer.
Every $f\in M$ then has $v_I(f)\le v_I(y)^h$ for some natural $h$.
If $f\in I$, take $h=0$.
Otherwise $f\ne0$ and $f^{-1}\in I$.
Choose an irreducible of the discrete valuation ring; $f^{-1}$ is associated to a nonnegative power of it.
The irreducible divides $y^{-1}$ since the latter belongs to the maximal ideal.
Its power associated to $f^{-1}$ thus divides the corresponding power of $y^{-1}$.
There is a $u\in I$ with $y^{-h}=f^{-1}u$, so $f=uy^h$.
Since $v_I(u)\le1$, this gives the required bound.
This is the argument used to recover a coefficient from integrality at all the other valuations without imposing a specified bound at $I$.

The determinant calculation w059037 in [P.M08700 128–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L128-L140) will be used twice.
Suppose each $f_i=\iota(g_i)y^{a_i}$, with $`i`$ in $\operatorname{Option}(\sigma)$.
The row indexed by none in the derivation matrix becomes, after multiplication by $y$, the row with entries $y^{a_i}\iota(a_i g_i)$.
Each row indexed by some $`j`$ already has entries $y^{a_i}\iota(D_jg_i)$.
Factor out $y^{a_i}$ from each coordinate column.
Taking determinants and commuting the embedding with the remaining determinant gives some $G\in K$ such that

$$
y^2\Delta_E(f)=\iota(G)y^{1+\sum_i a_i}.
$$

The extra exponent one comes from multiplying only the none row by $y$, then multiplying by a further $y$ to obtain the prescribed $y^2$ normalization.
The identity includes the case $a_i=0$; in that case the none-row entry is zero.
No negative exponent of a polynomial monomial is required in this calculation.

### The determinant and its logarithmic derivatives belong to one degree

In [P.M08700 141–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L141-L168), the assumptions are the valuation bound for degree-one determinants at all $O$ in a family $\mathcal V$ and the membership equivalence

$$
g\in R_a\quad\Longleftrightarrow\quad
\iota(g)y^a\in O\quad\text{for all }O\in\mathcal V.
$$

The determinant bound says that $y^2\Delta_E(u)\in O$ whenever all coordinates of $u$ belong to $O$.
Indeed the valuation of the determinant is bounded by $v_O(y^{-2})$ and multiplication by $y^2$ cancels this bound.
Assume $M$ is algebraic over the field generated by $W_c$.
The field generated by the span has the same algebraicity consequence as the field generated by its original monomial generators.
The transcendence-basis extraction theorem therefore chooses a basis $\xi$ of $M/k$ among those monomial generators.
The existing basis $(y,z)$ supplies its cardinality $n+1$; reindex $\xi$ by the same option type.
Write

$$
\xi_i=\iota(g_i)y^{a_i},\qquad a_i\le c,\quad g_i\in R_{a_i}.
$$

Choose the dual derivation frame $\Delta$ for $\xi$.
The determinant $\Delta_E(\xi)$ is nonzero by frame comparison.
Every $\xi_i$ is nonzero by algebraic independence.
Define $J=y^2\Delta_E(\xi)$ and $A=1+\sum_i a_i$.
The determinant calculation gives $J=\iota(G)y^A$.
Also $J\ne0$ because $y$ and the determinant are nonzero.
Each $\xi_i$ is integral at all $O\in\mathcal V$, by the membership equivalence.
Thus $J$ is integral at all those valuations as well.
It follows that

$$
G^2\in R_{2A},\qquad G^2\ne0,
$$

using $J^2=\iota(G^2)y^{2A}$ and the reverse membership equivalence.
This immediately supplies a nonzero element at the target degree $2A$.
The bound on the degree follows from the sum of the $n+1$ exponents, each at most $`c`$.

For each coordinate $`i`$, replace $\xi_i$ by $J$ while keeping the other coordinates fixed.
The determinant transformation from $`E`$ to the dual frame $\Delta$ and the Cramer identity for the identity matrix give

$$
y^2\Delta_E(\xi[i\leftarrow J])=J\Delta_i J.
$$

The replaced tuple is again a tuple of monomials; its exponent family is $`a`$ with $a_i$ replaced by $A$.
Apply the determinant calculation to it, obtaining a coefficient $H_i\in K$.
Multiplication by $\xi_i$ adds the exponent $a_i$.
The exponent after this multiplication is

$$
a_i+1+\sum_l a[i\leftarrow A]_l=2A.
$$

This follows by splitting off the $`i`$th summand in the original sum and substituting the definition of $A$.
Therefore

$$
\xi_iJ\Delta_iJ=\iota(g_iH_i)y^{2A}.
$$

All entries of the replaced tuple are integral at every $O\in\mathcal V$, including $J$.
The same determinant integrality assertion and multiplication by $\xi_i$ show that $g_iH_i\in R_{2A}$.
Dividing by the earlier expression for $J^2$ gives

$$
\gamma_i=\frac{\xi_i\Delta_iJ}{J}=\iota(g_iH_i/G^2).
$$

The division is justified by $J\ne0$ and $G^2\ne0$.
Thus every $\gamma_i$ is the image of a ratio of two elements of the single space $R_{2A}$, not a ratio involving coefficients from different degrees.
These calculations are the proof in [P.M08700 170–189](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L170-L189).

### Contradiction if the ratio field has insufficient transcendence degree

Let $S$ be the ratios of elements of $R_{2A}$ and suppose $`K`$ is not algebraic over $k(S)$.
The tower lemma w399479, [P.M08700 37–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L37-L44), shows that any coefficient field mapping compatibly to $k(S)$ has extension transcendence degree at least two in $M$.
Indeed $K/k(S)$ has positive transcendence degree, and so does $M/K$ because $y$ is transcendental.
The tower formula adds these two positive contributions.
By v224196 (lines 115–118), the field generated by $\gamma$ maps to $k(S)$ using the preceding inclusion of its generators in the image of $S$.
The field embedding is obtained by the equivalence with the image of the intermediate field under $\iota$.
Consequently

$$
2\le\operatorname{trdeg}_{k(\gamma)}M.
$$

The integer-relation input w246220 is the conclusion of the original theorem w059844 in P.M06180, specialized in P.M30658 6.
It provides integers $b_i$, not all zero, and an integer $s$ with
$\sum_i b_i\gamma_i=s$, and with $b_i=0$ at a prescribed index.
The choice of that index in v537254 matters.
There must be an index $`i`$ with $a_i>0$.
Otherwise every $\xi_i$ belongs to the image of $`K`$, and the none row of its $`E`$-derivation matrix would vanish.
That contradicts the nonzero determinant.
Prescribe this $`i`$ as the index at which the integer-relation coefficient is zero.
Choose another index $`j`$ with $b_j\ne0$.

Define the derivation

$$
\theta=\sum_l b_l\xi_l\Delta_l .
$$

It is a derivation over $k$ since derivations form an $M$-module.
Duality gives $\theta(\xi_l)/\xi_l=b_l$.
The integer relation gives $\theta(J)/J=s$.
All these denominators are nonzero.
Set

$$
Q=\prod_l\xi_l/J,\qquad X=\xi_i Q^{a_i},\qquad
r=b_i+a_i(\sum_l b_l-s).
$$

By the logarithmic derivative rules $\theta(X)/X=r$.
Apply v233583 to $\theta,\xi,b$, with the chosen nonzero index $`j`$ and sign parameter $r$.
Its valuation $O$ and uniformizer $\pi$ satisfy $v_O(X)\ge1$.
They also satisfy the determinant bound for tuples of elements of $O$ obtained in that lemma.

Consider the nonzero element $\xi_j^{a_i}\xi_i^{-a_j}$.
Its logarithmic derivative under $\theta$ is $a_i b_j-a_j b_i=a_i b_j\ne0$.
Thus its valuation is not one.
The powers of $y$ cancel in this expression, giving

$$
\xi_j^{a_i}\xi_i^{-a_j}
=\iota(g_j^{a_i}/g_i^{a_j}).
$$

Hence $O$ cannot contain the entire image of $`K`$.
If it did, this nonzero element and its inverse would both belong to $O$, forcing valuation one.
The valuation found by the logarithmic argument is therefore in the precise class where the lifted local section bound hc is applicable.

Use hc at positive degree $a_i$ with coefficient $g_i\in R_{a_i}$.
The weight used there is the constant $a_i$; its ceiling division at this degree equals one.
The local bound gives a tuple $u$ of elements of $O$ such that

$$
v_O\bigl(\xi_i y^{-2a_i}\pi^{a_i-1}\bigr)
\le v_O(\Delta_E(u))^{a_i}.
$$

Insert the determinant bound from v233583.
Write $L=\Delta_E(\xi)/\prod_l\xi_l$, which is nonzero.
The right side is at most $v_O(\pi)^{a_i}v_O(L)^{a_i}$.
The identity $y^{-2}=QL$ follows from $J=y^2\Delta_E(\xi)$.
Substitute this identity on the left.
Cancel $v_O(L)^{a_i}$ and $v_O(\pi)^{a_i-1}$, both positive.
Since $a_i>0$, the remaining bound is

$$
v_O(X)\le v_O(\pi)<1.
$$

This contradicts the earlier $v_O(X)\ge1$.
This is the exact sign contradiction in [P.M08700 190–223](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M08700.lean#L190-L223).
It proves that $`K`$ is algebraic over $k(S)$.
Together with $G^2\in R_{2A}$ and the degree bound, v537254 returns a positive degree $m=2A$ at most $2(1+(n+1)c)$ with $R_m\ne 0$ and $`K`$ algebraic over the field generated over $k$ by ratios of sections of $R_m$.

### Supplying the hypotheses for the weighted-section spaces

The final assembly [P.M26442 6–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26442.lean#L6-L14) sets $R_a=w608293(D,\mu,a)$.
The input w867926 supplies a family $\mathcal V$ and a distinguished relative discrete valuation ring $I$ with uniformizer $y^{-1}$.
It describes $W_c$ by integrality at every $O\in\mathcal V$ together with the bound $v_I(f)\le v_I(y)^c$.
At each of these valuations it also supplies the degree-one determinant bound used above.
For $g\in R_a$, the monomial $\iota(g)y^a$ belongs to $W_a$ by definition, giving integrality at every $O\in\mathcal V$.
Conversely assume that monomial is integral at every $O\in\mathcal V$.
Apply v447657 to choose a cutoff $h$ giving the missing bound at $I$.
The description then places the monomial in $W_h$.
Coefficient recovery v804236, using the transcendence of $y$, gives $g\in R_a$.
This proves both directions of the required membership equivalence, including the direction that has no original cutoff at $I$.

Because all weights $\mu(O)$ are positive, w605964 sends every section of positive degree $w$ to uniform level control at that degree.
The first part of w031809 sends this to the lifted local bound at all relative valuations of $M$ not containing the image of $`K`$, with twist factor $(y^2)^{-w}$ and constant weight $w$.
The integer relation w246220 supplies the relation in the proof, and the original adapted-basis theorem supplies the valuation comparison.
Apply v537254 with these inputs.
Its output is a positive degree, a nonzero section space and algebraicity of $`K`$ over the field generated by its ratios.
The last clause of the first conjunction in w605964 converts exactly those three properties into $L_m(D,\mu)$.
Thus w485410 follows with the stated bound, without assuming that the ratio field is already equal to $`K`$.
This is the input used in the box-degree theorem w018890.

See [the logarithmic derivative and valuation argument](../../Edition/P/UniformPoints/L/LogDerivativesAndGradedCoefficients.lean#L13-L103),
[coefficient recovery and the determinant identity](../../Edition/P/UniformPoints/L/LogDerivativesAndGradedCoefficients.lean#L106-L145),
[the graded section criterion](../../Edition/P/UniformPoints/L/LogDerivativesAndGradedCoefficients.lean#L146-L228),
[the integer relation input](../../Edition/P/UniformPoints/I/IntegerRelationCriterion.lean#L10-L12),
and [the weighted-section assembly](../../Edition/P/UniformPoints/G/GradedValuationCriteriaAssembly.lean#L11-L19).

---

Previous · [Logarithmic residues and descent](LogResidues.md)

Next · [Determinant ratios and graded spans](DeterminantRatios.md)
