# Lifting residue sections

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Lifting powers of residue sections through a rational variable

The residue-power lifting theorem w745613 is stated in [P.M61470 89–96](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L89-L96).
Its proof is ext in [P.M52633 79–87](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M52633.lean#L79-L87), using the general construction v537254 of that module.
The construction obtains a fixed nonzero residue coefficient and a fixed additive degree shift that work for all powers of a finite span of residue elements.
It introduces one independent rational variable on each side of a residue map and then extracts a polynomial coefficient to return to the original residue field.
This is the input to the lower-dimensional section argument, rather than the later degree-compression theorem.

### The original residue-image spaces

Let $k\subseteq L$ and let $O$ be a valuation subring of $L$, with the surjective local map $\phi:O\to S$ and the given compatibility with $k$.
Write $u$ for the finite transcendence basis of $L/k$, $E$ for its dual frame, and $i$ for the distinguished index.
The adaptedness and uniformizer assumptions are those in w309057.
Set $\pi=u_i$.
The residue coordinates $v$ are indexed by a finite type equivalent to the indices of $u$ other than $i$.
They carry the dual frame $\Delta$ over $k$.
Write $R_a=w608293(E,\mu,a)$ for the section submodule, and use the residue-image notation

```math
B_a=\{\phi(\pi^a g):g\in R_a,\ \pi^ag\in O\}.
```

This is precisely w398963, where membership in the domain of $\phi$ is part of the image construction.
The weight at $O$ is assumed to be zero in w745613.

There are positive natural numbers $w,m$ and finite tuples $b,g$ of elements of $S$.
The tuple $b$ is not the zero function.
Every $b_j$ belongs to $B_w$ and satisfies the degree-$`w`$ bound w345036 for the frame $\Delta$.
The predicate w194778 means that the ratios of the entries of $b$ generate $S$ over $k$ as a field.
There is a nonzero $c_0\in B_{w+1}$.
The elements $g_j$ belong to the degree-$`m`$ section submodule for $\Delta$ and the weights w841755 attached to $w,b$.
Finally $k$ is finitely generated over the fixed algebraic-number base w687479.
The conclusion chooses $c\ne0$ in $S$ and a natural number $`a`$ such that

```math
\forall J\ \forall p\in(\operatorname{span}_k\operatorname{range}g)^J,\qquad
cp\in B_{a+mJ}.
```

There is no degree bound on $`a`$ in this theorem.
Its point is that neither $`a`$ nor $c$ depends on $J$ or on the element $p$ of the span power.

The general proof v537254 uses an abstract family $R_a$ of submodules of $L$ instead of these section submodules.
It assumes that $\pi^a R_a\subseteq O$ for all $`a`$.
Its other assumption on $R_a$ is the valuation-intersection description for the span obtained by adjoining a rational variable.
The final application verifies those two assumptions using the zero weight and the theorem w867926.
We follow the helpers establishing the rational-variable construction before making this final specialization.

### Residue compatibility and adapted coordinates

The relation rel is defined in [P.M26354 12–32](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L12-L32).
For a field element $f\in L$ and a prospective residue $r\in S$, it means that $f\in O$ with $\phi(f)=r$.
The domain membership cannot be omitted just because the residue field is defined.
The relation is preserved by addition, multiplication and negation because the corresponding elements of $O$ stay in $O$ and $\phi$ is a ring map.
The related pairs $(0,0)$ and $(1,1)$ provide the empty-sum and empty-product cases.
The finite-product statement follows by induction on the finite set using multiplicativity.
Taking the finite product of a constant pair gives compatibility with natural powers.
Two residues of the same element are equal by rel.w145165.
These facts allow the proof to compare independently constructed residue representatives.

If $\phi$ is local and $r\ne0$, then a related element $f$ has intrinsic value one by rel.val.
Indeed its image is a unit, and a local map reflects units.
In particular $f$ is nonzero and its inverse belongs to $O$.
The residue of that inverse is $r^{-1}$, since multiplication by $f$ and uniqueness of the residue identify the product with one.
This is rel.v308409, which is used when choosing denominators with nonzero residue.
The image lemma w943880 rewrites membership in the residue image of a set as the existence of an element in that set related to the given residue.
It retains the integrality requirement through rel.

In [P.M26354 34–47](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L34-L47), w553883 gives a criterion for adaptedness.
Assume $u$ is a transcendence basis over $k$, its distinguished element has value strictly below one, and the other coordinates have residues forming an algebraically independent tuple $v$ over $k$.
Let $\varepsilon$ be the given equivalence between the nondistinguished indices and the residual index type.
To check the polynomial condition in w220459, take a nonzero polynomial $P$ whose variables exclude $i$.
It is the renaming of a polynomial $Q$ on the nondistinguished index type.
The renaming map is injective on the variables, and $Q=0$ would imply $P=0$.
Polynomial induction shows that the evaluation at the nondistinguished entries of $u$ is related to the evaluation of $Q$ at $v\circ\varepsilon$.
The constant step is the compatibility of the map with $k$.
The sum step uses rel.add, and the variable-product step uses rel.mul and the given coordinate residues.
The evaluated residue is nonzero by the algebraic independence of $v\circ\varepsilon$.
Therefore the value of the original polynomial evaluation is one by rel.val.
Together with the given basis and strict inequality for $u_i$, this is exactly w220459.
The criterion will be applied after adjoining both the rational variable and the coefficient-field basis.

### A common denominator with controlled degree

The height estimate w802162 in [P.M26354 49–58](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L49-L58) is valid in a single intrinsic valuation group.
Suppose $q_j\ne0$ and both $v_U(p_j)$ and $v_U(q_j)$ are at most $\gamma_j$ for all indices of a finite tuple.
Write $q=\prod_jq_j$.
The desired bound is

```math
v_U(q)\,H_{(p_j/q_j)_j}(U)\le\prod_j\gamma_j.
```

Here the height is the maximum of one and the supremum of the coordinate values.
The product $q$ is nonzero, so its value is positive.
The part of the maximum corresponding to one is bounded by multiplying the inequalities for the $q_j$.
For an individual coordinate $`j`$, cancel its denominator in the product $q(p_j/q_j)$.
The resulting product has $p_j$ in the $`j`$th slot and $q_\ell$ in every other slot.
Its value is bounded by multiplying the inequality for $p_j$ and all the remaining denominator inequalities.
These two estimates bound the maximum as required.
The same argument works for an empty tuple, with products equal to one.

For the next construction fix a family $\mathcal V$ of valuation subrings and another valuation subring $I$ of the source field.
For $y$ satisfying $1\le v_I(y)$, use the predicate Le of [P.M26354 60–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L60-L61):

$$
L_c(f):\quad
f\in U\ \text{for all }U\in\mathcal V,\qquad
v_I(f)\le v_I(y)^c .
$$

These are different conditions, one for the whole family and one with a degree-dependent bound at $I$.
Monotonicity in $c$ follows from $1\le v_I(y)$.
The residue map in the denominator lemma can be any local map $\phi$ as above.
Let $A$ be the subset of the target field consisting of residues of elements satisfying $L_c$ for some natural $c$.
The proof den in [P.M26354 63–98](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L63-L98) first makes $A$ a subring.
If the degrees of two lifts are $c,c'$, their product satisfies the bound at $c+c'$ by multiplicativity.
Their sum satisfies the bound at the same degree by monotonicity and the valuation inequality for a sum.
Their negatives satisfy the same bound as the original lift.
The elements zero and one lift in degree zero.
The residue relation makes these statements into the corresponding subring properties.

Take a finite tuple $x$ in the subfield generated by $A$.
Each entry has a fraction expression with numerator and denominator in the ring $A$.
If the denominator in this expression is zero, the entry is zero by totalized division.
Use zero and one as its new numerator and denominator, both with degree zero.
Otherwise choose lifts $p_j,q_j$ of the numerator and denominator, respectively.
Their initial degrees may differ.
Replace both degrees by their sum, using monotonicity, and denote the common degree by $c_j$.
Write $r_j$ for the nonzero residue of $q_j$.
The element $q_j$ is nonzero and has value one at the domain ring of $\phi$.
By compatibility with inversion, $z_j=p_j/q_j$ belongs to that ring and has residue $x_j$.
Notice that this integrality does not assert that $z_j$ is integral at every $U\in\mathcal V$.

Choose

$$
e=\sum_j c_j,\qquad q=\prod_jq_j,\qquad r=\prod_jr_j.
$$

Then $r\ne0$ and $q$ is related to $r$.
The tuple of lifts $z_j$ and this one common multiplier have the following property for every $c,d$ and source element $F$.
Assume

$$
v_U(F)\le H_z(U)^d\quad(U\in\mathcal V),
\qquad v_I(F)\le v_I(y)^cH_z(I)^d.
$$

At a member $U$ of the family, apply w802162 with every $\gamma_j=1$ to the numerator and denominator lifts.
It gives $v_U(q)H_z(U)\le1$.
Raising to $d$ and multiplying by the bound for $F$ proves $q^dF\in U$.
At $I$, apply the same height estimate with $\gamma_j=v_I(y)^{c_j}$.
The product on the right becomes $v_I(y)^e$.
Now

$$
v_I(q^dF)\le v_I(y)^c\bigl(v_I(q)H_z(I)\bigr)^d
\le v_I(y)^{ed+c}.
$$

Thus $L_{ed+c}(q^dF)$ holds.
The lemma chooses $q,e$ before $c,d,F$ are supplied.
This order of quantifiers is used to obtain a common polynomial factor for every power in the final argument.
The denominator lemma does not require the residue $r$ itself to be a constant over the ground field.

See [the residue relation, adapted-coordinate criterion and common denominator](../../Edition/P/UniformPoints/R/ResidueLiftsInRationalExtensions.lean#L17-L103).

### Choosing the extended derivation frames

In the general construction there are field extensions $L\subseteq M$ and $S\subseteq S'$ with generators $X$ and $X'$ respectively.
Both generators are transcendental over their respective fields and generate the whole extension as a field.
A surjective local residue map $\phi':O'\to S'$ extends the related pairs for $\phi$ along the algebra maps.
It relates $X$ to $X'$.
The image of $\pi=u_i$ is a uniformizer of $O'$.
For the rest of the proof we omit the injective algebra maps from formulas in which their positions are determined by the field.

The preparatory lemmas in [P.M26354 103–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L103-L140) ensure that all the new frames have the required finite types.
From a finite generating set of a field extension, v795964 chooses a transcendence basis contained in that set.
It uses algebraicity over the algebra generated by the set and the existence of a transcendence basis inside a generating set.
The chosen subset is finite and hence can be made a finite set.
Finite generation in towers is w844369, obtained by composing the two essentially finite type algebra structures.
Reindexing a transcendence basis along an equivalence preserves the property, as recorded by w200422.

For v439092, the singleton $X$ is a transcendence basis of $M/L$, since $X$ is transcendental and $L(X)=M$.
Adjoin this singleton to the old basis of $L/k$.
The composition theorem for transcendence bases gives a basis of $M/k$.
The reindexing lemma writes the result as the tuple indexed by $\operatorname{Option}(\sigma)$, with $X$ at none and $u_j$ at some $`j`$.
The extension $M/L$ is finitely generated by the singleton.
The same construction applies to $S'/S$.

The scaled variable $Y=\pi X$ is also transcendental and generates $M/L$.
Indeed $\pi\ne0$ and $X=\pi^{-1}Y$.
If $Y$ were algebraic over $L$, so would $X$ be.
The generation assertion follows from the same identity and the original generation by $X$.
This proves v081207.
It allows a frame dual to the basis $(Y,u)$ as well as one dual to $(X,u)$.
For a frame $D_1$ dual to $(X,u)$, w376662 gives

$$
J_{D_1}(Y,u)=\pi.
$$

The Jacobian matrix for the new tuple is the identity matrix with its column at none replaced.
By the Leibniz rule the entry in that column at none is $\pi$, since $D_{1,\mathrm{none}}X=1$ and $D_{1,\mathrm{none}}\pi=0$.
The remaining columns are unchanged by the dual-frame identities.
The determinant of the column-updated identity is the distinguished entry, giving the displayed value.
The determinant factor is $\pi$, not its inverse.

The combined construction w281695 is in [P.M26354 229–273](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L229-L273).
Write $k_0$ for the smaller coefficient base and $s$ for a finite transcendence basis of $k/k_0$.
In the application $k_0$ is w687479.
The bases over $k$ on the source side are $(X,u)$ and $(Y,u)$, and the basis over $k$ on the target side is $(X',v)$.
They are obtained using the preceding rational-extension lemmas.
Composition with the basis $s$ gives a basis $(s,X,u)$ of $M/k_0$ and a basis $(s,X',v)$ of $S'/k_0$.
In the formal index type for the target there is also an empty middle summand.
The equivalences of index types are used to put the bases in the order required by w981201.

The frame existence theorem gives $D_1$ dual to $(X,u)$ over $k$ and $D$ dual to $(Y,u)$ over $k$.
It gives $D'$ dual to $(X',v)$ over $k$.
Over $k_0$ it gives $E'$ dual to $(s,X,u)$ and $\Delta'$ dual to $(s,X',v)$.
The use of $X$ rather than $Y$ in the source frame over $k_0$ is essential.
The distinguished source coordinate in that larger frame is the old uniformizer $\pi$, not the new variable.
Deleting it leaves the coordinates $s$, $X$ and the nondistinguished $u_j$.
The map from the target index type to this deleted-index subtype sends the first block identically to the $s$ block.
It sends the constructor `none` of the Option block to the index of $X$.
It sends some $`j`$ to the old coordinate indexed by $\varepsilon^{-1}(j)$.
The excluded coordinate cannot occur because $\varepsilon^{-1}(j)$ is an element of the nondistinguished subtype.
The source proves bijectivity by the disjoint-sum cases, using the inverse of $\varepsilon$ in the last block.
Taking its inverse gives the equivalence needed for the residue frame.

The related pairs of these remaining source and target coordinates follow in three cases.
For a coefficient coordinate $s_b$, use compatibility of the two maps with $k$.
For the rational coordinate, use the given related pair $(X,X')$.
For an old nondistinguished coordinate, use the extension of the original related pair $(u_j,v_{\varepsilon(j)})$.
The target tuple is algebraically independent over $k_0$ by the basis construction.
Its source distinguished coordinate has value strictly below one by the uniformizer assumption on $O'$.
The criterion w553883 therefore proves adaptedness of $(s,X,u)$ at $O'$.
The maps on the smaller ground field agree by the scalar-tower identities.

There is one additional output of w281695, needed for the differential condition of the residual bigraded system.
Let $U$ be a discrete valuation subring of $M$ over $k$, with an upper bound $\Theta$ for the degree-one determinant test in the frame $D$.
Explicitly, every element $g$ satisfying w588642 for $D,U,1,g,1$ has value at most $v_U(\Theta)$.
Then $U$ is also over $k_0$.
For any element $g$ satisfying the degree-one determinant test for $E'$, the frame-restriction theorem w243048 gives the determinant test using $D_1$ over $k$.
This restriction deletes precisely the coefficient-field block.
The frame transformation from $D_1$ to $D$ multiplies the determinant by the factor $J_{D_1}(Y,u)=\pi$ just computed.
The defining test is an inequality against a determinant value, and the transformed inequality thus bounds $v_U(g)$ by $v_U(\pi)$ times the value of the determinant in the $D$ frame.
That determinant itself satisfies the $D$ degree-one test, using the transformed witness tuple.
Apply the assumed upper bound to it to obtain

$$
v_U(g)\le v_U(\pi\Theta).
$$

This is the last output of w281695.
It is a transfer of determinant bounds between frames, not a claim that every derivative individually satisfies the same inequality.
See [the rational-extension frame construction](../../Edition/P/UniformPoints/R/ResidueLiftsInRationalExtensions.lean#L234-L278).

### Integrality of lifts and generation by consecutive degrees

The integrality lemma v675756 in [P.M26354 141–156](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L141-L156) is used at the end to verify the abstract hypothesis on $R_a$.
For the original adapted tuple $u$ with uniformizer $\pi=u_i$, the adapted-basis theorem supplies the local determinant estimate at $O$.
It bounds the value of a Jacobian determinant for an integral witness tuple by one: the degree-one adapted estimate has the factor $v_O(\pi)$ on both sides of the relevant comparison, which cancels since it is positive.
Consequently w588642 for degree $`a`$ and bound one implies that its tested element has value at most one.
There cannot be a degree-one determinant test for every element of the field.
Otherwise apply it to $\pi^{-1}$, contradicting $v_O(\pi)<1$.
For a generator $g$ satisfying the stated twisted bound, set the weight to zero.
The twisting exponent then simplifies to $a-a\lceil/\rceil0=a$.
The preceding valuation estimate gives $\pi^ag\in O$.
Extend this from the generating set to its $k$-span by span induction.
The zero and sum cases use the ring properties of $O$.
The scalar case uses that $O$ contains the image of $k$.
This establishes the integrality of $\pi^a$ times any element of the section span.

The homogeneous power lemma w857491 of [P.M26354 158–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L158-L168) relates the original span powers to the powers of the scaled tuple.
For any $Y_0\in M$ and $p\in(\operatorname{span}_k\operatorname{range}g)^J$, it gives

```math
pY_0^J\in(\operatorname{span}_k(\{1\}\cup\operatorname{range}(g_jY_0)))^J
```

after the algebra map to $M$.
In degree zero, both submodule powers are the scalar submodule and the multiplier is one.
The induction respects sums by distributivity.
In the product step, multiplication by $Y_0$ sends each original generator to the new span.
It sends every element of the original span to that new span by linearity.
Multiply this membership by the induction membership of the remaining factors.
The product rule for submodule powers and the identity $Y_0^{J+1}=Y_0Y_0^J$ prove the successor claim.
This is why the later application uses the full span powers, not just individual products of the tuple entries.

The field-generation lemma gen in [P.M26354 169–185](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L169-L185) explains the use of two consecutive degrees.
Let a subfield $F$ of $S'$ contain the image of $k$, every $b_j(X')^w$, and $c_0(X')^{w+1}$.
The ratio of two scaled entries equals the ratio $b_j/b_{j'}$ because $X'\ne0$.
This uses the totalized field division, including the case of a zero denominator entry.
Since the ratios of $b$ generate $S/k$, the whole image of $S$ belongs to $F$.
Choose one nonzero entry $b_j$, using that the tuple is not the zero function.
Then

$$
X'=\frac{c_0(X')^{w+1}b_j}{b_j(X')^w c_0}
$$

belongs to $F$.
The denominator is nonzero by the chosen entry, $c_0\ne0$ and the transcendence of $X'$.
Since $S(X')=S'$, this proves $F=S'$.
The existence of the nonzero residue in degree $w+1$ is used for this exact step.
Generation by the degree-$`w`$ entries alone is not what the proof invokes.

### Coefficient recovery for the extended residue map

The compatibility lemma v454453 in [P.M26354 191–199](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L191-L199) states that a related pair $(\pi^ag,r)$ gives the related pair

$$
\bigl(g(\pi X)^a,\ r(X')^a\bigr)
$$

under $\phi'$.
Indeed extension of the residue map gives the first factor, and the $`a`$th power of the related pair $(X,X')$ gives the second.
The scalar-tower identities ensure the same convention for elements of $k$ on both sides.
The equality of the source products is just multiplicativity of the algebra map and the power of a product.

Assume now $\pi^a R_a\subseteq O$ for all $`a`$, as in the general theorem.
The coefficient-recovery lemma w455305 in [P.M26354 201–227](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L201-L227) applies to any element $F$ of the span

```math
\operatorname{span}_k\{g(\pi X)^a:a\le e,\ g\in R_a\}.
```

It constructs a polynomial $P\in S[T]$ whose evaluation $P(X')$ is related to $F$ by $\phi'$.
For every natural $`a`$, the coefficient $P_a$ has a representative $\pi^ag_a$ with $g_a\in R_a$ and $\phi(\pi^ag_a)=P_a$.
The coefficient assertion is for all $`a`$, not only for the upper endpoint $e$.
The proof does not need to assert a degree bound on the recovered polynomial as part of its conclusion.

The generator case of span induction has $F=g(\pi X)^a$.
Take the monomial of exponent $`a`$ whose coefficient is $\phi(\pi^ag)$.
The evaluation compatibility is v454453.
The coefficient at $`a`$ has the prescribed representative $g$.
Every other coefficient is zero and has representative $0\in R_{a'}$.
The zero element of the span has the zero polynomial with the same zero representatives.
For the sum of two elements, take the sum of their polynomials.
At any index, the sum of the two coefficient representatives belongs to the same submodule $R_a$.
The residue of the sum equals the sum of the polynomial coefficients by rel.add.
For scalar multiplication by $d\in k$, multiply the polynomial by the constant polynomial with coefficient $d$ mapped into $S$.
Its evaluation is related to the scalar multiple because the residue map respects $k$.
At each index the scalar multiple of the previous representative belongs to $R_a$ and gives the new coefficient.
This completes the induction with the representatives at all indices tracked separately.
See [coefficient recovery in the reading edition](../../Edition/P/UniformPoints/R/ResidueLiftsInRationalExtensions.lean#L196-L232).

### Applying the bigraded power theorem in the rational extension

We now follow v537254 in [P.M52633 10–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M52633.lean#L10-L77).
Its hypotheses include the abstract family $R_a$ and the asserted valuation-intersection description for any basis $(y,u)$ where $L(y)=M$.
First use the algebra structure over w687479 to obtain characteristic zero.
The composed algebra maps give compatible scalar towers to $M$ and $S'$.
Choose a finite transcendence basis $s$ of $k$ over w687479 using v795964.
Apply w281695 to the source and target rational-variable extensions.
This produces the four frames $D,D',E',\Delta'$ used in the rest of the proof.
The scaled variable is $Y=\pi X$, and the distinguished index of the $E'$ frame is the one corresponding to $\pi$.
Apply the abstract valuation-intersection hypothesis with $Y$ and $D$.
It provides a family $\mathcal V$ and a ring $I$ with

```math
F\in \operatorname{span}_k\{gY^a:a\le c,\ g\in R_a\}
\quad\Longleftrightarrow\quad L_c(F).
```

Here $L_c$ is the valuation predicate defined earlier, now for this $\mathcal V,I,Y$.
The given differential bounds on these rings are the w380270 conditions for $D$ and $Y^{-2}$.
Moreover $Y^{-1}$ is a uniformizer at $I$.
In particular $1\le v_I(Y)$, which is the monotonicity input to the denominator lemma.
Every ring in the family together with $I$ contains the image of $k$, from the w380270 condition.

For every $`a`$ and $r\in B_a$, choose a witness $g\in R_a$ related to $r$ after multiplication by $\pi^a$.
The element $gY^a$ belongs to the generating set of the span in the displayed equivalence with $c=a$.
It therefore satisfies $L_a$.
By v454453 its residue under $\phi'$ is $r(X')^a$.
This proves the auxiliary statement lv of lines 38–40, which supplies a controlled lift of each homogeneous residual element.
It is not an assertion that $r$ alone has a lift satisfying the same degree bound.

Now apply the rational-variable differential transfer theorem w031809 on the target side, using the frame $D'$ dual to $(X',v)$.
The input elements $b_j$ have the degree-$`w`$ bound for $\Delta$, and the target elements $g_j$ have the indicated degree-$`m`$ section memberships.
The conclusion is the scaled differential condition for the tuple $b_j(X')^w$ and target tuple $g_j(X')^m$ with parameter $(X')^{-2}$.
The nonzero hypothesis on this parameter follows because $X'$ is transcendental over $S$.
Apply w786125 at each valuation subring over $k$ to obtain the local chart alternatives.
Apply w692986 to obtain a finite coordinate tuple $y_j$ satisfying w691164 for this data.
The proof uses those previously established chart theorems; it does not construct an alternative chart by inspecting the lifted $b_j$ individually.

Let $A$ be the subring of $S'$ consisting of residues under $\phi'$ of lifts satisfying $L_c$ for some $c$.
The image of $k$ is in $A$ because it has degree-zero lifts.
Each $b_j(X')^w$ belongs to $A$ by lv.
The nonzero residue $c_0\in B_{w+1}$ gives $c_0(X')^{w+1}\in A$ by the same lemma.
The field-generation result gen shows that the subfield generated by $A$ is all of $S'$.
Consequently the chart coordinates $y_j$ are in that subfield.
Apply den to this finite tuple with the local map $\phi'$.
It returns $e,q,r,z_j$ with $r\ne0$, $\phi'(q)=r$, and $\phi'(z_j)=y_j$.
The $z_j$ are elements of $O'$.
For arbitrary $c,d,F$ meeting the height bounds for $z$, it supplies

$$
L_{ed+c}(q^d F).
$$

All these choices precede the construction of the residual system and the use of the power theorem.

The differential transfer output of w281695 multiplies the source bound $Y^{-2}$ by $\pi$.
The distinguished coordinate of the large source frame is itself $\pi$.
The residual parameter required by w032523 is therefore the residue of $\pi\cdot(\pi Y^{-2})$.
Using $Y=\pi X$, this element is $X^{-2}$.
Its related residue is $(X')^{-2}$, by compatibility with powers and inverses for the nonzero residue $X'$.
After rewriting the distinguished coordinate as $\pi$, the source cancels $\pi$ in the field and uses the inverse of the related pair $(X^2,(X')^2)$ at P.M52633 50–55.
This accounts for both factors of $\pi$; leaving out one factor would not give the required nonzero residue.

Apply w032523 to $\mathcal V,I,Y$, the large adapted source and residual frames, the map $\phi'$ and the lifts $z_j$.
For its scalar-field range condition, the elements of $k$ lift to elements in every ring of $\mathcal V$ and $I$, as already verified.
The differential bounds for the large source frame follow from w281695.
The parameter has the nonzero residue just established.
The result is a system $\Psi(c,d)$ of $k$-submodules of $S'$ with the unit, product and extension conditions w751243.
Its membership description is the residue image of the elements $F$ satisfying

$$
v_U(F)\le H_z(U)^d\quad(U\in\mathcal V),
\qquad v_I(F)\le v_I(Y)^c H_z(I)^d .
$$

In particular the degree-$`(w,0)`$ members include $b_j(X')^w$, since their controlled lifts from lv satisfy exactly these conditions with $d=0$.
Here powers of the height are one even when the coordinate tuple is empty.

We invoke w981201 with both the intermediate and ambient fields equal to $S'$ and with coefficient field $k$.
The extra coordinate type in the statement of w981201 is empty.
The frame over $k$ is $D'$ and the combined frame over w687479 is $\Delta'$.
The finite chart tuple is $\phi'\circ z$, already shown to be the tuple supplied by w692986.
The choices of parameters in the monomial clause are $a=1$, $\lambda=0$ and $W=1$.
Thus the monomial condition is just the membership of one in $\Psi(0,0)$.
The chart condition was obtained using $`m`$ and the scaled targets $g_j(X')^m$.
All the other inputs are the bigraded system and the memberships of the scaled $b_j$ established above.
The theorem gives a fixed natural $\delta$ such that for every $J$,

```math
(\operatorname{span}_k(\{1\}\cup\operatorname{range}(g_j(X')^m)))^J
\subseteq\Psi(mJ,\delta).
```

The second index $\delta$ is independent of $J$.
By the homogeneous power lemma w857491, each $p\in(\operatorname{span}_k\operatorname{range}g)^J$ gives a member $p\cdot(X')^{mJ}$ of this submodule.
This is the input to the last coefficient extraction.

### A single nonzero polynomial for all powers

The final steps are P.M52633 64–77.
The element one has value at most $H_z(U)^\delta$ for every ring $U$, since height is at least one.
Apply den with $c=0,d=\delta,F=1$.
It gives $L_{e\delta}(q^\delta)$.
The valuation-intersection equivalence puts $q^\delta$ in the corresponding truncated span of the homogeneous generators.
Apply the coefficient-recovery lemma w455305.
It supplies a polynomial $Q\in S[T]$ related by evaluation at $X'$ to $q^\delta$.
The residue of $q^\delta$ is $r^\delta\ne0$.
Therefore $Q(X')\ne0$ by uniqueness of the residue, and $Q$ is a nonzero polynomial.
Set

$$
c=Q.\mathrm{leadingCoeff},\qquad a=Q.\mathrm{natDegree}.
$$

The coefficient $c$ is nonzero by nonvanishing of $Q$.
Both choices depend only on the fixed denominator and the fixed second index, not on $J$ or $p$.

For arbitrary $J$ and $p$ as above, membership of $p\cdot(X')^{mJ}$ in $\Psi(mJ,\delta)$ gives a lift $F$ with the height bounds and that related residue.
The common denominator gives $L_{e\delta+mJ}(q^\delta F)$.
The valuation-intersection equivalence and w455305 now produce a polynomial $P$ for this element.
For every natural $b$, $P_b$ has a representative of the form $\pi^b g_b$ with $g_b\in R_b$.
On the other hand, multiplicativity of the residue relation gives a second residue of $q^\delta F$, namely $Q(X')\cdot p\cdot(X')^{mJ}$.
Uniqueness gives

$$
P(X')=Q(X')\cdot p\cdot(X')^{mJ}.
$$

Since $X'$ is transcendental over $S$, polynomial evaluation at $X'$ is injective.
The auxiliary theorem top in [P.M26354 279–282](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M26354.lean#L279-L282) turns this equality into the polynomial identity

$$
P=Q\cdot\operatorname{C}(p)\cdot T^{mJ}.
$$

Taking the coefficient at $a+mJ$ gives

```math
P_{a+mJ}=Q.\mathrm{leadingCoeff}\,p=cp.
```

This coefficient equality also holds when $p=0$; the proof does not take the leading coefficient of $P$ or assume that $P$ is nonzero.
The coefficient-recovery assertion supplies $g_{a+mJ}\in R_{a+mJ}$ related to this coefficient after multiplication by $\pi^{a+mJ}$.
Using w943880 returns $cp\in B_{a+mJ}$, the required original residue-image membership.
The rational variable has disappeared and the degree loss is the fixed natural number $`a`$.

### Specializing the general construction to section spaces

The final ext of P.M52633 79–87 takes $M=\operatorname{RatFunc}(L)$ and $S'=\operatorname{RatFunc}(S)$.
The residue extension theorem w931128, assembled in [P.M12138 7](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M12138.lean#L7), is the published rational-place extension input w012462.
It supplies $O'$ and a surjective local map $\phi'$.
The restriction to $L$ is $O$, the image of an original uniformizer is a uniformizer of $O'$, and the rational variable maps to the rational variable.
Every original related pair extends to a related pair on the images of the two fields.
The theorem w785338 in P.M26354 276–277 supplies the scalar tower, transcendence of the rational variable, and generation by that variable on both sides.
Thus the abstract rational-extension data required by v537254 are present.

Set $R_a=w608293(E,\mu,a)$.
The definition of this section space is the span of the elements passing the local weighted tests.
Since $\mu(O)=0$, the integrality lemma v675756 verifies $\pi^aR_a\subseteq O$.
For any other choice of rational generator $y$ in the abstract construction, the theorem w867926 applies to its frame extending $u$.
Its graded span is exactly the span in the hypothesis cn of v537254, by the definition v844034 of the source.
The characteristic-zero condition follows from the given algebra structure over w687479.
Consequently all hypotheses of the general lifting proof hold, and its conclusion is w745613.
The use of the abstract graded intersection and bigraded extension theorems is retained as in the original; the coefficient argument is the additional step needed to transfer back from the rational extension.

See [the main rational-extension assembly](../../Edition/P/UniformPoints/R/RationalExtensionBoundAssembly.lean#L15-L82), [the final specialization](../../Edition/P/UniformPoints/R/RationalExtensionBoundAssembly.lean#L84-L92), and [the rational-place interface](../../Edition/P/UniformPoints/R/RationalFunctionPlaceAssembly.lean#L12).

## Following the earlier residue-to-general-type theorem

The last input of the specialization proof is itself assembled from earlier results. In P.M57935 13 and [P.M27670 7–8](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27670.lean#L7-L8), the theorem `w448930` obtains the predicate P.M57935 8–12 from adapted-basis properties, stability of general type under base change, descent of general type, and `FieldExtensionTransfer`. It calls `w265582` in P.M68301 rather than proving a new property of an arbitrary specialization. The following details explain this dependency and the role of finite generation in the call.

**Comparison inside a common ambient field.** The comparison uses [`mid` in P.M68301 25–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L25-L51) and [`swap` in P.M68301 127–133](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L127-L133). In `swap` both $k_1$ and $k_2$ have characteristic zero. Let $K_1/k_1$ and $K_2/k_2$ embed into $E$ with a common coefficient field $F\subseteq E$ containing the images of both bases. The embeddings are compatible with the specified coefficient maps. Assume $K_2/k_2$ is finitely generated, a tuple $y$ is a transcendence basis of $K_2/k_2$ and its image is a transcendence basis of $E/F$. Assume also that $f_2(y)$ is contained in $f_1(K_1)$, and $f_1(K_1)$ is contained in $F(f_2(K_2))$.
Set $T=F(f_2(K_2))$ and restrict both embeddings to $T$. A finite generating set of $K_2/k_2$ maps to a generating set of $T/F$, so that extension is finitely generated. The basis $f_2(y)$ lies in $F(f_1(K_1))$; consequently $T$ is algebraic over $F(f_1(K_1))$. The equality of basis cardinalities gives

$$
\operatorname{trdeg}_F T=\operatorname{trdeg}_{k_2}K_2.
$$

The first imported general-type theorem transfers general type from $K_1/k_1$ to $T/F$, using algebraicity over the image-generated field. The second descends it to $K_2/k_2$, using generation of $T$ by $F$ and the image of $K_2$ and the displayed equality of transcendence degrees. These are the two separate applications in `swap`; the mere existence of two embeddings in $E$ does not suffice.

**Remove the nondistinguished base variables.** In [P.M68301 257–309](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L257-L309), original `w265582`, write $k\subseteq\Omega\subseteq R$ for the tower, $t$ for the base transcendence basis of $\Omega/k$, $i$ for its distinguished index, and $y$ for the fibre coordinates. The adaptedness of $(t,y)$ gives the finite-generation conclusion and the residual transcendence basis in $S$. Introduce

$$
k_1=k(\bar t_j:j\ne i)\subseteq S,\qquad
k_2=k(t_j:j\ne i)\subseteq\Omega.
$$

The residues $\bar t_j$ and $\bar y$ together form an independent tuple over $k$. For a quotient $P(t_{j\ne i})/Q(t_{j\ne i})$ with $Q\ne0$, the denominator has valuation one and the numerator is integral. The zero-polynomial denominator branch gives zero under the field division convention. Hence the whole field $k_2$ maps into $O$, and reduction defines a field embedding of $k_2$ in $S$ over $k$. Its image lies in $k_1$, because the image of each generator is the corresponding residue. The proof constructs the algebra structures explicitly from this map; it does not identify the original base variables with their residues inside $R$.
The tuple $\bar y$ is a transcendence basis of $S/k_1$: independence follows by separating the independent combined residual tuple into the two blocks, and algebraicity follows from the full residual basis. It is also a basis of $S/k_2$ for the newly defined coefficient map. Independence restricts from $k_1$ to $k_2$, while algebraicity follows because the residues of all nondistinguished base coordinates are already images of $k_2$.
Apply `swap` with the common coefficient field $k_1$ and both ambient embeddings the identity of $S$. The two transcendence-basis statements and finite generation show that general type of $S/k_1$ implies general type of $S/k_2$.

**Reduce to a single base parameter.** The lemma [P.M68301 56–82](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L56-L82), original `v255836`, proves independence of a tuple formed from integral lifts of independent residues and one nonzero element $`a`$ of valuation less than one. First the polynomial evaluation identity under reduction implies that every nonzero polynomial in the lifts evaluates to a unit. If $`a`$ were algebraic over their generated algebra, the nonzero-element algebraicity lemma would give $a b=c\ne0$, with $b$ in the algebra obtained by adjoining $`a`$ and $c$ in the original generated algebra. Since the algebra of the lifts and $`a`$ lie in $O$, $b\in O$. The value of $ab$ is less than one, whereas $c$ is a unit, a contradiction.
Apply this with base $k_2$ and $a=t_i$. The tuple $(t_i,y)$ is independent over $k_2$. Algebraicity of $R$ over its generated field follows from the original basis $(t,y)$: all the omitted $t_j$ lie in $k_2$. Thus it is a transcendence basis of $R/k_2$. Likewise $y$ is a transcendence basis of $R/\Omega$, by independence of $(t,y)$ and the fact that $\Omega$ is algebraic over $k(t)$ (P.M68301 187–193). In particular the distinguished coordinate is the only remaining base parameter over $k_2$. It is killed by the local residue map. These are the basis and vanishing hypotheses of `v579514` in lines 200–256, now with $k_2$ in place of $k$.

**Descend the finite set of required lifts to algebraic-number coefficients.** For the one-parameter argument, temporarily use $k$ for its coefficient field, write $`a`$ for the distinguished parameter, and retain the independent tuple $y$. The residual extension $S/k$ is finitely generated. Choose a finite generating set $G$ and integral lifts $b_g$ by surjectivity of the residue map. The field $R$ is algebraic over $k(a,y)$. The lemma [P.M68301 83–95](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L83-L95), original `v804236`, chooses a transcendence basis of $k/\mathbb Q$ and combines it with $(a,y)$. The finite-character property of algebraic dependence applied to the finite set of lifts produces a finite subfamily $s$ from that basis of $k/\mathbb Q$ such that every $b_g$ is algebraic over the algebra generated by $(a,y,s)$ over $\mathbb Q$.
The lemma in lines 96–98 gives independence of $(a,y,s)$ over the algebraic-number field once the indicated embeddings into a common characteristic-zero field have been fixed. It uses independence of $s$ over $\mathbb Q$ and independence of $(a,y)$ over $k$, then extends the base by an algebraic extension of $\mathbb Q$. This is why the auxiliary algebraic-number coefficient field does not destroy independence.

Pass to $E=\overline R$, and use [P.M68301 99–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L99-L103) to extend the valuation-ring map to a valuation subring $V$ of $E$ with a homomorphism $\xi:V\to\overline S$. The zero kernel test is $\xi(b)=0$ exactly when $v_V(b)<1$. This is obtained by applying the original valuation-extension theorem to the image of $O$ in $E$; in particular no surjectivity of $\xi$ onto all of $\overline S$ is assumed.
Inside $E$ put

$$
\Omega_1=\overline{\mathbb Q}(a,s),\qquad
L_1=\Omega_1(y,b_g:g\in G).
$$

Here $\overline{\mathbb Q}$ denotes the specified embedded algebraic-number field. The relative algebraic closure $F$ of $\Omega$ in $E$ contains $\Omega_1$: it contains $a,s$ and the algebraic-number field, whose elements are algebraic over $\Omega$. The tuple $y$ is independent over $F$, hence over $\Omega_1$. The finite-lift algebraicity statement implies $L_1/\Omega_1(y)$ is algebraic. Therefore $y$ is a transcendence basis of $L_1/\Omega_1$ and also of $F(R)/F$. The displayed generators show finite generation of $L_1$ over $\overline{\mathbb Q}$.
Restrict $\xi$ to the preimage valuation ring of $L_1$. Each generator of $G$ in $S$ remains in its image after embedding into $\overline S$, because its lift was included in $L_1$. The original coefficient map is respected on the chosen $s$, and the distinguished parameter is killed. The construction in P.M68301 205–256 supplies precisely the data for `low`, after which `swap` transfers general type of $L_1/\Omega_1$ back to $R/\Omega$ via the common field $F$ inside $E$.

**Apply the remaining field-extension input.** In [P.M68301 135–184](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M68301.lean#L135-L184), the auxiliary field $L_1$ has the combined basis $(a,s,y)$ over the embedded algebraic-number field. The nondistinguished coordinates have images in $\overline S$ given by $s$ and the independent residual tuple $\bar y$. Their joint independence over that algebraic-number field follows from the same tower independence argument. A polynomial avoiding $`a`$ thus evaluates to a unit, by P.M68301 56–70; the nonzero parameter $`a`$ has value less than one. This gives adaptedness of the displayed combined basis.
Take the actual residue field $S_1$ of the restricted valuation ring. The map to $\overline S$ factors through a field embedding $\rho:S_1\to\overline S$ because its zero kernel is the maximal ideal. The adapted-basis theorem gives finite generation of $S_1$ and the transcendence basis formed by the residues of $s$ and $y$. Set $C=\overline{\mathbb Q}(\bar s)\subseteq S_1$ with the residue-field coefficient structure. Its image under $\rho$ lies in the relative algebraic closure $F_S$ of $k$ inside $\overline S$; the images of the $\bar s$ are the chosen $s\in k$. The image of the tuple of residual $y$ coordinates is the tuple $\bar y$ in $S$, which is a basis over $k$, and is a basis over $F_S$ in the algebraic closure by algebraic base extension.
Every element of $S$ belongs after embedding to $F_S(\rho(S_1))$, since $k$ lies in $F_S$ and all generators in $G$ have lifts in the restricted valuation ring. Apply `swap` to $S/k$ and $S_1/C$, with common coefficient field $F_S$, to deduce general type of $S_1/C$. The supplied `FieldExtensionTransfer` input now gives general type of $L_1/\Omega_1$ from this residual assertion and the adapted basis. This is the call at P.M68301 164. In particular the field-extension input remains a genuine earlier theorem in the dependency chain; the finite coefficient descent does not replace it.
See [reading residue-to-general-type argument](../../Edition/P/AdditionalResults/G/GeneralTypeDescentAlongValuations.lean#L133-L315) and [reading assembly](../../Edition/P/AdditionalResults/G/GeneralTypeDescentAssembly.lean#L12-L13).

---

Previous · [Derivations, discrete valuations and residue maps](NormalizedPlaces.md)

Next · [Dimension growth in the residue field](ResidueDimension.md)
