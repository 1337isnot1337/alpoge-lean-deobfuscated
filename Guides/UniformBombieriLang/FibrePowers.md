# Section bounds and generic fibre powers

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## From local Jacobian charts to a fixed additive section bound

The section comparison w280370 in [P.M61470 76–78](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L76-L78) has two conclusions, with different uses of the same box.
Keep the fields and frames of w335149, with $k$ relatively algebraically closed in $K$.
All weights are positive. There is a finite set $T\subset K$ such that $\mu(O)=1$ for every relative DVR $O$ containing $T$.
The hypothesis $\mathrm{Lw}(D,\mu,\ell)$ supplies a positive degree $\ell$, a transcendence basis of $K/k$ and one nonzero multiplier taking $1$ and every basis element into $w608293(D,\mu,\ell)$.
Write $R_j=v844034(D,\mu,y,j)$, with its original $k$-submodule structure.
Fix $W>0$ and suppose there is a box over $F$ in $R_{\lambda W}$ with parameter $2W$.
In the first conclusion, the map $F\to M$ is assumed surjective.
Then $`M`$ is algebraic over the field generated over $k$ by $R_{\lambda+1}$.
In the second conclusion, the map need not be surjective.
Let $b$ and $f$ be finite tuples and suppose $b_i\in R_w$ for all $i$.
Take $m>0$ and the differential condition w391041 for $E,F,y^{-2},b,m,f$.
The result is

```math
\exists w'\ \forall J\ \exists\theta\ne0\ \forall g\in\bigl(\operatorname{span}_F(\{1\}\cup\operatorname{range} f)\bigr)^{WJ},
\quad
\theta g\in\operatorname{span}_F R_{(\lambda+1)mWJ+w'}.
```

Here $w'$ is chosen before $J$; the multiplier $\theta$ may depend on $J$ but not on $g$.
Neither conclusion replaces the box by an arbitrary spanning set.
We trace the three inputs w032523, w786125, w692986 and then their use in w370779 and w847778.
The previously established bigraded power criterion w981201 is used as a theorem, rather than proved a second time.

### Residual spaces with two independent bounds

The input w032523 is proved by w489854 in [P.M80770 10–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80770.lean#L10-L54).
Use the adapted-coordinate reduction setup of w309057.
There is a valuation ring $O$ in $`L`$, a surjective local homomorphism $\phi:O\to S$, a frame $E$ before reduction, and a frame $\Delta$ after deleting the distinguished coordinate $u_i$.
The adapted basis hypothesis includes that $u_i$ is a uniformizer of $O$.
The coefficient field here is the algebraic-number field of the source.
Every $`U\in\{I\}\cup\mathcal V`$ is a relative DVR and satisfies the domination hypothesis w380270. For every $g\in L$,

$$
w588642(E,U,1,g,1)\quad\Longrightarrow\quad v_U(g)\le v_U(\Theta).
$$

The field $F$ acts on $S$.
The image of $F$ is contained in the image under $\phi$ of the elements integral at every ring in $`\{I\}\cup\mathcal V`$.
Fix $x_j\in O$ and use the valuation height

$$
T_U=\max\bigl(1,\max_j v_U(x_j)\bigr).
$$

The maximum with $1$ is essential even for an empty tuple.
Each $T_U$ is positive and $v_U(x_j)\le T_U$.
Since $y^{-1}$ is a uniformizer of $I$, its inverse has $v_I(y)>1$.
The element $\phi(u_i\Theta)$ is nonzero, so $\Theta\ne0$.
For $c,d\in\mathbb N$ define $\Psi(c,d)$ to consist of the residues of $a\in O$ subject to

$$
v_U(a)\le T_U^d\quad(U\in\mathcal V),
\qquad
v_I(a)\le v_I(y)^c T_I^d.
$$

Only the distinguished valuation has the first grading.
The conditions concern the lift of a residue, not an intrinsic valuation of that residue in $S$.
In particular there is no requirement that all possible lifts satisfy them.
Zero has the zero lift.
For two lifts in the same grade their sum is a lift of the sum.
The nonarchimedean inequality bounds the valuation of their sum by the same upper bound at each $U$.
To multiply a residue by a scalar from $F$, choose a lift of that scalar using the hypothesis on the image of $F$.
At every $`U\in\{I\}\cup\mathcal V`$ the scalar lift has valuation at most one.
Multiplying the two lifts therefore increases neither bound.
Its residue is the requested scalar multiple by the algebra structure on $S$.
This proves that the residue set is an $F$-submodule, not merely an additive subgroup.
The element $1$ has a lift in grade $(0,0)$ because all bounds are one.
It has the same lift in grade $(1,0)$ because $1<v_I(y)$.
Each residue $\phi(x_j)$ has a lift in grade $(0,1)$ by the definition of $T_U$.
For lifts of grades $(c,d)$ and $(c',d')$, their product has bounds

$$
T_U^{d+d'},\qquad v_I(y)^{c+c'}T_I^{d+d'}.
$$

Thus submodule multiplication sends the product into $\Psi(c+c',d+d')$.
The equalities with the sets of residues in the conclusion of w032523 are definitional.
The remaining part is the extension rule of w751243, where the residue of $u_i\Theta$, not the residue of $\Theta$ alone, is the scaling factor.

### The extension step at the distinguished valuation

Use a tuple $v$ in $S$ with $J_\Delta(v)\ne0$, where $J_\Delta(v)$ denotes the determinant of its derivative matrix.
Every $v_j$ is nonzero, because a zero coordinate gives a zero column.
Let $P$ be a polynomial and $\gamma\in\operatorname{supp}P$.
Use $n>0$ and $r\bmod n=1\bmod n$, including the case $n=1$.
Suppose $g^n$ lies in grade $(nc,nd)$ and the second expression of w751243 lies in grade $(c',rd)$.
Choose corresponding integral lifts $a,b$.
Set

$$
Q=\prod_j v_j,\quad A=g/Q,\quad H=\phi(u_i\Theta).
$$

The first residue identity is $\phi(a)=(AQ)^n$.
The second residue identity, after multiplication by $H$, is

$$
\phi(b)H=
\frac{g^r P(v)J_\Delta(v)}{\prod_j v_j^{\gamma_j+1}}.
$$

The identities use the nonvanishing of every $v_j$ and of $H$.
The increased exponent $\gamma_j+1$ comes from the product $Q$ in the denominator of the logarithmic determinant.
They are precisely the rearrangements supplied by v784864 in [P.M03530 16–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M03530.lean#L16-L21).
The residue-lifting theorem w642595 in [P.M32200 8–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32200.lean#L8-L44) applies to $a$ and $b\Theta$.
It produces an element $h$ in $`L`$ with $u_i h\in O$ and residue $A J_\Delta(v)$.
It also controls the degree-one determinant bound of $h$ at every relative DVR.
More precisely, for $\beta\ne0$, the bound with right-hand side $v_U(\beta)$ follows from either

$$
v_U(a)<v_U(\beta)^n
$$

or the conjunction of

$$
v_U(a)\le v_U(\beta)^n,\qquad
w588642(E,U,1,b\Theta,v_U(\beta)^r).
$$

This is an alternative, not a requirement that both inequalities involving $a$ be strict.
The lifting theorem uses the growth-submodule and reduction inputs with the spans of the singletons $`\{a\}`$ and $`\{b\Theta\}`$.
It first finds a submodule whose elements become integral after multiplication by $u_i$.
The integrality uses the strict inequality $1<v_O(u_i^{-1})^n$ and the integrality of the lift $a$.
It then forms the residue submodule of these scaled elements.
The two prescribed residue inputs are in the respective singleton-image spans.
The polynomial-support reduction result yields a member with residue $A J_\Delta(v)$.
The growth estimate for that member gives the stated local alternative.
In this estimate the initial conductor bound on $a$ is at degree zero: the determinant exponent is zero, so it is just the valuation inequality.
This is why the degree-one conclusion applies even when the second condition is not available.

The local quotient rule w556470 in [P.M03530 6–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M03530.lean#L6-L15) allows division of the two residue lifts $u_i h$ and $u_i\Theta$.
The second element is a unit of $O$ because its image is a nonzero element of the residue field and $\phi$ is local.
Its inverse in $O$ has residue $H^{-1}$.
The quotient $h/\Theta$ therefore lies in $O$ and has residue

```math
g\,\frac{J_\Delta(v)}{\prod_j v_j}\,/H.
```

We now check its filtration grade.
For any relative DVR $U$ with the degree-one bound dominated by $\Theta$, w277002 of P.M03530 gives

```math
w588642(E,U,1,h,v_U(\beta))\ \Longrightarrow\ v_U(h/\Theta)\le v_U(\beta)
\qquad(\beta\ne0).
```

Indeed rescale $h$ by $\beta^{-1}$ in the degree-one bound.
The defining domination by $\Theta$ bounds that rescaled element.
Cancel the positive values of $\beta$ and $\Theta$.
The intrinsic valuation of $U$ is used in this calculation.

For $U\in\mathcal V$ put $C=T_U^d$.
This is nonzero, including when $d=0$.
The available lifts satisfy $v_U(a)\le C^n$ and $v_U(b)\le C^r$.
By surjectivity of the intrinsic valuation choose $\beta$ with value $C$.
The two weak bounds suffice by w583709, P.M03530 37–56.
If $\Theta$ has the degree-one bound with right side one, rescale it by $b$ and use the second alternative of the lifting estimate.
This gives the desired bound on $h/\Theta$.
Otherwise use the local dichotomy: the universal degree-one bound cannot hold, so there are adapted coordinates with uniformizer $\pi$.
Apply the lifting estimate with $\beta/\pi$.
Its value is strictly greater than $C$ because $v_U(\pi)<1$.
Since $n>0$, $v_U(a)<v_U(\beta/\pi)^n$.
The adapted-basis formula for the degree-one bound and the failure of the bound for $\Theta$ give

$$
v_U(J_E(u)/\Theta)\le v_U(\pi).
$$

The weak inequality here uses the defining discrete uniformizer property.
The bound for $h$ at value $v_U(\beta/\pi)$ and this inequality cancel the extra factor $v_U(\pi)^{-1}$.
Hence $v_U(h/\Theta)\le C$ in this case as well.
No strict estimate for $b$ is needed.

For $I$ take instead $C_I=v_I(y)^{c+1}T_I^d$.
The bound from the first lift is

$$
v_I(a)\le v_I(y)^{nc}T_I^{nd}<C_I^n.
$$

The last strict inequality follows from $v_I(y)>1$ and $n>0$.
All height factors multiplied on both sides are positive.
Use the strict branch of w642595 with value $C_I$, followed by w277002.
This step does not use the second lift's $I$-bound, and so puts no restriction on $c'$.
The resulting quotient lift lies in grade $(c+1,d)$.
This proves the extension clause while retaining the second grading $`d`$ unchanged.
In particular it explains why the first grading increases by one rather than by a quantity depending on $c'$.

### The local chart alternative

The next input w786125 is w562521 in [P.M49758 48–118](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49758.lean#L48-L118).
Its ambient field is now denoted $K$, with frame $D$ over $F$.
Let $\Theta\ne0$, $m>0$, and suppose w391041 holds for finite tuples $b,f$ at every relative DVR over $F$.
It gives w189078 at every valuation ring $O$ over $F$, including ones not initially known to be discrete.
The first alternative is $\operatorname{range}f\subseteq O$.
Otherwise pick a coordinate of $f$ outside $O$.
Since the tuple is finite and nonempty, choose $f_j$ of maximum value.
Then $1<v_O(f_j)$ and $f_j\ne0$.
For any prospective chart $h$ with $J_D(h)\ne0$ abbreviate

$$
L_D(h)=J_D(h)/\prod_i h_i.
$$

It is enough to find $l,\varepsilon,h$ such that $l$ has the source's Top property at $O$,

$$
\varepsilon=l\quad\text{or}\quad
(\varepsilon=1,\ l^{-1}\in\operatorname{range}b),
\qquad
\frac{f_j\Theta^m}{(\varepsilon L_D(h))^m}\in O .
$$

The Top property includes nonvanishing, value strictly below one, and cofinal powers as specified by the source.
For the finite tuple $h$ it yields a common exponent $B$ making both $l^Bh_i$ and $l^B/h_i$ integral at $O$.
By maximality of $v_O(f_j)$, every element $a$ of $`\{1\}\cup\operatorname{range}f`$ satisfies $v_O(a)\le v_O(f_j)$.
The nonzero denominator and this inequality give $a/(\varepsilon L_D(h)/\Theta)^m\in O$.
This is the desired second alternative of w189078.

The construction begins by passing to a valuation ring $O_1\supseteq O$, different from the whole field, with the property used in the source:
every nonzero element of value strictly below one at $O_1$ is Top at $O$.
The original valuation is proper because the first chart alternative failed.
Choose $y_0\notin O_1$.
Take the finite set $T$ containing $y_0$, $f_j$, and the nonzero entries of $b$, deleting zero.
The two selected elements are nonzero.
The set $T$ is used for local approximation, not as an integral generating set.
By w667821 of [P.M49758 20–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49758.lean#L20-L28), obtain $A,\beta,h$ with $A$ integral at $O$ and the local approximation data w873598.
To obtain those data, first choose a transcendence basis and an additional field generator.
The common scaled-height estimates for the finite set of specified elements and that generator hold eventually in the degree parameter.
Choose one degree satisfying those finitely many estimates and the numerical lower bound involving the cardinality of the frame, the finite field degree and $|T|$.
Apply the uniform approximation input w108480, and reindex its coordinate tuple to the index type of $D$.
The data provide a dual frame for $h$, with all $h_i$ in $A$, and the source's unit and logarithmic derivative conditions.

We need to enlarge $A$ without losing those conditions.
Write $C(A)$ for the subalgebra of elements integral at every valuation ring over $F$ containing $A$.
The extension lemma ext, P.M49758 30–45, assumes for the new element $x$ an identity

$$
h_iD'_i x=r_i x^{e_i}
$$

with $r_i\in C(A)$ and $e_i\in\mathbb N$ for each $i$.
Here $D'$ is the dual frame of the approximation coordinates.
The uniqueness part of the frame theorem identifies it with the frame appearing in the original data.
At every ring containing $`A\cup\{x\}`$ the old integrality and unit conditions persist.
For the new derivative condition use the algebra generated by $C(A)$ and $x$.
Its elements have integral values at such a ring.
The scaled derivatives send $C(A)$ back into $C(A)$ by the old data.
They send $x$ into the generated algebra by the displayed identities.
Consequently they preserve this algebra by linearity and Leibniz.
It is $C(A)$ that generates the field over $F$. Since $A$ contains the coordinates of a transcendence basis, every field element $z$ is algebraic over the fraction field of $C(A)$.
Choose a nonzero $b\in C(A)$ so that $bz$ is integral over $C(A)$. Then $bz$ belongs to every valuation ring defining $C(A)$, so $z=(bz)/b$ is a ratio of elements of $C(A)$. See [P.M75970 21–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75970.lean#L21-L26).
Apply the support-from-adapted-valuations input and the valuation cancellation theorem to obtain the required derivative condition for every member of $`C(A\cup\{x\})`$.
This yields w873598 for the enlarged set, with $\beta,h$ unchanged.

For a set $A$ having these data and containing $f_j^{-1}$, define

$$
Z=f_j\Theta^m/L_D(h)^m.
$$

At every adapted valuation $U$ of the kind w563048 supported by $A$, the element $f_j^{-1}$ is integral.
Hence $v_U(f_j)\ge1$. The first bound in w391041 applies, and the second is available when every $b_i$ is integral at $U$.
The source splits according to whether $v_U(\beta)=1$ or $v_U(\beta)<1$; integrality of $\beta$ excludes a larger value.
In the equality case the local approximation unit condition makes every $b_i$ integral, treating zero separately.
The untwisted local bound and the chart determinant comparison imply $Z\in U$.
The strict clause conditioned on $v_U(\beta)<1$ is vacuous in this case.
In the strict case the adapted basis gives a uniformizer $\pi$ and the corresponding determinant quotient estimate.
The first differential inequality is twisted by $\pi^m$ (weight zero).
Cancel its nonzero value to deduce $Z\in U$.
If all $b_i$ are integral, the second differential inequality is untwisted and gives $v_U(Z)\le v_U(\pi)^m<1$.
Positivity of $`m`$ is used in this last comparison.
Thus, at all these adapted valuations, $Z$ is integral; it has strictly smaller value than one when $b$ is integral and $\beta$ has strictly smaller value than one.
The support-from-adapted-valuations theorem now gives $Z\in C(A)$.
We have not yet asserted strictness at every valuation.

Enlarge the initial $A$ by $f_j^{-1}$.
The derivative of an inverse is the negative scaled derivative of $f_j$ times $f_j^{-2}$, or equivalently the negative logarithmic derivative of $f_j$ times $f_j^{-1}$.
The approximation data bound that logarithmic derivative, so ext applies.
The new element is integral at $O$ by $v_O(f_j)>1$.
Consequently $Z\in O$ by the preceding subalgebra argument.

There are now two cases at the coarser ring $O_1$.
If some $b_i\notin O_1$, that entry is nonzero.
Set $\varepsilon=1$ and $l=b_i^{-1}$.
Its value is strictly below one at $O_1$, so it is Top at $O$.
The inverse identity gives $l^{-1}=b_i$.
The required quotient is exactly $Z$, already known to be integral at $O$.

Suppose instead that all $b_i$ are integral at $O_1$.
The claim is $v_{O_1}(Z)<1$.
If not, then $Z^{-1}\in O_1$; the element $Z$ is nonzero by nonvanishing of $f_j,\Theta,J_D(h)$ and all $h_i$.
Adjoin $Z^{-1}$ to $A$ using ext and the derivative formula for the inverse of an element of $C(A)$.
Then adjoin every entry of $b$, one at a time.
The approximation logarithmic derivative condition gives the required derivative identity for each nonzero entry of $b$ with exponent one.
For a zero entry take coefficient zero and exponent zero.
Induction on the finite set of entries proves that the whole union retains w873598.
Every element of this enlarged set lies in $O_1$.
At any adapted valuation supported by the union the presence of $Z^{-1}$ forces $v_U(Z)\ge1$.
The strict conclusion for $Z$ above, together with integrality of all entries of $b$, therefore rules out $v_U(\beta)<1$.
It follows that $\beta^{-1}$ is integral at all such adapted valuations.
Apply the support theorem to $\beta^{-1}$ and then evaluate at $O_1$.
Since $\beta$ is also integral there, its value is one.
The unit part of the approximation data now forces $y_0$ to be integral at $O_1$.
But $y_0$ was chosen outside $O_1$.
This contradiction proves the claim.

Apply the strict-bound chart lemma w542240 with the nonzero numerator $f_j\Theta^m$.
Its untwisted differential bound at $O_1$, when the relative DVR condition holds, follows from w391041 and the integrality of $b$ in this case.
The lemma allows a new chart $h$ and returns a Top element $\varepsilon$ with the required scaled quotient integral at $O$.
Take $l=\varepsilon$.
The two cases prove w786125 without assuming the original ring $O$ is a DVR.

### From valuation tests to a finite family of charts

The input w692986 is w270796 in [P.M69469 8–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69469.lean#L8-L21).
For each valuation ring over $F$, the local chart alternative has a finite witness set.
In the first alternative take $\operatorname{range}f$.
Any set containing those elements also satisfies the first alternative.
In the second alternative take the union of the following finite sets:

```math
\{l\},\quad\{l^Bh_i\}_i,\quad\{l^B/h_i\}_i,\quad
\left\{a/(\varepsilon L_D(h)/\Theta)^m:a\in\{1\}\cup\operatorname{range}f\right\}.
```

All these elements are integral at the valuation under consideration.
The chart witnesses $l,\varepsilon,h,B$ and their nonvanishing and inverse-alternative conditions are held fixed.
Thus every set containing the witness set satisfies w189078, without needing the larger set to be a ring.
The finite-generation hypothesis also gives a finite set $Z_0$ generating the whole field over $F$.
Use the finite-monomial family theorem v130188 with finite subsets as parameters, and with $Z_0$ as the specified finite set.
Its output includes a tuple $x$ containing $1$ and $Z_0$ in its range, so that $F(x)=K$.
It also gives finitely many nonzero chart denominators $X_i$.
For each denominator, $X_i$ and all $X_i t$ with $t$ in the corresponding witness set are members of $\operatorname{range}x$.
Therefore the normalized chart set $`\{x_j/X_i\}_j`$ contains the entire witness set.
It satisfies w189078 by the defining property of that witness set.
Finally v130188 supplies the submodule containment

```math
\forall c\ \exists e,\quad
(\operatorname{span}_F\operatorname{range}x)^{c+e}
\le
(\operatorname{span}_F\operatorname{range}(X^c))\,
(\operatorname{span}_F\operatorname{range}x)^e .
```

Here $X^c$ is the tuple of elementwise powers of the chart denominators.
This is the final clause of w691164.
The exponent $e$ is not asserted independent of $c$.
The local chart theorem is used only to obtain the witness sets; the finite-monomial family theorem gives the power containment, which does not follow merely from finiteness of the sets.

### The box-preserving reduction and the lifting comparison

The first theorem of [P.M31087 12–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31087.lean#L12-L70), w370779, prepares both parts of the section comparison.
Let $s$ be a transcendence basis of $F$ over the source's algebraic-number field and $v$ a transcendence basis of $`M`$ over $F$, with relative frame $D_F$.
The assumed box has degree parameter $n$ and box parameter $N$.
Apply the published box-preserving reduction w148903.
The required relative algebraic closedness for its application to the rational extension follows from w281695.
The reduction provides a new coefficient field $`\Omega`$, an extension $`L`$, a residue field $S$, the valuation ring and map $\phi$, an embedding $j:M\to L$, and an element $a\ne0$ in $`M`$.
It also supplies the auxiliary coordinates before and after reduction, their residue identities, and the box monomial condition.
In particular the residue coordinates in $S$, denoted here by $\xi$, are indexed by a finite type $\tau$.
Choose the dual frame of the combined basis before reduction using the frame theorem.
Apply the frame comparison w657628.
This gives a nonzero $c\in M$, a frame over $`\Omega`$ on $`L`$ adapted to the image of the original rational-extension basis, and the implication

```math
w588642(E,U,m,g,1)\ \Longrightarrow\ w588642(D_F,U,m,g c^m,1)
```

at every relative DVR $U$ over $F$ in $`M`$.
The same frame comparison transfers the dominating degree-one bounds after the extension of the coefficient field.
It has a further factor given by the inverse of the nonzero distinguished basis element from $`\Omega`$.
This factor is retained until reduction.
Since $y\ne0$ by the basis hypothesis, the combined scale $y^{-2}c$ is nonzero.

The original rational extension is recovered in the new coefficient field by v121055:
there is a field $K'$ with embedding $j':K\to K'$ compatible with $j$ and with $`L`$ generated by $j(y)$ over $K'$.
The image of the original coefficient basis is a transcendence basis of $K'/\Omega$.
Choose its frame $D'$.
Apply the weighted Gauss valuation intersection theorem w867926 to $K',L$, the transported frames and the pulled weights.
This yields rings $\mathcal V,I$ and the two membership tests for the extended graded span.
The weighted-section transfer theorem w364420 and the graded-span base-change identity v439092 identify that span with

$$
R'_t=\operatorname{span}_{\Omega}j(R_t)
$$

at each degree $t$.
The two tests are $v_U(G)\le1$ for $U\in\mathcal V$, and $v_I(G)\le v_I(j(y))^t$.
The distinction between the normalized valuation used in constructing the rings and their intrinsic valuations is maintained in applying these tests.

After reduction the combined basis consists of the images of $s$, the coordinates $\xi$, and the images of $v$.
The residue-basis theorem gives its transcendence basis property and finite generation of the residue field.
Choose the dual frame $\Delta$ over the algebraic-number field.
For the index bijection in the residue theorem, delete the distinguished none coordinate from the pre-reduction basis.
Keep the remaining coefficient coordinates, and keep both the extra coordinates and the relative basis coordinates.
The reduction identities give the corresponding residue for each of these coordinates.
For every $g\in M$ the element $j(g)$ lies in the domain of the residue map and has residue the image of $g$ in $S$.
These statements are part of the box-preserving reduction.
In particular they apply to the scale $y^{-2}c$.
The product of the deleted coordinate and its inverse times $j(y^{-2}c)$ equals $j(y^{-2}c)$.
Thus its residue is the image of the required scale and is nonzero.

For any chosen finite tuple $x$ in $`M`$ apply w032523 with the integral lifts $j(x_i)$ and the transported degree-one bound.
The image of the coefficient field $F$ has lifts integral at the rings $`\{I\}\cup\mathcal V`$: the reduction supplies the coefficient lifts from $`\Omega`$, and those rings contain the new coefficient field.
The residual bigraded system now has scale equal to the image of $y^{-2}c$ and generators equal to the images of $x_i$.
Its exact membership description is

```math
B\in\Psi(t,d)
\ \Longleftrightarrow\ \exists G\in O,\ \phi(G)=B,\ v_U(G)\le T_U^d\ (U\in\mathcal V),\ v_I(G)\le v_I(j(y))^t T_I^d,
```

with $T_U=\max(1,\max_i v_U(j(x_i)))$.
The membership equivalence is obtained from w032523 by rewriting the tuple of lifts and the image of the scale.
When $d=0$ both factors $T_U^d$ disappear.
The Gauss intersection theorem identifies the allowed lifts precisely with members of $R'_t$ that lie in $O$.
Hence the image of every element of $R_t$ belongs to $\Psi(t,0)$.
The monomial conditions from the reduction put the image of $a$ times each $\xi$-monomial with exponents bounded by $N$ in $\Psi(n,0)$.
The multiplier $a$ is independent of the monomial.
Together with nonvanishing of its image this is the original box predicate w345090 required by w981201.

The comparison also has an algebraicity clause when the relative basis index type is empty.
If each extra residue coordinate $\xi_i$ lies in $\Psi(t,0)$, choose a lift in $R'_t$ with its prescribed residue.
These lifts belong to the intermediate field generated by $j(R_t)$ and $`\Omega`$, because a span is contained in the field generated by its elements.
Apply the algebraicity-descent theorem w917691 to these lifts and the reduction.
The necessary compatibility on the coefficient field follows from the equality of the specified residue image of the coefficient subfield with the image of $F$.
The absence of the relative basis coordinates is used here.
It gives algebraicity of $`M`$ over the field generated by $R_t$ over $k$.
This implication is not asserted in the general nonempty-relative-basis case.

For the remaining comparison take $q\in R_w$ with $qx_i\in R_w$ for every $i$.
Suppose the image of $g\in M$ belongs to $\Psi(t,d)$.
Choose a lift $G$ with the two valuation bounds for that grade.
The Gauss intersection tests apply to $j(q)$ and all $j(q)j(x_i)$.
At each $U\in\mathcal V$ they are integral; at $I$ each has value at most $v_I(j(y))^w$.
The elementary height comparison w825663, [P.M23539 42–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23539.lean#L42-L50), gives

$$
v_U(j(q)^dG)\le1,\qquad
v_I(j(q)^dG)\le v_I(j(y))^{t+wd}.
$$

For that comparison, $v_U(j(q))T_U$ is bounded by the prescribed bound on $q$ and the products $qx_i$: a maximum in the finite tuple augmented by $1$ is attained.
Multiply the bound for $G$ by $v_U(j(q))^d$ and use that inequality.
At $I$ the exponent identity is $t+wd$.
It follows that the product is in $R'_{t+wd}$.
The product is integral at the reducing valuation because both factors have residues there.
Its residue is the image of $q^d g$.
The source's span-descent property then gives

$$
q^d g\in\operatorname{span}_F R_{t+wd}.
$$

This is the precise lifting comparison in w370779.
It multiplies by $q^d$, not by a power whose exponent depends on $t$.

### Assembly: the surjective base case and the uniform loss

The final assembly w847778 is [P.M31087 71–110](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31087.lean#L71-L110).
The box itself provides finite generation of $F/k$ through its intermediate-field datum.
Together with the finite-generation assumptions on $k$ and $`M`$, this lets the source choose a finite transcendence basis $s$ of $F$ over the algebraic-number field.
It also gives finite generation of $M/F$.
The algebra structure on $F$ over the algebraic-number field is the composition through $k$.

For the first conclusion suppose $F\to M$ is surjective.
Use an empty relative basis: every element of $`M`$ is an image of a scalar from $F$, hence is algebraic over the field generated by the empty tuple.
Choose its relative frame and apply w370779 with box parameters $\lambda W$ and $2W$.
Use the empty tuple $x$ in the residual bigraded system.
The residual coordinates $\xi_i$ have monomials of exponents at most $2W$ after multiplication by the fixed image of $a$.
In this surjective case every nonzero element of $`M`$ acts on the $F$-submodules in $S$ by an invertible scalar.
The image of $a$ can therefore be cancelled in any grade.
The combined basis is $(s,\xi)$, with no relative basis coordinates.
Its derivative determinant in the dual frame $\Delta$ is one.
All its coordinates are nonzero by algebraic independence.
For each index $i$ choose

$$
g_i=\xi_i\prod_j\xi_j .
$$

In $g_i^W$ the exponent is $2W$ at $i$ and $W$ at every other index.
Thus $g_i^W\in\Psi(\lambda W,0)$ by the box condition and scalar cancellation.
Use the constant polynomial $1$ with its zero support index, and put $n=W,r=1,c=\lambda,d=0,c'=\lambda W$ in the extension clause.
The required second expression is $g_i$ times the logarithmic determinant of the combined basis divided by the image of $y^{-2}c$.
Because the combined determinant is one, the product of the extra coordinates cancels in this expression.
What remains is $\xi_i$ times the inverse of the nonzero product of the $F$-coordinates and the scale.
This factor is the image of a nonzero element of $`M`$ and hence an invertible $F$-scalar.
The exponent-one monomial of $\xi_i$ belongs to the box since $W>0$.
Therefore the second expression is in $\Psi(\lambda W,0)$ as required.
The extension clause places it in $\Psi(\lambda+1,0)$.
Cancel the same scalar to obtain $\xi_i\in\Psi(\lambda+1,0)$.
This is the coordinate computation of w023841, [P.M23539 181–208](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23539.lean#L181-L208).
Apply the empty-relative-basis algebraicity clause of w370779 at degree $\lambda+1$.
This proves the first conclusion, including the possibility of an empty extra-coordinate tuple.

For the second conclusion no surjectivity is assumed.
Choose a finite transcendence basis $v$ of $M/F$ and its relative dual frame $D_F$.
Apply w370779 with the same box and obtain the common scale factor $c$, residual field and frame, and the lifting comparison.
The differential condition for $E,F,y^{-2},b,m,f$ transfers to that for $D_F,F,y^{-2}c,b,m,f$.
Indeed both clauses of w391041 are local bounds of degree $`m`$.
For the twisted one commute the uniformizer factor with the scale and use the frame implication.
For the untwisted one use the same integrality hypothesis on the tuple $b$.
In both cases multiplication of the old factor by $c^m$ gives the new factor $(y^{-2}c)^m$.
The scale is nonzero.
The local chart theorem w786125 now applies with the field $`M`$ as its ambient field and frame $D_F$.
The finite chart theorem w692986 then produces a generating tuple $x$ with the required normalized chart data.
Use that particular tuple in w370779 to obtain $\Psi$.
All the images of the input elements $b_i$ are in $\Psi(w,0)$ by their original memberships in $R_w$.
The image of $a$ and the extra coordinates satisfy w345090 with box parameter $W$, since the box obtained from reduction has parameter $2W$ and its monomial bounds imply the smaller ones.
Apply w981201 to this system, using its nonzero scale, its generating family, the images of the input tuple, and the box.
The result is an integer $`d`$ such that for every $J$ and every $g$ in the specified power of the span of $1$ and $f$,

$$
\iota(a^{mJ}g)\in\Psi((\lambda+1)mWJ,d).
$$

Here $\iota:M\to S$ denotes the residue-side embedding.
The integer $`d`$ is chosen before $J$ and before $g$.
It depends on the chosen generating family and the fixed data, not on the degree of the subsequent power.

To pass back to $`M`$, use the graded-span growth theorem w329354.
It gives multiplication of graded spans and a degree at which ratios generate $`M`$ over $k$.
Also $1\in R_0$ directly from the zero-degree valuation condition.
The common-denominator lemma den, [P.M23539 11–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M23539.lean#L11-L41), applies to the finite tuple $x$.
To see its role, for a ratio of two elements of the generating degree use its nonzero denominator; if the denominator is zero the field's totalized division gives zero and the denominator $1$ in degree zero suffices.
A scalar also has denominator $1$.
If two elements have respective denominators $p,q$ at degrees $i,j$, then their sum and product have denominator $pq$ at degree $i+j$.
The numerator of the sum is the sum of the products of the old numerators with the other denominators.
Both products belong to that same degree by the multiplication rule.
For inversion of a nonzero element interchange its numerator and denominator in the same degree.
For inversion of zero use the zero-element construction.
Induction on the field generated by the ratios proves the existence for each element of $`M`$.
A second induction on the finite tuple multiplies the denominators together and adds their degrees.
Thus there exist $w_0$ and a nonzero $q$ with $q,qx_i\in R_{w_0}$ for all $i$.
This choice is made once for the fixed finite generating tuple, not separately for $J$ or $g$.

Apply the lifting comparison of w370779 to the image of $a^{mJ}g$ with first grade $(\lambda+1)mWJ$ and second grade $`d`$.
It gives

$$
q^d a^{mJ}g\in\operatorname{span}_F R_{(\lambda+1)mWJ+w_0d}.
$$

Consequently the required additive loss is $w'=w_0d$.
For each $J$ take the common multiplier $\theta=q^d a^{mJ}$.
It is nonzero even when $J=0$ or $d=0$, since $q,a\ne0$.
This is exactly the second conclusion of w280370.
It uses the bigraded containment before the denominator comparison, so the additive loss is independent of $J$.
The order of these choices is the quantitative point of the assembly.

The final source assembly [P.M22716 51–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L51-L55) supplies the residue system, bigraded power criterion, local chart criterion and finite chart criterion to w847778.
It also supplies the box-preserving reduction, weighted-section transfer, Gauss intersection description, graded growth, frame construction, relative frame comparison and adapted-basis properties as earlier theorems.
The proof above does not add them as hypotheses to the final box-section statement.
See [the residue system](../../Edition/P/UniformPoints/D/DerivationRatioInputAssembly.lean#L15-L59),
[the residue lift](../../Edition/P/UniformPoints/R/ResidueLiftAndConductorBounds.lean#L13-L49),
[the quotient valuation estimates](../../Edition/P/UniformPoints/V/ValuationBoundsForDerivationRatios.lean#L11-L61),
[the local charts](../../Edition/P/UniformPoints/L/LocalChartsFromScaledBounds.lean#L25-L123),
[the finite chart witnesses](../../Edition/P/UniformPoints/F/FiniteWitnessesFromValuationTests.lean#L13-L26),
[the common-denominator and height comparison](../../Edition/P/UniformPoints/C/ChartBaseChangeAndDeterminantScaling.lean#L16-L55),
[the surjective-base coordinate calculation](../../Edition/P/UniformPoints/C/ChartBaseChangeAndDeterminantScaling.lean#L186-L213),
and [the two box-section comparison theorems](../../Edition/P/UniformPoints/B/BoxSectionContainmentAssembly.lean#L17-L115).


## Why the height-space estimate produces a bounded relation

The relation lemma in the last part of the bounded-presentation argument, [P.M86469 23–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L23-L50) (original `w793289`), is not just a count of monomials in the dependent tuple. Its length can be smaller than the transcendence degree of the ambient field, so the proof first supplements it by independent coordinates.

**Choosing a complement.** The helper [P.M75217 32–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L32-L54) (original `v072991`) applies to a finite field-generating tuple $x$ of $K/k$, a dependent tuple $l$ of length $t$, and $n=\operatorname{trdeg}_k K$. Put $R_0=k[l]$, the subalgebra rather than its fraction field. The algebra generated by $x$ over $R_0$ has $K$ algebraic over it since the field generated by $x$ over $k$ is all of $K$. Choose a transcendence basis $y$ over $R_0$ from the coordinates of $x$, of size $`m`$. Its independence over $k$ gives $m\le n$.
If $t+m\le n$, then the concatenated tuple $(l,y)$ has at most $n$ entries and $K$ is algebraic over the subalgebra it generates. The criterion for an algebraically spanning finite tuple of size at most the transcendence degree makes $(l,y)$ independent. Its subtuple $l$ would be independent, a contradiction. Hence the source obtains $r=n+1-m\le t$, and in particular $t+m\ge n+1$. The complement lies in the original field-generating tuple $x$; arbitrary new coordinates with unbounded height would not suffice.

**Box independence and the product family.** In [P.M75217 7–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L7-L17), the lemma `box` proves that the monomials with all exponents at most $e$ in a tuple of length $t$ are linearly independent if no nonzero polynomial of total degree at most $te$ vanishes there. A linear relation would define such a polynomial; its coefficients are the given linear-combination scalars because distinct exponent functions map injectively to distinct monomials. For the independent tuple $y$ this applies for every $e$, now over $R_0$. Products of the independent monomials in $l$ over $k$ and those in $y$ over $R_0$ are independent over $k$: regard the first family as elements of $R_0$ and use linear independence of scalar products, as in the auxiliary [P.M75217 23–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75217.lean#L23-L30).

**Clearing all denominators with one scalar.** Let $\phi\ne0$ satisfy $H(k,z,c,\phi)$ and the same height bound for every $\phi l_i$ and $\phi x_j$. For any coordinate $w$ in one of these tuples and $0\le a\le e$, the identity $\phi^e w^a=\phi^{e-a}(\phi w)^a$ yields a bound at exponent $ce$. Thus for $|\tau|\le s_0$ the auxiliary lemma [P.M86469 16–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L16-L22) gives

$$
H\left(k,z,s_0ce,\left(\prod_{i\in\tau}\phi^e\right)\prod_{i\in\tau}w_i^{a_i}\right).
$$

The scalar multiplier is independent of the exponents $a_i$, so multiplying the entire independent family by it preserves independence. Apply this to $l$ and $y$ separately, using $t\le s+1$ and $m\le n\le s$. The product family then has height exponent at most $2(s+1)ce$.

**The numerical contradiction.** Put

$$
B=2(s+1)c+c's+1,\qquad e=sB^s.
$$

Suppose there were no nonzero relation of degree at most $(s+1)e$ vanishing at $l$. The first box is independent because its monomials have total degree at most $te\le(s+1)e$. The second box and the product construction give $(e+1)^{t+m}$ independent elements at the common height exponent. The trace-space estimate gives

$$
(e+1)^{n+1}\le (e+1)^{t+m}
\le s\bigl(2(s+1)ce+c's+1\bigr)^n.
$$

The quantity in parentheses is at most $B(e+1)$, since all factors are nonnegative. Cancel the positive factor $(e+1)^n$ and use $1\le B$ and $n\le s$:

$$
e+1\le sB^n\le sB^s=e.
$$

This is impossible. Therefore the desired polynomial exists with the exact degree bound $(s+1)sB^s$. The proof does not require the dependent tuple to have length $n+1$; the independent complement is what recovers the extra exponent in the dimension comparison. The [reading dependence lemma](../../Edition/P/UniformPoints/B/BoundedAlgebraicDependence.lean#L28-L55) calls the [reading complement and box lemmas](../../Edition/P/UniformPoints/D/DependentElementsRelationDegree.lean#L13-L60) for this purpose.

## Transferring the differential conditions to a lower-dimensional fibre

The relative scaled-basis input w811979 of [P.M61470 103–104](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L103-L104) follows from six inputs via v892529 in [P.M37995 17–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37995.lean#L17-L77).
This is a separate ingredient of the box-degree estimate w018890.
Let $K/k$ have the original frame $D$ dual to $z$, and let $M=K(y)$ have the frame $E$ dual to $(y,z)$.
Use a witness of positive degree $l$ with basis $v$ and nonzero multiplier $g$ in the weighted section spaces $R_l$.
The weight function is positive everywhere and satisfies the finite-exception condition.
The statement uses the finitely generated base over the algebraic-number field and relative algebraic closedness of $k$ in $K$, as in the interface w335149.
For an intermediate coefficient field $F$ of $M/k$ in the sense of the supplied scalar tower, suppose

$$
d<|\sigma|,\qquad \operatorname{trdeg}_F M=d+1
$$

and assume the dimension-$`d`$ witness bound v413262 False $`d`$ $B$.
The output includes a transcendence basis $f$ of $M/F$ indexed by $\operatorname{Fin}(d+1)$, a finite tuple of elements of a graded section span, and a positive degree $m\le(d+4)B$ satisfying the differential condition w391041.
The proof can use exactly the tuple

$$
b_o=\iota(gv_o)y^l,\qquad v_{\rm none}=1,\quad v_{\rm some(i)}=v_i.
$$

It is reindexed by a finite initial segment at the end.
Each of these elements lies in the graded span at cutoff $l$.
The proof does not require $F$ to be a subfield of the image of $K$.
The distinction between the two possible positions of $F$ is essential.

### Coefficient places of a simple rational-function extension

The preliminary arguments in [P.M04045 12–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L12-L51) concern a valuation subring $O$ of $`M`$ containing the image of all of $K$.
For every nonzero $c\in K$, the valuation of $\iota(c)$ is one.
Indeed both $\iota(c)$ and its inverse lie in $O$, so the value is bounded above and below by one.
If $y\in O$, then all polynomial evaluations in $y$ with coefficients from $K$ belong to $O$.
The lemma pm proves this by polynomial induction, using closure under sums, products and natural powers.
If $v_O(y)<1$ and $p_0=0$, write $p=Tq$.
Evaluation gives $p(y)=yq(y)$ with $q(y)\in O$.
Hence $v_O(p(y))\le v_O(y)$.
If instead $p_0\ne0$, apply this bound to $p-C(p_0)$, whose constant coefficient is zero.
Its evaluation has value strictly below one.
The term $\iota(p_0)$ has value one.
The valuation equality for a sum with unequal values then gives $v_O(p(y))=1$.
The two cases yield the exact estimates required at the end $y=0$.

For a fixed $t\in M$, the lemma val constructs a coefficient $c\in K$ independent of the test valuation:

$$
v_O(t-\iota(c))\le v_O(y)
$$

whenever $O$ contains $K$, $v_O(y)<1$ and $t\in O$.
Use $K(y)=M$ to write $t=p(y)/q(y)$.
Extract the greatest common divisor of $p,q$ in $K[T]$, writing $p=dp'$, $q=dq'$ with relatively prime remaining factors.
The source checks the cases $d(y)=0$ or $q'(y)=0$ first.
With the field convention for division by zero the original quotient is then zero, and $c=0$ works.
In the other case cancellation gives $t=p'(y)/q'(y)$ with nonzero denominator.
Choose $c=p'_0/q'_0$.
Suppose $q'_0=0$.
Relative primeness implies $p'_0\ne0$, since otherwise $T$ would divide both polynomials and hence their unit greatest common divisor.
The two preceding estimates give $v_O(p'(y))=1$ and $v_O(q'(y))<1$.
This contradicts $t\in O$ after rewriting membership as the quotient-value inequality.
Thus in the relevant valuation case $q'_0\ne0$.
The polynomial $p'-q'C(c)$ has zero constant coefficient, by the defining equation $q'_0c=p'_0$.
Its evaluation has value at most $v_O(y)$.
Divide by $q'(y)$, whose value is one by the nonzero-constant-term lemma.
The quotient is $t-\iota(c)$, proving the assertion.

For a valuation ring $O$ over $K$ with $v_O(y)<1$, the same choice of a constant term gives w317477.
if $v_O(a)<1$, then $v_O(a)\le v_O(y)$.
Apply val to $a$; it lies in $O$ by the assumed strict inequality.
If the resulting coefficient $c$ is zero, the desired estimate is already the output of val.
If $c\ne0$, then $v_O(\iota(c))=1$ while $v_O(a-\iota(c))<1$.
This forces $v_O(a)=1$, a contradiction.
In particular the estimate applies to any uniformizer of $O$.
The proof uses the same $c$ for all rings at that end; no choice of a coefficient depending on $O$ is made.

### Transcendental changes of the rational generator

The lemma w902978 in [P.M04045 52–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L52-L69) assumes $y$ transcendental over $K$ and $K(y)=M$.
It proves that any $t\in M$ outside the image of $K$ is transcendental over $K$.
For a contradiction assume $t$ algebraic.
Write $t=p(y)/q(y)$.
The denominator evaluation cannot be zero, since that would make $t=0$ in the image of $K$.
In particular $q$ is nonzero and its leading coefficient is nonzero.
The relative algebraic closure of $K$ in $`M`$ contains $t$.
The element $y$ is still transcendental over that algebraic extension of $K$.
Over this coefficient field the polynomial

$$
p-tq
$$

(with coefficients mapped to the relative algebraic closure and $t$ used as a constant coefficient) evaluates to zero at $y$.
Injectivity of evaluation makes it the zero polynomial.
Compare the coefficients at the degree of $q$ and map back to $`M`$.
This expresses $t$ as the image of $p_{\deg q}/q_{\deg q}\in K$, contrary to the assumption.
Hence $t$ is transcendental.
This is used when the field $F$ contains an element outside $K$.

The element $y^{-1}$ generates $`M`$ over $K$, because its generated intermediate field contains its inverse $y$.
Similarly if $J\in K^\times$, then $y\iota(J)$ generates $`M`$: divide the generator by the nonzero coefficient $\iota(J)$.
The lemma v274435 also proves transcendence of $\iota(J)y$ over $K$.
Otherwise multiplying it by the algebraic element $\iota(J^{-1})$ would make $y$ algebraic.
Thus both the reciprocal change and the nonzero coefficient scaling are available with the original generation or transcendence hypotheses.
The reciprocal change will be used to choose a second coefficient at the other end of the rational parameter.

### A common homogeneous multiplier in the algebra of the coordinates

The auxiliary lemma hom in [P.M04045 71–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L71-L91) applies to $\phi\in F[v_j:j\in\sigma]$ in a field containing $F$ and the tuple $v$.
Fix an element $G$.
For any grading predicate $A(r,x)$ assume:
every scalar from $F$ has grade zero;
$G$ and each $Gv_j$ have grade one;
addition preserves a common grade and multiplication adds grades.
The lemma produces a natural number $N$, depending on the expression for $\phi$ but not on the grading predicate, such that

$$
A(N,G^N\phi).
$$

The induction is on membership in the generated algebra.
For a generator $v_j$ use $N=1$.
For a scalar use $N=0$.
In the addition step, suppose the two expressions have exponents $N_1,N_2$.
The element $G^r$ has grade $r$ by induction from the scalar one and grade-one $G$.
Multiplying the first expression by $G^{N_2}$ and the second by $G^{N_1}$ puts them in grade $N_1+N_2$.
Add them at this same grade to obtain $G^{N_1+N_2}(\phi_1+\phi_2)$.
For the multiplication step the product of the two previous expressions already has grade $N_1+N_2$.
The source chooses the sum of the exponents, not the maximum, so it needs no monotonicity of $A$ in the grade.
The exponent is produced before quantifying over any of the grading tests used below.
This order permits the same multiplier to work at all relevant valuations.

The basis-extraction lemma v918387 in [P.M04045 92–96](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L92-L96) takes a tuple whose generated algebra has algebraic ambient extension.
Choose a transcendence basis inside its range.
Its cardinality equals the specified finite transcendence degree $r$.
Choose for every member of the basis an index of the original tuple representing it.
Reindex the chosen basis by $\operatorname{Fin}(r)$ via the cardinality equality.
This gives a function $e$ with $v\circ e$ a transcendence basis, without needing the original tuple to be independent over the new field.
The algebraicity-enlargement lemma w057683 in lines 98–100 permits changing both base field and generating set.
If every original generator lies in the intermediate field generated over $F$ by the new generators, the old generated algebra maps into that field.
Algebraicity over the old generated algebra therefore implies algebraicity over the new generated field, using the injective inclusion map.
The equivalence between the adjoined algebra and adjoined field in the algebraicity condition then gives the stated result.

The finite-generation assertion w796661, lines 101–108, assumes $k/Q$ is finitely generated and applies to the finitely generated field $M/k$, and an intermediate coefficient field $F$ whose image is finitely generated over $k$.
The algebra map $Q\to F$ is constructed by composition through $k$.
The scalar tower is the one induced by this composition.
The field image of $F$ is isomorphic to $F$ because the field map to $`M`$ is injective.
Finite type of that image transports to $F$.
The tower rules give finite generation of $M/F$ and of $F/Q$.
In the later application the finite-generation theorem for intermediate fields supplies the required image hypothesis.
These finite-generation checks allow application of the frame existence theorem and the dimension bound over $F$.

If a relative DVR is over $F$, then it is over $k$ by restriction of the scalar tower, as in w368547.
If the image of $F$ in $`M`$ is contained in the image of $K$, w995028 constructs an algebra structure $F\to K$ and both scalar towers $F\to K\to M$ and $k\to F\to K$.
Choose a preimage in $K$ for each element of $F$.
The map is a ring homomorphism because its composite with the injective map $K\to M$ is the given algebra map, so preservation of addition, multiplication, zero and one follows by injectivity.
The same injectivity checks compatibility of the two maps from $k$ to $K$.
This constructs actual compatible algebra structures, not merely an informal inclusion of fields.

### Elements that control the distance to a coefficient

The lemma w684590 in [P.M04045 116–127](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L116-L127) assumes the witness basis $v$ over $k$ and an element $t\in F$ whose image $\widetilde t$ in $`M`$ is transcendental over $K$.
For any $c\in K$ it produces a nonzero element $\phi\in F[\iota(v_j)]$ such that

$$
v_O(\phi)\le v_O(\widetilde t-\iota(c))
$$

for every valuation subring $O$ containing the images of $K$ and $F$.
The algebraicity of $K$ over $k[v_j]$ supplies a nonzero polynomial $Q$ over that coordinate algebra annihilating $c$.
Map it to $K[T]$, and evaluate it at $\widetilde t$ to define $\phi$.
The mapped polynomial is nonzero by injectivity of the coefficient inclusion.
Since $\widetilde t$ is transcendental over $K$, its evaluation cannot vanish.
The finite coefficient sum for $\phi$ belongs to $F[\iota(v_j)]$:
the mapped coefficients belong there by the inclusion of the coordinate algebra, and all powers of $\widetilde t$ are scalars from $F$.
The root relation at $c$ gives a polynomial factorization of the mapped polynomial as $(T-c)Q_1$.
Evaluation gives $\phi=(\widetilde t-\iota(c))Q_1(\widetilde t)$.
For a ring containing $K$ and $F$, the last factor is integral by the polynomial-membership lemma pm.
Multiplying by an element with value at most one proves the required bound.
The same $\phi$ works at every such ring.

Two basis facts in [P.M04045 129–146](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L129-L146) will be used to form the smaller frames.
If $v$ is independent over $k$ and $t$ is transcendental over $K$, their combined tuple $(t,\iota(v))$ is algebraically independent over $k$.
Under the assumed upper bound on $\operatorname{trdeg}_k M$, its cardinality shows that it is a transcendence basis.
If $g\ne0$, the tuple

$$
(\iota(g)t,\ \iota(gv_j)t)
$$

also is a transcendence basis when $\operatorname{trdeg}_k M=|\sigma|+1$.
The element $\iota(g)t$ is transcendental over $K$ by nonzero coefficient scaling.
The intermediate field generated by the displayed tuple contains that element and each $\iota(v_j)$, by dividing the some coordinate by the none coordinate.
The combined basis result and enlargement of the coefficient field give algebraicity of $`M`$ over the displayed tuple.
Its cardinality is the full transcendence degree, which gives independence as well.
The same statement applies with base field $F$ and an $F$-transcendence basis of $K$ once the scalar towers have been constructed.
Finally, when $F$ maps into $K$ and $\operatorname{trdeg}_F M=d+1$, the tower identity and the original degrees of $K$ and $`M`$ give $\operatorname{trdeg}_F K=d$.
The cancellation of the finite cardinal summand one uses the original option-indexed basis of $`M`$.

### Constructing a multiplier valid at every relative valuation

The main multiplier lemma w360882 in [P.M04045 154–207](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L154-L207) is needed when the given image of $F$ in $`M`$ is not contained in the image of $K$.
For its proof write the positive initial degree as $L=l+1$ and put

$$
b_o=\iota(gv_o)y^L,\qquad G=b_{\rm none},\qquad \Theta=y^{-2}.
$$

Assume that at every relative DVR over $k$ not containing all coefficients from $K$, for every uniformizer $\pi$, one has

$$
w588642(E,O,L,b_o\Theta^L\pi^{L-1},1).
$$

This is the first lifting assertion w031809 applied to the positive-degree uniform level control of the original witness elements.
The lemma will produce a common nonzero multiplier $\psi$ and a natural number $W$ with two properties.
Whenever all $b_o$ belong to a relative DVR over $F$, the element $\psi$ belongs to it.
At every relative DVR over $F$ one has

$$
w588642(E,O,W+1,b_o\psi\Theta^{W+1}\pi^W,1)
$$

for every index and every uniformizer.
In particular the second property is not restricted to rings containing all $b_o$.

Choose $t\in F$ with image $\widetilde t$ transcendental over $K$.
The lemma val for the generator $y$ gives a coefficient $c$ for $\widetilde t$.
Apply val again for the reciprocal generator $y^{-1}$ to obtain $c'$.
The construction of the preceding subsection gives nonzero $\phi,\phi'\in F[\iota(v_j)]$ with respective valuation bounds by the differences from $c,c'$.
Apply hom with $G=b_{\rm none}$ to the product $\phi\phi'$.
The identity $G\iota(v_j)=b_{\rm some(j)}$ supplies the grade-one generators.
Let $N$ be the exponent returned by hom and define

$$
W=LN+l,\qquad \psi=G^N\phi\phi'.
$$

Nonvanishing follows from $g,y,\phi,\phi'\ne0$.
The grade predicate that simply asserts membership in $O$ meets the hypotheses of hom whenever all $b_o$ are integral there and $O$ is relative over $F$.
Thus the first property of $\psi$ follows at every such ring.

For the second property consider first a relative DVR $O$ over $F$ that does not contain the whole image of $K$.
It is also relative over $k$ by restriction.
The assumed degree-$`L`$ bound for $b_o$ with the power $\pi^{L-1}$ implies the bound for
$b_o(\Theta\pi)^L$ at degree $`L`$.
The source uses the local determinant-bound multiplication rule for a scalar, with the extra uniformizer factor of value at most one.
For hom use the predicate

$$
A(r,x):=w588642(E,O,Lr,x(\Theta\pi)^{Lr},1).
$$

Scalars from $F$ satisfy grade zero using the degree-zero local predicate and relative valuation condition.
The bounds just established give grade one for $G$ and the $G\iota(v_j)$.
The addition rule applies at equal degrees because the twist is the same.
The multiplication rule applies because $(\Theta\pi)^{Lr}(\Theta\pi)^{Lr'}=(\Theta\pi)^{L(r+r')}$.
The fixed exponent $N$ from hom now gives control of $\psi(\Theta\pi)^{LN}$ at degree $LN$.
Multiply by the original bound of $b_o\Theta^L\pi^{L-1}$ at degree $`L`$.
The degree becomes $LN+L=W+1$ and the power of $\pi$ becomes $LN+L-1=W$.
This is the desired bound, using no integrality assumption on $b_o$ at this ring.

It remains to prove the bound at a relative DVR $O$ over $F$ containing all coefficients from $K$.
Every nonzero embedded coefficient from $K$ has value one.
In particular $\iota(gv_o g^N)$ has value at most one; only integrality is needed here.
For either $c$ or $c'$, the corresponding difference $\widetilde t-\iota(c)$ or $\widetilde t-\iota(c')$ lies in $O$.
The bounds for $\phi$ and $\phi'$ therefore give values at most one.
The determinant of the original frame $D$ on $z$ equals one by duality.
For any $s\in M$ the determinant on the option tuple $(s,\iota(z))$ equals

$$
\Delta_E(s,\iota(z))=E_{\rm none}(s).
$$

This follows from the block-triangular determinant identity and coefficient-frame compatibility.

In lines 190–196 the source proves an intermediate bound using a nonzero $s\in O$ satisfying

$$
v_O(E_{\rm none}(s))=v_O(s/y).
$$

In addition suppose that when $v_O(s)<1$ one has
$v_O(\phi\phi')\le v_O(s)$ and $v_O(\pi)\le v_O(s)$.
When $v_O(s)=1$, these last two inequalities hold from integrality of $\phi,\phi'$ and the uniformizer.
Thus both inequalities hold in either case.
Consequently $\phi\phi'/s$ and $\pi/s$ lie in $O$ by the valuation membership criterion and nonvanishing of $s$.
The tuple $(s,\iota(z))$ consists of integral elements.
Use it as the local determinant witness.
The element

$$
\iota(gv_o g^N)
 \frac{\phi\phi'}s
 \left(\frac\pi s\right)^W
 \left(\frac s y\right)^{W+1}
$$

has value at most $v_O(E_{\rm none}(s))^{W+1}$ because all the factors preceding $(s/y)^{W+1}$ are integral.
The determinant identity makes this the degree-$`(W+1)`$ local bound with factor one.
The algebraic identity in lines 197–201 identifies this element with $b_o\psi\Theta^{W+1}\pi^W$.
Indeed the powers of $s$ cancel since $-1-W+(W+1)=0$.
The power of $y$ in the target is $L(N+1)-2(W+1)=-(W+1)$, since $W+1=L(N+1)$.
The nonzero denominators $s,y$ justify this calculation.

To supply $s$, split according to the total order on $v_O(y)$ and one.
If $v_O(y)\le1$, take $s=y$.
The duality equation $E_{\rm none}(y)=1$ gives the required determinant-value equality.
When $v_O(y)<1$, val at $y$ bounds $v_O(\widetilde t-\iota(c))$ by $v_O(y)$.
The bound on $\phi$ and integrality of $\phi'$ imply $v_O(\phi\phi')\le v_O(y)$.
The uniformizer bound w317477 gives $v_O(\pi)\le v_O(y)$.
If instead $1\le v_O(y)$, take $s=y^{-1}$.
This is integral and nonzero.
The inverse derivative identity gives $E_{\rm none}(s)=-y^{-2}$, whose value equals that of $s/y$.
When $v_O(s)<1$, use the coefficient $c'$ from val for the reciprocal generator, the bound for $\phi'$, and integrality of $\phi$.
The corresponding uniformizer bound for $y^{-1}$ gives $v_O(\pi)\le v_O(s)$.
The intermediate local bound now applies in either case.
This completes the proof of w360882 with the same $\psi,W$ over all relative valuations, including the two ends and the rings not containing $K$.

### Simultaneous frame changes when the coefficient field lies in K

The basis extension theorem ext in [P.M82783 22–29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82783.lean#L22-L29) is used in the other case.
Given an $F$-transcendence basis $u$ of $K$ and the original $k$-transcendence basis indexed by $\sigma$, choose a transcendence basis of $F/k$.
Combining it with $u$ gives a $k$-transcendence basis of $K$.
Its index type is the disjoint union of the two basis index types.
Reindex via the cardinality equality with the original $\sigma$.
The embedding of the $u$-indices into $\sigma$ is induced by the corresponding summand inclusion.
Every coordinate outside this embedding comes from the chosen transcendence basis of $F/k$.
This yields a $k$-transcendence basis $v'$ extending $u$ in which all complementary coordinates lie in the image of $F$.
The map into the original index type is not necessarily an inclusion of a selected subfamily of the original basis; it is the embedding into the reindexed extended basis.

The determinant transfer w683317 in [P.M04045 151–153](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L151-L153) applies when two frames have determinants related by

$$
\Delta_D(x)=J\Delta_{D'}(x)\quad\text{for every tuple }x,\qquad J\ne0.
$$

A local degree-$`m`$ determinant bound for $gJ^m$ in frame $D$ is equivalent to the same bound for $g$ in frame $D'$.
Use the same integral tuple in both directions.
The factor $v_O(J)^m$ occurs on both sides and is positive, hence it cancels.
This works for any nonnegative degree, including zero, and the same value-group factor on both sides.

In v224196, [P.M04045 208–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M04045.lean#L208-L230), apply the frame theorem to the extended basis $v'$ and choose a $k$-frame $D_2$ dual to it.
The comparison with $D$ gives $J=\Delta_D(v')\ne0$.
Set $y'=y\iota(J)$.
It is transcendental over $K$ and generates $`M`$ over $K$.
The tuple $(y',\iota(v'))$ is a $k$-transcendence basis of $`M`$, by the combined basis theorem and the original dimension.
Choose its dual frame $E_2$.
Its determinant comparison with $E$ has factor

$$
\Delta_E(y',\iota(v'))=\iota(J)^2 .
$$

Indeed the block identity gives $E_{\rm none}(y')\iota(\Delta_D(v'))$.
By Leibniz and vanishing of $E_{\rm none}$ on coefficients, $E_{\rm none}(y')=\iota(J)$.
This explains why the second comparison factor is the square of the first.

Choose $F$-frames $D'$ on the smaller basis $u$ and $E'$ on $(y',\iota(u))$.
The latter tuple is a transcendence basis by the dimension $d+1$ and transcendence of $y'$ over $K$.
The finite-generation hypotheses descend to $F$.
The relative frame comparison rel for $D_2,D'$ applies because the excluded coordinates belong to $F$.
It identifies local determinant bounds without an extra factor at each relative DVR over $F$.
For the frames $E_2,E'$ use the embedding of option index types that keeps the none coordinate and embeds the some coordinates.
Any coordinate outside its range is a some coordinate outside the original embedding, so it belongs to the image of $F$ by the scalar tower.
The second relative comparison also applies.
Combining these comparisons with w683317 gives the two exact equivalences for every relative DVR over $F$:

```math
\begin{aligned}
&w588642(D,O,m,hJ^m,1)
 \ \Longleftrightarrow\ w588642(D',O,m,h,1),\\ &w588642(E,O,m,h\,\iota(J)^{2m},1)
 \ \Longleftrightarrow\ w588642(E',O,m,h,1).
\end{aligned}
```

The first equivalence concerns valuations of $K$ and the second valuations of $`M`$.
These two factors are subsequently cancelled against different powers of the generator.

### The two cases of the relative scaled-basis theorem

The transport lemma v674267 in [P.M37995 11–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37995.lean#L11-L16) is used in both cases of v892529.
The condition w391041 has two clauses at each relative DVR over $F$ and each output element $f_j$ of value at least one.
The first is local control of $f_j\Theta^m\pi^m$ at every uniformizer (weight zero).
The second is local control of $f_j\Theta^m$ when every input element $b_i$ is integral.
Suppose the condition holds for frame $E'$, factor $\Theta'$, input tuple $b'$ and output tuple $f$.
Suppose all local bounds with factor $(\Theta')^m$ transfer to those with $\Theta^m$ in frame $E$.
Also suppose integrality of all $b_i$ implies integrality of all $b'_i$ at each relevant ring.
For any index map $\varepsilon$ on the output tuple, with no bijectivity requirement, apply the first transfer to the element with the uniformizer twist and the second transfer to the untwisted element after using the integrality implication.
The commutation of the scalar factors allows the same transfer lemma for both clauses.
This gives w391041 for $E,\Theta,b,f\circ\varepsilon$.
There is no requirement to transfer membership of each $b'_i$ in the original graded span.

In the main theorem, first obtain the compatibility of $D,E$ on coefficient elements, transcendence and nonvanishing of $y$, and the block determinant formula for $(w,\iota(h))$ for arbitrary $w\in M$ and tuple $h$ in $K$.
The latter equals $E_{\rm none}(w)\iota(\Delta_D(h))$ because the none row vanishes on all embedded coefficient columns.
The scalar field $F$ has characteristic zero.
Finite generation of $M/F$ and of $F$ over the algebraic-number field follows from w796661 and the finite-generation theorem for intermediate fields.
Each $gv_o\in R_l$ by the witness hypothesis.
Positivity of all the original weights gives uniform level control of each of these elements via w605964.
It suffices to find a basis $f$ and degree $`m`$ satisfying the bound and differential condition for the original option-indexed tuple $b$.
The finite reindexing of $b$ then supplies the requested finite tuple of graded elements.

First suppose the image of $F$ is contained in the image of $K$ (lines 34–56).
Use w995028 for the scalar towers.
The transcendence degree of $K/F$ is $`d`$ by the tower calculation.
Since $v$ generates an algebra over which $K$ is algebraic, its generated algebra over $F$ also has algebraic ambient extension.
Extract $u_0=v\circ e$ as an $F$-transcendence basis for $K$, indexed by $\operatorname{Fin}(d)$.
Extend this basis to a $k$-transcendence basis as in ext and apply the simultaneous-frame-change result.
It gives $J,D',E'$ and $y'=y\iota(J)$.
The uniform level control on $gv_o$ transfers at degree $l$ to uniform level control of

$$
g'=\frac{g}{J^l},\qquad g'u_{0,i}
$$

in $D'$ over $F$.
For a relative valuation over $F$ restrict to $k$, use the original bound with the same uniformizer, and apply the first determinant equivalence after cancellation of $J^l$.
The source chooses the canonical weights for this finite tuple of coefficients.
The weighted-section theorem ensures they are positive and satisfy the finite-exception property.
It converts the uniform level controls into membership in the new weighted section space of degree $l$.
Nonvanishing of $g'$ and the basis property of $u_0$ give a witness over $F$.
Apply the dimension-$`d`$ induction hypothesis v413262 False $`d`$ $B$.
It supplies a positive degree $m\le B$, an $F$-transcendence basis $u$ and a nonzero multiplier $c$ in the corresponding section space, with the products $cu_i$.
There is no relative-algebraic-closedness hypothesis in this induction input.
Using the same weights and the lifting theorem w031809 gives the differential condition in the frame $E'$ for the coefficient tuple

$$
b'_o=\iota(g'u_{0,o})(y')^l
$$

and the output tuple $\iota(cu_o)(y')^m$.
Here $u_{\rm none}=1$.
The factor in that differential condition is $(y')^{-2}$.
The output tuple is a transcendence basis of $M/F$, since $(y')^m$ is transcendental over $K$ by positivity of $`m`$, and the scaled-coordinates lemma applies.
Reindex it by $\operatorname{Fin}(d+1)$.
For every $o$, $`b'_o`$ equals the corresponding original $`b_{o.map(e)}`$ by cancellation of $J^l$.
Thus integrality of the original tuple implies integrality of this smaller tuple.
The second determinant equivalence transfers the local bound with $(y')^{-2m}$ to that with $y^{-2m}$, since multiplication by $\iota(J)^{2m}$ cancels the generator scaling.
Apply v674267 to transfer both differential clauses to $E$ and the original tuple.
The degree bound $m\le B$ implies the required weaker bound $m\le(d+4)B$.

Now suppose there is an element $t\in F$ whose image $\widetilde t$ does not lie in the image of $K$ (lines 57–77).
It is transcendental over $K$ by w902978.
The tuple $(\widetilde t,\iota(v))$ is a transcendence basis over $k$, using the original dimension bound on $`M`$.
Its none coordinate already belongs to the image of $F$.
Enlarging the coefficient field therefore gives algebraicity over the $F$-algebra generated by just $\iota(v_i)$.
Extract a subfamily $\iota(v_{e(i)})$ indexed by $\operatorname{Fin}(d+1)$ which is a transcendence basis over $F$.
Choose its dual frame $D'$ on $M/F$.
The section-properties theorem gives a nonzero $c_0\in M$ with the frame comparison

$$
w588642(D',O,r,hc_0^r,1)
\ \Longleftrightarrow\ w588642(E,O,r,h,1)
$$

for relative valuations over $F$.
The nonzero factor here need not belong to $K$.

Write the original positive witness degree as $L=l+1$.
The first lifting statement w031809 gives the hypothesis of w360882 for the tuple $b$ and exponent $L-1$ of the uniformizer, since $\lceil L/L\rceil=1$.
Apply w360882 with the chosen $t$ to obtain the common nonzero multiplier $\psi$ and $W$.
Consider the tuple indexed by an option type over $\operatorname{Fin}(d+1)$ given by $`b''_o=b_{o.map(e)}\psi`$.
Its none entry is nonzero since $g,y,\psi$ are nonzero.
Dividing each some entry by the none entry gives exactly the extracted basis $\iota(v_{e(i)})$.
This cancellation is why the same common multiplier was necessary in all the entries.
Use the comparison with $D'$ to rewrite the degree-$`(W+1)`$ local bound for $b''_o$ with factor $y^{-2}$ as the bound with factor $y^{-2}c_0$ in the new frame.
The uniformizer exponent is $W$, since ceiling division of the positive degree $W+1$ by itself is one.
Thus the tuple satisfies uniform level control at degree $W+1$ with the required common scaling.
Apply the published lower-dimensional scaled-basis input v003300 with parameter $`d`$, bound $B$, the frame $D'$ of cardinality $d+1$, and factor $y^{-2}c_0$.
Its remaining hypotheses are precisely finite generation of the new base, nonvanishing of the scaling factor and the basis property of the ratios just verified.
It returns a basis $f$ over $F$ with positive degree $m\le(d+4)B$ and w391041 for $D',y^{-2}c_0,b'',m,f$.
If all original $b_o$ are integral at a relative DVR over $F$, then $\psi$ is integral by its first multiplier property.
All entries of $b''$ are consequently integral.
The determinant equivalence transfers both local clauses at degree $`m`$ from the factor $y^{-2}c_0$ back to $y^{-2}$ in $E$.
Applying v674267 with the identity output reindexing now proves the required differential condition.
This completes w811979 in the case where the given image of $F$ in $`M`$ is not contained in the image of $K$.
The two cases together give exactly the same bound and the same original graded input tuple after its finite reindexing.
In [P.M22716 61–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L61-L65), w889248 supplies all six inputs, including v003300 and w031809. The box-degree proof w103311 then uses the assembled result in [P.M22716 68–69](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L68-L69).

See [the rational-function coefficient lemmas](../../Edition/P/UniformPoints/R/RationalFunctionFiberBaseChange.lean#L17-L74),
[homogeneous multiplication and coefficient enlargement](../../Edition/P/UniformPoints/R/RationalFunctionFiberBaseChange.lean#L76-L158),
[the common fibre multiplier and simultaneous frame change](../../Edition/P/UniformPoints/R/RationalFunctionFiberBaseChange.lean#L164-L235),
[the extended basis](../../Edition/P/UniformPoints/T/TranscendenceBasisFromSubspace.lean#L27-L34),
and [the two-case differential transfer](../../Edition/P/UniformPoints/F/FiberDifferentialConditionTransfer.lean#L16-L82).

## Why the minimal-polynomial coefficient estimate is uniform in the valuation

The estimate used in the trace-space argument is itself a valuation-extension argument in [P.M82018 40–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L40-L76), rather than a choice of a single extension of a valuation. Write $F_0=k(z)$, suppose $[K:F_0]$ is finite, and retain the height predicate above.

**The integral-coefficient criterion.** In original `w315074`, for a subfield $F\subseteq K$ and a valuation subring $O$ of $K$, assume that $a$ lies in every valuation subring $V$ of $K$ containing the image of $O\cap F$. Then $a$ is integral over $O\cap F$. Indeed, if it were not, the integral closure of $O\cap F$ in $K$ would not contain $a$. The separation theorem for an integrally closed subring gives a valuation subring $V$ containing that integral closure but not $a$. This $V$ contains the required base ring, a contradiction. Since $O\cap F$ is a valuation subring of $F$, its fraction field is $F$ and it is integrally closed. The source compares the minimal polynomial of the integral element over the ring with the minimal polynomial over its fraction field. Thus

$$
(m_{a,F})_i\in O\cap F\quad\text{for all }i.
$$

This use of integrality concerns every extension valuation containing the base ring; the membership of $a$ in the initially chosen $O$ alone would not give the coefficient conclusion.

**Rescaling before using the criterion.** Fix $O$ containing $k$ and choose $\beta$ from $`\{1\}\cup\{z_i\}`$ so that $\beta\ne0$ and $v_O(\beta)=h_z(O)$. Let $r=\beta^c\in F_0^\times$ and $a'=a/r$. The minimal-polynomial formula for scaling roots gives, with $d=\deg m_{a',F_0}=\deg m_{a,F_0}$,

$$
(m_{a,F_0})_i=r^{d-i}(m_{a',F_0})_i
$$

for $0\le i\le d$. Coefficients at larger indices vanish. To bound the coefficient of the scaled element, the proof considers any $V$ with $O\cap F_0\subseteq V$. For $x\in F_0$ with $v_O(x)\le h_z(O)$ the quotient $x/\beta$ belongs to $O\cap F_0$. Thus

$$
v_V(x)\le v_V(\beta).
$$

Taking $x=1$ and $x=z_i$ yields $h_z(V)\le v_V(\beta)$. Also $V$ contains $k$. The original height condition on $a$ now implies $v_V(a)\le v_V(\beta)^c$, so $a'\in V$.
The integral-coefficient criterion applies to $a'$ and gives $v_O((m_{a',F_0})_i)\le1$. Multiplying back by $r^{d-i}$ proves the claimed estimate

$$
v_O((m_{a,F_0})_i)\le h_z(O)^{c(d-i)}.
$$

The proof works with the multiplicative valuation groups; no archimedean absolute values, logarithms or numerical choices of extensions of $O$ enter the bound. See [reading [`minpoly_coeff_mem_of_mem_all_extensions`](../../Edition/P/UniformPoints/H/HeightBoundedDerivationExtension.lean#L46-L57) and `scalar_descends`](../../Edition/P/UniformPoints/H/HeightBoundedDerivationExtension.lean#L46-L82).

**Evaluating shifted coefficient polynomials.** The companion lemma `ev` in [P.M82018 78–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L78-L91) takes $q\in F_0[X]$ with $q_i=n_i(m_{a,F_0})_{i+1}$, for natural integers $n_i$. For $i+1\le d$, the valuation of the term $q_i a^i$ is bounded by

$$
h_z(O)^{c(d-i-1)}h_z(O)^{ci}
=h_z(O)^{c(d-1)}
$$

because $n_i$ belongs to every valuation subring. For $i+1>d$ the term is zero. The sum inequality and $d\le [K:F_0]$ give $H(k,z,c[K:F_0],q(a))$. Both $m_{a,F_0}/X$ with its constant term discarded (the polynomial `divX`) and the formal derivative of the minimal polynomial have the required shifted coefficients, with $n_i=1$ and $n_i=i+1$, respectively.

**A bounded nonzero scalar from the base field.** If $a\ne0$, the constant coefficient of its minimal polynomial is nonzero. In [P.M82018 93–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L93-L103) the source sets

```math
r=-(m_{a,F_0})_0,\qquad
\psi=(\operatorname{divX}m_{a,F_0})(a).
```

Evaluating $m_{a,F_0}=X\operatorname{divX}m_{a,F_0}+(m_{a,F_0})_0$ at $a$ gives $r=\psi a$. The preceding two coefficient estimates show

$$
r\ne0,\qquad H(k,z,c[K:F_0],\psi),\qquad
H(k,z,c[K:F_0],r).
$$

This is the result `v111333` (reading [`exists_bounded_multiple_in_adjoin`](../../Edition/P/UniformPoints/H/HeightBoundedDerivationExtension.lean#L99-L109)). In particular, the base-field multiple used in P.M05357 comes from the constant coefficient of a minimal polynomial, and is not an arbitrary denominator introduced without a height estimate.

## Where a bounded polynomial guarantees an étale generator

The same scalar calculation controls the exceptional polynomials in the height and basis-change arguments. For [P.M82018 108–117](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L108-L117) assume characteristic zero, $z$ nonempty and algebraically independent, and $[K:F_0]\le s$. If $a\ne0$ and $H(k,z,c,a)$, the scalar $r$ just obtained lies in $F_0$ and satisfies $H(k,z,cs,r)$. Applying the valuation-to-degree input to $r$ gives a polynomial $p\in k[X_i]$ with $r=p(z)$ and $\deg p\le cs$; it is nonzero because $r$ is nonzero.
For a valuation subring $O$ containing $k$ and all $z_i$, one has $h_z(O)=1$. Thus $v_O(a)\le1$ and $v_O(\psi)\le1$. If moreover $v_O(p(z))=1$, then

$$
1=v_O(\psi)v_O(a)
$$

forces $v_O(a)=1$. This is the unit criterion `w225675`, reading `norm2`. The condition $v_O(p(z))=1$ says that $p(z)$ has nonzero residue. Mere nonvanishing in $K$ would allow $p(z)$ to lie in the maximal ideal.

**The polynomial ensuring the derivative is a unit.** In [P.M82018 119–135](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L119-L135), let $\theta$ generate $K/F_0$ and suppose some $\phi\ne0$ has $H(k,z,s,\phi)$ and $H(k,z,s,\phi\theta)$. Apply the nonzero scalar lemma to $\phi$, obtaining $r=\psi\phi\in F_0^\times$ with $\psi$ of height exponent at most $s^2$. Then the element

$$
t=r\theta=\psi(\phi\theta)
$$

also generates $K/F_0$ and satisfies $H(k,z,s^2+s,t)$. For the minimal polynomial $\chi$ of $t$, characteristic zero gives $\chi'(t)\ne0$. The shifted-coefficient estimate bounds its height by $(s^2+s)s$. Apply the unit criterion to this derivative to obtain $p\ne0$ with

$$
\deg p\le (s^2+s)s^2.
$$

At a valuation containing all coordinates of $z$ with $v_O(p(z))=1$, the minimal-polynomial coefficient estimate for $t$ puts all coefficients of $\chi$ in $O$. The polynomial is monic, it vanishes at $t$, and its evaluated derivative has valuation one. These are exactly the four clauses of the source's `IsEtaleGenerator` predicate. The earlier `derivationPreservationEtaleAdjoin` theorem (the argument `eta` here) extends preservation of the valuation ring from $F_0$ to $F_0(t)=K$. This conclusion applies to the given $\mathbb Z$-derivation, not just to a newly chosen derivation.

**Making finitely many other elements units at the same place.** In [P.M82018 137–156](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82018.lean#L137-L156), assume also a finite set $S$ of at most $s$ nonzero elements of $K$, with a multiplier of exponent $s$ for each element as for $\theta$. For $a\in S$, apply the unit criterion both to its multiplier $\phi_a$ and to $\phi_a a$, obtaining polynomials $p_a,q_a$ of degree at most $s^2$ each. At a valuation containing $z$, every polynomial evaluation over $k$ lies in $O$; therefore if the evaluation of a product is a unit then the evaluation of each factor is a unit. This is the divisibility lemma P.M82018 34–38. Consequently $v_O(p_a(z)q_a(z))=1$ implies $v_O(\phi_a)=v_O(\phi_a a)=1$, hence $v_O(a)=1$.
Multiply all $p_aq_a$ and the polynomial controlling $\chi'(t)$. The polynomial ring is a domain, so the resulting polynomial is nonzero. Its total degree is at most

$$
(s^2+s)s^2+2s^3=s^4+3s^3\le(s+2)^4.
$$

The last inequality is the explicit natural-number identity in line 156, with difference $5s^3+24s^2+32s+16$. At every valuation whose ring contains the coordinates of $z$ and where this product evaluates to a unit, each component polynomial evaluates to a unit. This simultaneously gives derivation preservation and unit values for every member of $S$. Compare [reading `norm2`, `exists_poly_derivation_extends`, `reduction_main`](../../Edition/P/UniformPoints/H/HeightBoundedDerivationExtension.lean#L114-L162).

## Changing the transcendence basis with a bounded presentation

A related use of the same trace-space argument is [P.M63374 144–209](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L144-L209). It retains the original generators rather than assuming that two transcendence bases have comparable heights without proof.

**The relation lemma for a full-size tuple.** In `rel`, let $n=|\iota|\le s$ and take a tuple $w$ indexed by $\operatorname{Option}(\iota)$, so its length is $n+1$. Suppose $\phi\ne0$ and the height conditions hold at exponent $c$ for $\phi$ and every $\phi w_i$. Retain the primitive generator $b$ with height exponent $c'$ and the finite-degree bound $s$. In contrast with P.M86469 23–50, no independent complement is required, because the original tuple already has $n+1$ entries. Put

$$
B_1=(s+1)c+c's+1,\qquad e_1=sB_1^s.
$$

If no nonzero relation of degree at most $(s+1)e_1$ vanishes at $w$, the exponent box gives $(e_1+1)^{n+1}$ independent monomials. Multiplication of every monomial by $\prod_i\phi^{e_1}$ preserves independence. Its height exponent is at most $(s+1)ce_1$, so the same trace-space estimate gives

$$
(e_1+1)^{n+1}\le s((s+1)ce_1+c's+1)^n
\le sB_1^n(e_1+1)^n.
$$

Cancellation would imply $e_1+1\le sB_1^n\le e_1$. This is the precise degree estimate used in the basis-change proof; the doubled contribution $2(s+1)c$ in P.M86469 belongs to the separate complement argument.

**A primitive element from a linear span.** The lemma [P.M63374 36–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L36-L54) first notes that a finite family generating $K$ over $k$ also generates it over a larger intermediate field $F$; if $K/F$ is algebraic, this is a finite extension. The second lemma finds a primitive element over $F$ in the $k$-linear span of such a family. To see why the span suffices, fix the canonical embedding $i_0:K\to\overline K$ over $F$. Each different $F$-embedding $\sigma$ has a proper equalizer subspace on that span: otherwise it would agree with $i_0$ on every member of the generating family, and then agree on $K$ by field-generation induction. Since $k$ is infinite and there are finitely many embeddings, their proper equalizer subspaces do not cover the span. An element outside all of them separates $i_0$ from every other embedding. The characteristic-zero primitive-element criterion implies that this element generates $K/F$. This argument gives a primitive element in a linear span, not the bounded integer weights of P.M19827 72–118.

In the application let $F_z=k(z)$ and $F_u=k(u)$ for the two given transcendence bases. Write $\theta_0$ for the original primitive element. The hypotheses give $[K:F_z]\le s$, a nonzero multiplier $\phi$ for $\theta_0$ and a nonzero multiplier $\psi$ for all $u_i$, with both multipliers and their indicated products of $z$-height exponent $s$. The finite field-generating family is $`\{\theta_0\}\cup\{z_i\}`$. Both extensions are algebraic because the two tuples are transcendence bases. The displayed family generates $K$ over each base field, so finite generation makes both extensions finite.

**A bound on every member of the original linear span.** The scalar lemma applied to $\phi$ replaces $\theta_0$ by a nonzero $F_z$-multiple which still generates over $F_z$ and has $z$-height exponent $s^2+s$. If $a$ lies in the $k$-linear span of the original generating family, then $H(k,z,s+1,\phi a)$ follows from the height submodule: the term $\phi\theta_0$ has exponent $s$, and each $\phi z_i$ has exponent at most $s+1$. The common nonzero multiplier for the tuple $(a,u)$ is $\phi\psi$. Its height and that of all its products with the tuple are at most $s+1+s$:

$$
(\phi\psi)a=(\phi a)\psi,\qquad
(\phi\psi)u_i=\phi(\psi u_i).
$$

Apply the full-size relation lemma with $c=s+1+s$ and $c'=s^2+s$. It gives a nonzero polynomial vanishing at $(a,u)$ with total degree at most

$$
M=(s+1)s\bigl((s+1)(s+1+s)+(s^2+s)s+1\bigr)^s.
$$

The independence of $u$ allows the leading-coefficient lemma to be used with respect to $u$, not $z$. Hence for every such $a$ there is $r_a\in F_u^\times$ with

$$
H(k,u,M,r_a),\qquad H(k,u,M,r_a a),\qquad
\deg m_{a,F_u}\le M.
$$

This establishes the key statement in P.M63374 191–200.

**Choose the new generator and control its exceptional polynomial.** Select a primitive element $t$ over $F_u$ from the original span, by the equalizer argument above. Its minimal-polynomial degree is the extension degree $[K:F_u]$, so $[K:F_u]\le M$. Replace $t$ by $\theta_1=r_t t$ for the multiplier from the key statement; then $\theta_1$ still generates over $F_u$ and has $u$-height exponent at most $`M`$.

The lemma [P.M63374 104–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63374.lean#L104-L113) applies the shifted-coefficient estimate to the derivative of the minimal polynomial of such a generator. Its derivative value has height exponent at most $M[K:F_u]$. The nonzero scalar lemma again produces a nonzero element of $F_u$ equal to this value times a bounded factor. The valuation-to-degree input represents this scalar as $p(u)$ for $p\ne0$ of total degree at most $M[K:F_u]^2\le M^3$. With all $u_i$ in a valuation subring containing $k$ and $v_O(p(u))=1$, the derivative is a unit and the minimal-polynomial coefficients are integral, exactly as in the preceding unit argument. Thus the new generator and its minimal polynomial satisfy the étale-generator condition at all such places. Unlike the unit criterion in P.M82018 108–117, this proof invokes the version of the valuation-to-degree lemma which also handles an empty basis.

**Recover bounded descriptions of the old basis.** Apply the key statement to each original $z_i$, and multiply its nonzero multipliers $r_{z_i}$ to get $\lambda=\prod_i r_{z_i}$. The product inequality gives the exponent $nM\le sM$ for $\lambda$. To bound $\lambda z_i$, split off $r_{z_i}$ from the product and use the height estimate for $r_{z_i}z_i$; the other $n-1$ factors have exponent $`M`$. Thus $H(k,u,sM,\lambda z_i)$ for every $i$ as well. This gives the original coordinates' new bounded presentation in the form required by the theorem. The growth lemma P.M63374 174–176 bounds the combined budget $M^3+sM$ by $\operatorname{ackIterate}(6,100,s)$. The degree and multiplier bounds are obtained separately before that combination. See [reading `rel` and `exists_bounded_basis_change`](../../Edition/P/UniformPoints/H/HeightBoundsForBasisChange.lean#L149-L214).

**The primitive element used in the descended field.** To relate the preceding linear-span construction to P.M05357, the auxiliary lemma [P.M86469 51–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M86469.lean#L51-L74) works with $D/\Omega/k$, where $\Omega=k(e)$, $D=\Omega(c_i)$ and $t$ is a transcendence basis of $\Omega/k$. Select $u$ as a transcendence basis of $D/\Omega$ from the finite family $(c_i)$. The combined tuple $(t,u)$ is a transcendence basis of $D/k$ by the tower theorem.
The proof first verifies the field equality $D=k(e,c)$ by induction on the adjoining operations in $\Omega(c)$, using generation by $e$ to include every scalar from $`\Omega`$. As the extension of $k(t,u)$ to $D$ is algebraic and finitely generated, it is finite. Apply the primitive-element-in-span lemma with the family $(e,c)$ and base $k(t,u)$ to obtain $\theta$ in its $k$-span satisfying

$$
D=k(t,u)(\theta)=k(\theta,t,u).
$$

This verifies the generation equality, not merely algebraicity of $D$ over the displayed field. In P.M05357 67–95 the previously chosen common multiplier controls all members of this span, hence $\theta$ too; and the positive transcendence degree follows from the nonalgebraic trace generator. The resulting relation for $(\theta,t,u)$ is the application of the complement version of the relation lemma above, with the exact budget of P.M86469 75–78. See [reading `exists_relative_generators_and_primitive`](../../Edition/P/UniformPoints/B/BoundedAlgebraicDependence.lean#L56-L83).

## Using that presentation to choose a bounded generic fibre power

The second assembly is [P.M41029 13–33](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M41029.lean#L13-L33), original `w058720` (reading [effective_descent_of_trace_bound](../../Edition/P/UniformPoints/E/EffectiveDescentInputAssembly.lean#L18-L38)). The conclusion in P.M16746 54–56 gives a tuple of points of the parameter fibre whose full relation ideal over $\overline{\mathbb Q}$, including the parameters, is contained in that of every other tuple of the same length in the fibre, and whose generated field contains a nontrivial general-type subfield.

The assembly begins with the dominance witness for the fibre and the bounded-generator result above it (P.M89462). First show that the given subfield lies in the field $K(\xi)$ generated by the generic fibre coordinates. Then obtain the bounded polynomial ratios with nonzero denominator. Let $c=C_1(s)$ be the bound for that result. The growth lemma [P.M19827 550–560](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L550-L560) chooses budgets $B,g,G$ satisfying

$$
\begin{aligned}
(s+2)(c+1)^s+s&\le B,\\
U(10,U(65,2s+2)+c+2)&\le g,\\
(g+2)^B+2B+g+1&\le G.
\end{aligned}
$$

The lemma also bounds $\operatorname{ack}(8,C+1)$ by $\operatorname{ackIterate}(8,100,s)$ whenever $C\le\operatorname{ackIterate}(7,100^2,U(3,G)+2)$. This implication holds for each such $C$ without assuming either bounding function is monotone.

In P.M41029 25–30 the preparatory field and relation lemmas construct the fields $\Omega,F,R,M$ and the presentation data needed by P.M05357. The leading-coefficient lemma supplies the primitive-element multiplier. The assembly invokes the trace-height result at $U(3,G)+2$, obtaining $D$, a basis of positive size, and its bounded equation. In lines 31–32 it uses the general-type algebraic-cover input via [P.M19827 533–549](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L533-L549), with the number of copies $\operatorname{ack}(8,C+1)$ for the presentation bound $C$.

The earlier fibre-power lemma [P.M19827 145–181](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L145-L181), original `fin`, constructs independent copies of the finitely generated field over $`\Omega`$. Their compositum is countable and embeds in the uncountable algebraically closed ambient field $K$. The independent copies of the positive-size relative transcendence basis of $D$ remain algebraically independent. Let $`M`$ be the compositum of the copies of $D$ inside the larger compositum of the copies of $R$. The cover input produces a general-type field $W$ over the original base, with $W\subseteq M$ and $`M`$ algebraic over $\Omega(W)$ (P.M19827 161–166). Its image cannot be the bottom field, since that would make a relative basis element algebraic over $`\Omega`$. The lemma transports all relations of the joint tuple to every tuple of the same length satisfying the individual fibre relations. Their relation ideals may differ. Finally P.M41029 33 uses the generic-fibre relation characterization in both directions to obtain actual fibre points and the universal relation inclusion, with the budget from the growth lemma. This is the input to the later polynomial obstruction on a generic fibre power.

## Why independent copies give the universal relation inclusion

The relation-transfer step in the preceding fibre-power construction is [P.M19827 119–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M19827.lean#L119-L143), original `w001061` and `w401430`, reading [`exists_linear_factor_of_ker_le`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L124-L128) and [`joint_relations_of_independent_copies`](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L129-L148). Let $\rho$ be a finite tuple in a field $R$ over $`\Omega`$, let $j_i:R\to E$ be $`\Omega`$-embeddings indexed by a finite set $I$, and let $x=(x_{i,l})$ be an array over another extension $K/\Omega$. Write $I_\Omega(z)$ for the kernel of evaluation over $`\Omega`$. Assume

$$
I_\Omega(\rho)\subseteq I_\Omega(x_i)\qquad(i\in I).
$$

The extra hypothesis on the embeddings is that for any linearly independent family $(b_a)$ in $R$ over $`\Omega`$, the family of products $\prod_{i\in I}j_i(b_{J(i)})$, indexed by all functions $J$ from $I$ into the index set of the family, is linearly independent over $`\Omega`$. The generic-compositum input supplies this extra independence across different copies.

**Factoring the row evaluations (lines 119–127).** For linear maps $f:V\to N$ and $g:V\to P$ with $\ker f\subseteq\ker g$, the source factors $g$ through $V/\ker f$, identifies this quotient with the range of $f$, and extends the resulting linear map on that range to $N$. The resulting $u:N\to P$ satisfies $u(f(v))=g(v)$. Apply this construction to the two polynomial evaluations at $\rho$ and $x_i$. For each $i$ we obtain an $`\Omega`$-linear map $u_i:R\to K$ satisfying

$$
u_i(Q(\rho))=Q(x_i)
$$

for every polynomial $Q$ over $`\Omega`$. The target row may satisfy additional relations. The next step uses only the linearity of $u_i$.

**Combining the row maps (lines 128–143).** Choose an $`\Omega`$-vector-space basis $b$ of $R$. The products $\prod_i j_i(b_{J(i)})$ are linearly independent by the hypothesis on the embeddings. Consequently the linear-combination map on finitely supported coefficient families of these products has zero kernel. Apply the same factorization lemma to it and to the linear-combination map on the corresponding products $\prod_i u_i(b_{J(i)})$. This gives an $`\Omega`$-linear map $\Lambda:E\to K$ with the prescribed values on all the basis products.

By multilinear extensionality on the basis $b$, these values imply

$$
\Lambda\left(\prod_{i\in I}j_i(r_i)\right)
=\prod_{i\in I}u_i(r_i)
\qquad(r_i\in R).
$$

For a monomial in the joint array variables, group its factors by row and apply this equality to $r_i=\prod_l\rho_l^{m_{i,l}}$. The defining property of $u_i$ evaluates this row monomial at $x_i$. Including the scalar coefficient and then using additivity proves, by polynomial induction,

```math
\Lambda\bigl(P((j_i(\rho_l))_{i,l})\bigr)=P(x)
\qquad(P\in\Omega[X_{i,l}]).
```

Thus any polynomial vanishing on the independent-copy array vanishes on $x$. The inclusion can be strict when the rows of $x$ satisfy additional relations.

**Using the inclusion over the original coefficient field (P.M19827 145–181).** In `fin`, $R$ is finitely generated over the countable field $`\Omega`$ by $\rho$, and $`\Omega`$ is relatively algebraically closed in $R$. For the given $n>0$, the generic-compositum input supplies $n$ copies $j_i$ of $R$ over $`\Omega`$, with a finitely generated compositum $`L`$ and the product-independence property above. Since $`L`$ is countable, the embedding hypothesis gives $\phi:L\to K$. Set $\xi_{i,l}=\phi(j_i(\rho_l))$. Injectivity identifies each row's kernel with $I_\Omega(\rho)$ and preserves the joint kernel.

For the original coefficient field $k$, let $e$ generate $`\Omega`$ over $k$. A polynomial over $k$ in the parameter and row variables can be evaluated first at $e$ in the parameter variables, leaving a polynomial over $`\Omega`$ in the row variables. The evaluation identity `ev` identifies this two-stage evaluation with the original joint evaluation. The preceding inclusion therefore yields the desired inclusion of the kernels over $k$ for the combined arrays $(e,\xi)$ and $(e,x)$, with the images of $e$ in $K$ understood. It applies to every $x$ satisfying the individual $`\Omega`$-relations.

For the other conclusion of `fin`, take the given transcendence basis $u$ of size $d>0$ for $D/\Omega$ and extend it by a transcendence basis of $R/D$. The generic-compositum input preserves algebraic independence of the combined copies of these bases. In particular the copies of $u$ are independent. The free-compositum lemma applied to the restrictions of $\phi\circ j_i$ to $D$ gives a field $`M`$ with embeddings $`j'_i:D\to M`$ and $`v:M\to K`$ whose compositions recover those restrictions. The copies generate $`M`$ over $`\Omega`$ and $`\operatorname{trdeg}_\Omega M=n\operatorname{trdeg}_\Omega D`$. This is the independent-compositum condition of P.M91941 11–12. The general-type input therefore gives a field $W/k$ of general type with $`M`$ algebraic over $\Omega(W)$. To see why $v(W)$ lies in the field generated by the combined tuple, first use generation by $e$ to include the image of $`\Omega`$, and then generation by $\rho$ in every copy of $R$ to include the image of every copy of $D$. These copies generate $`M`$. The general-type transport input applies to the field generated over $k$ by the image of $W$.

If this last field were the bottom intermediate field over $k$, every image of an element of $W$ would be a scalar from $k$ and hence algebraic over $`\Omega`$. Thus every element of $v(\Omega(W))$ would be algebraic over $`\Omega`$. Since $`M`$ is algebraic over $\Omega(W)$, transitivity would make $v(j'_0(u_0))$ algebraic over $`\Omega`$. But $v(j'_0(u_0))=\phi(j_0(u_0))$ belongs to the algebraically independent family above, using $D\subseteq R$. The indices exist because $n>0$ and $d>0$. This proves the nontriviality required in the fibre-power conclusion.

See the [reading factorization and relation proof](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L124-L148) and [reading fibre-power lemma](../../Edition/P/UniformPoints/E/EffectiveFieldAndRelationDescent.lean#L150-L186). The linear maps used in the relation argument are not the embeddings used in the general-type argument; the proof needs both constructions for different conclusions.

---

Previous · [Weighted coefficients and high-order series](HighOrderSeries.md)

Next · [Trace and relations between fibres](FibreRelations.md)
