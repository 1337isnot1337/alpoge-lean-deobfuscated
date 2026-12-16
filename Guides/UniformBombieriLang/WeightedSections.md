# Weighted sections and field generators

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Transferring the weighted sections under a change of coefficient field

The input w364420 in [P.M61470 54–56](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L54-L56) is assembled by w297448 in [P.M49911 150–186](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49911.lean#L150-L186).
It has two different conclusions: equality of spaces for a pulled weight function and comparison with a space for a new positive weight function specified by a finite tuple.
Keep the original field-extension and derivation-frame hypotheses, including relative algebraic closedness of the initial coefficient field and v810589 for the embedding.
Let $j:K\hookrightarrow L$ be the supplied embedding over $k$, with new coefficient field $F$.
Write $R_m(D,\mu)$ for the weighted section submodule w608293.
The frames $D,D'$ are dual to $z,j\circ z$, respectively.
The field-generation and transcendence-degree clauses of v810589 are used separately.
The field generated over $F$ by $j(K)$ is $L$.
For any target valuation ring $U$, the weight on $L$ is

$$
(j_*\mu)(U)=
\begin{cases}
1&j(K)\subset U,\\
\mu(j^{-1}U)&j(K)\not\subset U.
\end{cases}
$$

The first conclusion, for $\mu$ of generic multiplicity one, is

$$
R_m(D',j_*\mu)=\operatorname{span}_F j(R_m(D,\mu)).
$$

The second starts with a finite tuple $b$ in $K$, a positive degree $`w`$, and a weight function $`\mu'`$ positive at every target place.
Assume $j(b_i)\in R_w(D',\mu')$ for each $`i`$.
It concludes both the original uniform degree-$`w`$ condition on each $b_i$ and

$$
j(R_m(D,\mu_b))\subset R_m(D',\mu')\qquad(m\ge0),
$$

where $\mu_b$ is the least-positive-bound function w841755 for $D,w,b$ (with its specified maximum with one).
There is no generic-multiplicity-one requirement on $`\mu'`$ in this second assertion.
The comparison is not an assertion that $`\mu'`$ equals $j_*\mu_b$.

### Local valuation arithmetic

The local transport used in both assertions is developed in [P.M37117 9–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37117.lean#L9-L139).
Use multiplicative valuations throughout; integrality means value at most one.
Write $O=\phi^{-1}(U)$ for a map of fields $\phi$.
The lemma w321856 identifies the comparisons

$$
v_O(a)\le v_O(b)
\quad\Longleftrightarrow\quad
v_U(\phi a)\le v_U(\phi b).
$$

It uses equivalence of valuations with the same unit-sublevel set, not equality of their value groups.
The source proves this equivalence by identifying the two valuation subrings via the comap.
In w198004 any two uniformizers have equal value in the same ring.
Indeed, each has value strictly less than one and is dominated by the other by the maximality clause in w369767.
The proof of w630540 starts with a discrete valuation ring and chooses an irreducible element $\pi$.
Its value is strictly less than one because it is not a unit.
A nonzero element $a$ of the ring is a unit times a power $\pi^e$.
The unit contributes value one, so $v_O(a)=v_O(\pi)^e$.
If $a$ has value strictly less than one, the exponent cannot be zero.
Since $v_O(\pi)\le1$, every positive power has value at most $v_O(\pi)$.
The zero element satisfies that inequality directly.
This proves the maximality clause for $\pi$ and the simultaneous power representation for every nonzero integral element.
The latter representation will be used for the image of a source uniformizer.
The strict-comparison lemma w938749 uses the uniformizer property on $a/b$:

```math
v_O(a)<v_O(b)\ \Longrightarrow\ v_O(a/b)<1\ \Longrightarrow\ v_O(a)\le v_O(\pi b).
```

Division is legitimate because the strict inequality implies $v_O(b)>0$.
Thus a strict comparison is strengthened by one uniformizer factor.
In w408590 the image of a source uniformizer has value strictly less than one in $U$.
Otherwise the comparison of $1$ and $\pi$ would transfer back to the source.
Consequently $\phi(K)$ cannot be contained in $U$: the inverse of $\phi(\pi)$ has value greater than one.
This distinguishes the nontrivial restriction branch from the branch in which every source element is integral.
See [UniformizerTransferOfConductorBounds, lines 15–40](../../Edition/P/UniformPoints/U/UniformizerTransferOfConductorBounds.lean#L15-L40).

The integer estimates in v510590 and v952775 control the change of conductor exponent.
Use the source's natural-number ceiling division, including its defined value at denominator zero.
For arbitrary natural $m,\mu$,

$$
m\mathbin{\lceil/\rceil}\mu\le m.
$$

At $\mu=0$ this follows from the definition; at positive $\mu$ it follows from $m\le m\mu$.
For the second estimate take $r,\mu>0$ and suppose

$$
w\mathbin{\lceil/\rceil}r=c+1,\qquad
w\mathbin{\lceil/\rceil}\mu\le ec.
$$

The first equality implies $rc<w$, because otherwise the ceiling would be at most $c$.
The second inequality implies $w\le ec\mu$.
In particular $c>0$: if $c=0$, these inequalities force both $w>0$ and $w=0$.
Combining the inequalities gives $rc<e\mu c$, hence $r<e\mu$.
Over the natural numbers this implies $r+1\le e\mu$.
By the defining inequality for ceiling division,

$$
m\le (r+1)\bigl(m\mathbin{\lceil/\rceil}(r+1)\bigr)
\le \mu e\bigl(m\mathbin{\lceil/\rceil}(r+1)\bigr).
$$

Since $\mu>0$, the desired estimate is

$$
m\mathbin{\lceil/\rceil}\mu
\le e\bigl(m\mathbin{\lceil/\rceil}(r+1)\bigr).
$$

The successor in $r+1$ is essential to the later minimality argument.
The estimate does not require $m>0$.
See [P.M37117 35–43](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37117.lean#L35-L43) and [reading lines 41–49](../../Edition/P/UniformPoints/U/UniformizerTransferOfConductorBounds.lean#L41-L49).

### Expressing the local condition by a logarithmic determinant

Write $B_D(O,m,g)$ for w588642 with last argument one, and put

$$
J_D(u)=w707046(D,u),\qquad
\Lambda_D(u)=J_D(u)/\prod_i u_i.
$$

Here $J_D$ denotes the ordinary derivative determinant, not the logarithmic determinant.
The lemma all first shows that if $B_D(O,1,a)$ holds for every $a$, then it holds in every positive degree $`m`$.
Choose an element whose value is $\max(1,v_O(a))$, using surjectivity of the valuation.
The degree-one witness has determinant value at least this maximum.
Raising a value at least one to a positive power cannot decrease it.
The same integral tuple is therefore a witness at degree $`m`$.
The lemma w972648 permits replacing the element tested in $B_D$ by any element of smaller or equal value.
In swap, let $\varpi$ be a uniformizer of a source restriction and $\pi$ one of the target.
The image $\phi(\varpi)$ has value strictly less than one.
The maximality property of $\pi$ gives $v_U(\phi\varpi)\le v_U(\pi)$.
Raising the uniformizer comparison to any natural power $s$ and then multiplying by $v_U(\phi a)$ yields

$$
v_U(\phi(a\varpi^s))\le v_U(\phi(a)\pi^s).
$$

Downward closure of $B_D$ proves the swapped test.
There is no equality assumption on the source and target uniformizers.
These are [P.M37117 45–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37117.lean#L45-L54), [reading lines 51–60](../../Edition/P/UniformPoints/U/UniformizerTransferOfConductorBounds.lean#L51-L60).

The main rewriting lemma w553964 applies when $m>0$ and $c\le m$.
It gives the equivalent form of the twisted local test:

$$
B_D(O,m,g\pi^{m-c})
\quad\Longleftrightarrow\quad
\exists u,\quad v_O(g)\le v_O(\pi)^c v_O(\Lambda_D(u))^m.
$$

The tuple on the right is not required to lie in the ring.
The proof writes $m=c+s$ so that the twist exponent is exactly $s$.
It uses the published alternative for the frame at $O$.
In the first branch, the degree-one local condition holds on every field element.
The left side is automatic by all.
For the right side apply all to $g/\pi^c$.
Its integral witness $u$ gives $v_O(g/\pi^c)\le v_O(J_D(u))^m$.
If a coordinate $u_i$ is zero, the corresponding column of the ordinary derivative determinant is zero.
In that case both the determinant and its quotient by the product vanish.
Otherwise $\prod_i u_i$ is nonzero and integral, so division by it cannot decrease the determinant value.
This proves the right side also in this branch, including the possibility of a zero determinant.

In the other branch the frame alternative gives an adapted tuple $u$ and a distinguished coordinate $`i`$ which is a uniformizer.
Every coordinate is integral and the product of all coordinates other than $`i`$ has value at most one.
The coordinates are algebraically independent and in particular nonzero.
The supplied local Jacobian theorem identifies the local bound with the determinant bound for this fixed adapted tuple.
In comparing it to the logarithmic quotient, use

```math
v_O(J_D(u))\,v_O(u_i)\,/\,v_O(\textstyle\prod_j u_j)
\ge v_O(J_D(u)).
```

The two uniformizers $u_i,\pi$ have equal value.
For any value $x$, the identity used to cancel the twist is

$$
v_O(\pi)^c x^{c+s}v_O(\pi)^s
=(xv_O(u_i))^{c+s}.
$$

The forward implication follows by dividing the determinant comparison by the positive factor $v_O(\pi)^s$.
For the reverse implication take an arbitrary witness $y$ for the logarithmic comparison.
Choose the frame of derivations dual to the adapted tuple $u$.
The determinant change-of-frame identity expresses $J_D(y)$ as $J_D(u)$ times the determinant for that new frame at $y$.
The original adapted local logarithmic estimate bounds the latter determinant after division by the product of the coordinates of $y$ and multiplication by $u_i$.
After taking the $`m`$th power and using the same twist identity, the bound for $y$ implies the fixed adapted determinant bound.
This proves the equivalence without claiming that the logarithmic determinants of all tuples coincide.
See [P.M37117 58–84](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37117.lean#L58-L84) and [reading lines 64–90](../../Edition/P/UniformPoints/U/UniformizerTransferOfConductorBounds.lean#L64-L90).

### Ordinary transport and the stronger transport using a failed test

The next three results assume compatibility of the ordinary determinants with the map $\phi$.
In triv, when $\phi(K)\subset U$, all images of the original coordinates are integral.
The original tuple $z$ is dual to $D$ and has determinant one.
Thus $\phi\circ z$ gives an integral witness of determinant one in the target.
For $s\ge0$, the product $\phi(g)\varpi^s$ is integral. Here it suffices that $v_U(\varpi)<1$.
It satisfies the local test in every degree.
This is why the pull of a weight at a trivial restriction can be set equal to one.

In up the restriction $O$ is admissible over the original coefficient field.
The source local bound holds for every source uniformizer with exponent $m-c$, where $c'\le c\le m$.
The target test has exponent $m-c'$.
Choose a source uniformizer $\pi$ using the discrete-valuation-ring lemma.
For $m=0$ the twists and determinant powers disappear.
The source integral tuple can be mapped into $U$, and the comparison reduces to integrality of $\phi g$.
For $m>0$ apply w553964 to the source test to obtain

$$
v_O(g)\le v_O(\pi)^c v_O(\Lambda_D(u))^m.
$$

Transfer the comparison to $U$ by w321856.
Compatibility of the derivative determinant and products gives

$$
\Lambda_{D'}(\phi\circ u)=\phi(\Lambda_D(u)).
$$

The target uniformizer $\varpi$ dominates $\phi\pi$ in value.
It also has value less than one, so lowering the exponent from $c$ to $c'$ can only increase its power.
It follows that

$$
v_U(\phi g)\le v_U(\varpi)^{c'}v_U(\Lambda_{D'}(\phi\circ u))^m.
$$

The reverse direction of w553964 at $U$ supplies the asserted target test.
The proof uses the natural exponent comparison, not a bound on a ramification index.
See [P.M37117 91–107](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37117.lean#L91-L107), [reading lines 97–113](../../Edition/P/UniformPoints/U/UniformizerTransferOfConductorBounds.lean#L97-L113).

The transport v761359 is needed when the target weight cannot be compared directly with the source least bound.
Take $r,\mu,w>0$.
Suppose $g$ passes the degree-$`m`$ test for weight $r+1$ at every uniformizer of $O$.
Suppose $b$ fails the degree-$`w`$ test at $O$ for weight $r$, for a specified uniformizer $\pi$.
Assume $\phi b$ passes the degree-$`w`$ test at $U$ for weight $\mu$.
The theorem proves the target degree-$`m`$ test for $\phi g$ at weight $\mu$.
When $m=0$, it reduces immediately to up.
Otherwise put $C=m\mathbin{\lceil/\rceil}(r+1)$ and $M=m\mathbin{\lceil/\rceil}\mu$.
By w553964 applied to $g$ and $\phi b$, there are tuples $u,y$ with

$$
v_O(g)\le v_O(\pi)^C v_O(\Lambda_D(u))^m,\qquad
v_U(\phi b)\le v_U(\varpi)^{w\mathbin{\lceil/\rceil}\mu}v_U(\Lambda_{D'}(y))^w.
$$

The failed test implies, for this very same tuple $u$,

$$
v_O(\pi)^{w\mathbin{\lceil/\rceil}r}v_O(\Lambda_D(u))^w<v_O(b).
$$

Applying the strict-comparison lemma once strengthens this inequality by a uniformizer:

$$
v_O(\pi)^{w\mathbin{\lceil/\rceil}r}v_O(\Lambda_D(u))^w
\le v_O(\pi)v_O(b).
$$

Since $w,r>0$, write $w\mathbin{\lceil/\rceil}r=c+1$.
The image $\phi\pi$ is nonzero and integral, so the power representation for the target DVR supplies $e$ with

$$
v_U(\phi\pi)=v_U(\varpi)^e.
$$

Any target uniformizer initially chosen by the DVR theorem has the same value as $\varpi$.
After transferring the strict-test inequality and the bound on $g$ to $U$, set $a=v_U(\phi(\Lambda_D(u)))$, $d=v_U(\Lambda_{D'}(y))$ and $t=v_U(\varpi)$.
In this notation the three comparisons give

$$
v_U(\phi g)\le t^{eC}a^m,\qquad
t^{e(c+1)}a^w\le t^e v_U(\phi b),\qquad
v_U(\phi b)\le t^{w\mathbin{\lceil/\rceil}\mu}d^w.
$$

The target test requires a tuple with bound $t^M$ times its logarithmic determinant value to the $`m`$th power.
The source separates the cases $a<d$ and $d\le a$.

If $a<d$, the strict-comparison lemma in the target yields $a\le td$.
Since $t^{eC}\le1$ and $M\le m$, one obtains

$$
v_U(\phi g)\le a^m\le t^m d^m\le t^M d^m.
$$

The tuple $y$ is then the required target witness.
If $d\le a$, the candidate tuple is instead $\phi\circ u$.
When $a=0$, the first comparison forces $v_U(\phi g)=0$, since $m>0$.
This supplies the inequality for that tuple without cancellation of $a$.
For positive $a$, cancel $t^e$ in the second comparison (the uniformizer is nonzero).
Bound $d^w$ by $a^w$ in the third comparison and cancel $a^w>0$.
The result is

$$
t^{ec}\le t^{w\mathbin{\lceil/\rceil}\mu}.
$$

As $0<t<1$, this gives the reverse inequality on exponents,

$$
w\mathbin{\lceil/\rceil}\mu\le ec.
$$

Apply v952775 with the previously chosen $c$.
It gives $M\le eC$; thus $t^{eC}\le t^M$.
The mapped tuple now satisfies the desired comparison.
The reverse implication of w553964 finishes both branches.
This proof retains the failed source test at the smaller weight $r$; dropping that hypothesis would lose the exponent comparison.
See [P.M37117 108–139](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37117.lean#L108-L139) and [reading lines 114–145](../../Edition/P/UniformPoints/U/UniformizerTransferOfConductorBounds.lean#L114-L145).

### Mapping weighted sections and their generic weights

Return to [P.M49911 12–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49911.lean#L12-L40).
The lemma pp proves compatibility of pull with composition of field maps.
If the second map has its whole image in the tested ring, both sides give one.
Otherwise the weight is evaluated at its comap.
The membership test for the first image in that comap is precisely the test for the composite image in the original ring.
This verifies the equality even when a nontrivial restriction becomes trivial at the earlier field.

In w428124, a nontrivial restriction of an admissible target place is admissible over $k$.
The map sends every original coefficient into the image of the new coefficient field, which lies in the target place.
The published valuation restriction alternative supplies discreteness when the source image is not wholly contained.
The two facts give the required relative-place predicate.
In w379032, let $T$ witness generic multiplicity one for $\mu$.
The finite set witnessing it for $\phi_*\mu$ is the image of $T$ under the injective field map.
A target place containing this set either contains the entire source field (so the weight is one by definition), or restricts to an admissible source place containing $T$.
In the latter case the original generic multiplicity condition gives weight one.

For w529478 assume the frames on the two fields are compatible:

$$
D'_i(\phi x)=\phi(D_i x).
$$

The determinant comparison follows by applying this identity to all matrix entries.
For $g\in R_m(D,\mu)$ the weighted-section property supplies each original local test.
At a target place with trivial restriction use triv.
At a nontrivial restriction the pulled weight is exactly $\mu(O)$.
Both conductor exponents in up use $c=c'=m\mathbin{\lceil/\rceil}\mu(O)$.
The bound $c\le m$ follows from v510590.
Hence up proves the local target condition at every admissible place.
Membership of $\phi g$ in the target submodule follows by the defining span inclusion.
The argument establishes image inclusion without imposing generic multiplicity one.
See [WeightedSectionsUnderFieldMaps, lines 18–46](../../Edition/P/UniformPoints/W/WeightedSectionsUnderFieldMaps.lean#L18-L46).

### Descending a finite stable submodule over an algebraically closed coefficient field

The converse inclusion requires v417229 in [P.M49911 44–93](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49911.lean#L44-L93).
Here $F$ is algebraically closed, $V$ is a finitely generated $F$-submodule of $L$, and $V$ is stable under field self-maps fixing $j(K)$, mapping the coefficient field into itself and commuting with the target derivations.
The conclusion is

```math
V\subseteq\operatorname{span}_F\{j(a):j(a)\in V\}.
```

The supplied base-change property extends every $k$-automorphism $s$ of $F$ to a map $\alpha_s$ of $L$ fixing $j(K)$ and acting by $s$ on coefficients.
The proof checks that these extended maps commute with $D'$.
It suffices to check this on $j(K)$ and on $F$.
On $j(K)$ it follows from compatibility with $D$ and the fact that the map fixes the image.
On $F$ both derivative values vanish.
Induction over addition, multiplication and inversion then extends the identity to $L$, using field generation by the two sets.
The inverse automorphism on coefficients extends in the same manner.
The composite $\alpha_s\alpha_{s^{-1}}$ fixes $j(K)$ and $F$ pointwise.
The identical field-generation induction proves that this composite fixes every element of $L$.
The stability hypothesis therefore applies to all the chosen maps.
They also preserve the subalgebra $A=F[j(K)]$: this follows by subalgebra induction, using their action on the generators and coefficients.

First prove descent for an element of $V\cap A$.
The semilinear-span input v467982 is applied with the coefficients $F$, the embedded elements of $K$, and the maps $\alpha_s$.
The available automorphism-existence input v905798 provides the coefficient automorphisms required by that theorem.
For a scalar $c$ and $a\in K$,

```math
\alpha_s(c\,j(a))=s(c)j(a).
```

This is the semilinearity condition; it follows from multiplicativity and the two prescribed restrictions of $\alpha_s$.
The separate subalgebra-to-span input v179057 identifies membership in $A$ with the span needed by the semilinear theorem.
Thus any element in $V\cap A$ lies in the span of elements of $j(K)$ that belong to $V$.

It remains to handle a finitely generated submodule $V$ whose elements are not initially in $A$.
Since the field generated by $F$ and $j(K)$ is $L$, every element of $L$ is a quotient of elements of $A$.
For a finite set $S\subset L$, construct $r\in A$ nonzero with $rS\subset A$ by induction on $S$.
Start with $r=1$ for the empty set.
If the new element has presentation $a/b$ with $a,b\in A$ and $b\ne0$, replace $r$ by $rb$.
For the new element the product is $ra\in A$.
For an old element $x$, the product is $(rx)b\in A$.
The new multiplier is nonzero because both factors are nonzero in a field.
If the presentation uses $b=0$ in the totalized division convention, the new element is zero, so no change of multiplier is necessary.
This is the finite denominator lemma den.

Choose $S$ generating $V$ and let

```math
U=A/V=\{t\in L:tV\subset A\},
```

where the quotient notation on submodules denotes the multiplier submodule.
The common denominator $r$ belongs to $U\cap A$; the property on $S$ extends to its span by linearity.
The submodule $U$ is stable under all $\alpha_s$.
For $t\in U$ and $v\in V$, write

```math
\alpha_s(t)v=\alpha_s(t\,\alpha_{s^{-1}}(v)).
```

The inverse map preserves $V$, so the argument of the outer map lies in $A$.
The outer map preserves $A$, giving the required multiplier property.
Apply the previously proved descent for elements in the intersection with $A$, now to $U$ and $r$.
Because $r\ne0$, not every element of the embedded field belonging to $U$ can vanish.
Choose $j(a)\in U$ nonzero.
Then $j(a)g\in A$ for each $g\in V$.
The inverse $j(a)^{-1}=j(a^{-1})$ also lies in $A$.
Consequently $g\in A$.
The descent for $V\cap A$ now gives the asserted span inclusion for all $g\in V$.
The finite generation is used for the common denominator, not to conclude that the field extension is finite.
See [reading lines 50–99](../../Edition/P/UniformPoints/W/WeightedSectionsUnderFieldMaps.lean#L50-L99).

### Descending an individual local condition

The lemma v105279 in [P.M49911 95–122](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49911.lean#L95-L122) proves downward transfer at positive degree.
The target weight $`\mu'`$ must agree with the source weight on nontrivial restrictions.
Assume the pointwise adapted height bound for $j(a)$ at every target place; the goal is the source bound for $a$.
Fix a source admissible ring and a uniformizer $\pi$.
In the universal degree-one branch of the frame alternative, all supplies the required degree-$`m`$ bound directly.
Otherwise choose an adapted tuple $u$ and its distinguished index $`i`$.
The base-change hypotheses transfer transcendence-basis status to $j\circ u$.
The place-lifting theorem supplies a target place $U$ whose restriction is exactly the original source ring $O$, with the required adapted chart on $j\circ u$.
The proof identifies the restriction by proving both directions of membership in the valuation ring.
The target adapted-place theorem supplies an admissibility proof and a target uniformizer $\varpi$.
Apply the assumed target condition at this ring and this uniformizer.
The swap lemma replaces the target uniformizer in the twist by the image of $\pi$.
The target restriction is nontrivial because the image of $\pi$ has value strictly less than one.
The weight comparison hypothesis now replaces $\mu'(U)$ by the source weight.
Thus the test concerns the image of exactly the twisted source element, not a new element with an independent exponent.
Temporarily denote that element by $x=a\pi^{m-m\mathbin{\lceil/\rceil}\mu(O)}$.
The test supplies a tuple $y$ integral in the target ring and

$$
v_U(jx)\le v_U(J_{D'}(y))^m.
$$

Choose the target derivation frame dual to $j\circ u$.
The original local separation and monogenicity input produces an étale chart at the source adapted tuple.
The proof maps its rational-coordinate subfield into the corresponding target subfield by the field-adjoin inclusion.
The chart transfer v508129 provides the transported integrality and étale data.
The derivative-preservation input w374330 then bounds the determinant of the new dual derivations on the integral tuple $y$.
The bound is at most one.
Change the frame from $D'$ to these new derivations.
The factor introduced by this change is the determinant of $D'$ on $j\circ u$, which is $j(J_D(u))$ by compatibility.
Hence

$$
v_U(jx)\le v_U(j(J_D(u)))^m.
$$

The source determinant is nonzero because $u$ is a transcendence basis and both source frames are dual frames.
It follows that $j(x/J_D(u)^m)$ is integral in $U$.
As $U$ restricts to the chosen source place, $x/J_D(u)^m$ belongs to the source ring.
The source adapted tuple $u$ is integral by its adapted-place data.
Thus $u$ witnesses the desired original ordinary determinant bound.
This supplies every source local test and proves v105279.
The proof does not infer descent merely from the formal equality of the two derivative determinants: the chart integrality and the place lift are used before that equality.
See [reading lines 101–128](../../Edition/P/UniformPoints/W/WeightedSectionsUnderFieldMaps.lean#L101-L128).

### Passing to an algebraic closure and returning to the given coefficient field

For v044035 ([P.M49911 124–147](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M49911.lean#L124-L147)), let $m>0$ and let $\mu$ have generic multiplicity one.
The aim is the reverse span inclusion for a general $F$, without assuming $F$ algebraically closed.
Extend $F$ to its algebraic closure $\bar F$.
Use the supplied field-base-change existence theorem to choose a new field $L'$ and embedding $j':L\to L'$ over $F$.
Equip $L'$ with its $k$-algebra structure through the composition of the scalar maps.
The two scalar tower compatibilities follow from that construction.
The source verifies that if $T$ generates $L$ as a field over $F$, then $j'(T)$ generates $L'$ over $\bar F$.
Indeed, its field closure contains the entire image of $L$ by the field-adjoin induction, and the latter image generates $L'$ over $\bar F$.
This transfers the field-generation clause for the composite $j'j$.
The transcendence-degree clause follows by the two supplied degree equalities.
Finite generation for the original frame on $L$ likewise yields finite generation for the new field over $\bar F$.
Choose the frame $D''$ dual to the transported basis.
The frame-compatibility theorem makes the derivations commute with $j'$.
Apply w529478 to the given element $g\in R_m(D',j_*\mu)$.
The result is

```math
j'g\in R_m(D'',j'_*(j_*\mu))=R_m(D'',(j'j)_*\mu),
```

where the equality of weights is pp.
The new weight has generic multiplicity one by w379032 applied to the composite.
Therefore the section property w605964 gives finite generation of this new section submodule.

For any field self-map $\alpha$ of $L'$ fixing $(j'j)(K)$, mapping $\bar F$ into itself and commuting with $D''$, apply w529478 again.
The composite $\alpha j'j$ equals $j'j$ because $\alpha$ fixes this image.
The composition formula pp consequently identifies the resulting weight with the original weight on $L'$.
This proves the precise stability required by v417229.
Apply v417229 over the algebraically closed field $\bar F$ to express $j'g$ in the span of elements $(j'j)a$ belonging to the new section space.
Each such $a$ satisfies the source pointwise bound by v105279, since the pulled weight agrees with $\mu$ at every nontrivial restriction.
Using the section characterization converts that pointwise bound to $a\in R_m(D,\mu)$.
Thus

$$
j'g\in\operatorname{span}_{\bar F}\bigl(j'(j(R_m(D,\mu)))\bigr).
$$

The published span-descent theorem v037707 and the linear-independence part of the base-change property bring this membership back to $L$:

$$
g\in\operatorname{span}_F j(R_m(D,\mu)).
$$

No assumption that the original coefficient field itself is algebraically closed was introduced.
The algebraic closure was an auxiliary extension used for stable-submodule descent.
See [reading lines 130–153](../../Edition/P/UniformPoints/W/WeightedSectionsUnderFieldMaps.lean#L130-L153).

### Assembly of the two weighted-section statements

The proof of w297448 first packages the two frame-compatibility facts using the existing theorems v042171 and v387518.
Transcendence bases transfer to the new coefficient field, and dual derivations commute with the field map.
The scalar-tower identity supplies the coefficient-map condition needed in w428124 and w529478.
It then proves the equality of submodules by the two inclusions.

For degree zero, it uses the supplied lower-comparison theorem w790521 for the unweighted sections.
At every discrete place choose a uniformizer using w630540.
In the degree-zero adapted test both the twist and the determinant power simplify to one.
The equivalence w106561 identifies the resulting integrality condition with the unweighted test.
In the reverse direction of that equivalence the same degree-zero simplification supplies a weighted-section witness.
This accounts for the separate degree-zero branch; v044035 was proved only for positive degree.
At positive degree the converse inclusion is precisely v044035.
The image inclusion for every degree is w529478 extended by the span property.
Together these give the first clause of w364420.

For the second clause, let all $j(b_i)$ satisfy the weight-$`\mu'`$ bounds at degree $w>0$, with $`\mu'`$ everywhere positive.
The positive-weight part of w605964 first gives the uniform degree-$`w`$ bound for every $j(b_i)$.
This uniform bound is the adapted height test with constant weight $`w`$.
Apply v105279 at degree $`w`$ with the constant weight $`w`$ on both fields.
The required agreement on nontrivial restrictions is automatic for a constant function.
Each $b_i$ therefore satisfies the original uniform degree-$`w`$ condition.
For the remaining inclusion fix $g\in R_m(D,\mu_b)$ and an arbitrary target place $U$.
If the image of $K$ is contained in $U$, use triv.
Otherwise the restriction $O$ is admissible, and the source section condition gives the local test at $O$ for weight $\mu_b(O)$.
This weight is at least one by its definition.
Write $\mu_b(O)=s+1$ for a natural $s$.
If $s=0$, the source exponent in up is $c=m\mathbin{\lceil/\rceil}1=m$.
The target exponent parameter $c'=m\mathbin{\lceil/\rceil}\mu'(U)$ is at most $`m`$.
Thus up gives the desired test directly.
If $s>0$, the maximum-with-one definition and $s<s+1$ imply

```math
s<\inf\{r>0:\text{all the specified source tests for }b_i\text{ hold at weight }r\}.
```

Here the infimum is the natural-number sInf in the definition.
In particular $s$ cannot satisfy the predicate in this set.
Since $s>0$, failure of membership is failure of at least one of the local tests, rather than failure of the positivity condition.
Choose such an index $`i`$ and a uniformizer at which the source degree-$`w`$ test fails.
The given membership of $j(b_i)$ supplies the corresponding target test at weight $\mu'(U)$.
The membership of $g$ supplies its source test at weight $s+1$.
Now apply v761359 with $r=s$ and $\mu=\mu'(U)$.
Its required positivity assumptions hold by construction and by the hypothesis on $`\mu'`$.
It supplies exactly the target test at degree $`m`$.
As $U$ was arbitrary, the section characterization yields $jg\in R_m(D',\mu')$.
This proves the second clause without identifying the two weight functions or replacing the minimum-weight argument by an inequality assumed in advance.

The full assembly is [reading lines 156–192](../../Edition/P/UniformPoints/W/WeightedSectionsUnderFieldMaps.lean#L156-L192); the statement is [WeightedSectionBoundsByDimension, lines 59–61](../../Edition/P/UniformPoints/W/WeightedSectionBoundsByDimension.lean#L59-L61).
It enters the certificate assembly through [P.M22716 line 45](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L45).
The field-model and étale descent inputs remain calls to their published proofs, as do the semilinear span theorem, the frame alternative, and the local Jacobian estimate.
Neither the residue-power lifting w745613 nor the degree compression w496632 is proved by this passage.

## Completing the dimension induction for the degree of a basis witness

The geometric induction step used in the double-exponential bound is w922810 in [P.M61470 116–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L116-L119).
It is proved by w872102 in [P.M34301 8–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M34301.lean#L8-L42).
The numerical recurrence applied afterwards does not replace this proof: the step compares the lower growth estimate for the graded sections with an upper estimate obtained by descending through intermediate fields.
Take $b$ monotone with $b(0)>0$. In the witness problem ([P.M61470 36–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L36-L46)), $k/\overline{\mathbb Q}$ and $K/k$ are finitely generated. The weights are positive and have generic multiplicity one. This means there is a finite $T\subset K$ such that $\mu(O)=1$ for every admissible $O$ containing $T$.
The induction hypothesis is a bound $b(d)$ in each smaller dimension $d<n$, in the version that does not require relative algebraic closedness of the base.
The conclusion in dimension $n$ initially requires that algebraic elements over $k$ in $K$ belong to $k$.
The removal of that condition is a separate theorem at the end of this passage.
The box extraction and the basis-degree bound of a box are used below through their original interfaces w310173 and w018890.

### The upper growth estimate by field descent

In [P.M84011 11–21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84011.lean#L11-L21), let $K/k$ have characteristic zero and let $U$ be a $k$-submodule of $K$.
For an intermediate field $F$, write $r_F(i)$ for the `finrank` over $F$ of the $F$-span of $U^i$.
The abstract lemma allows infinite-dimensional spans, for which `finrank` is zero. In the application $U$ is finitely generated, so these ranks are the ordinary dimensions.
The submodule power $U^i$ uses multiplication in $K$.
Fix a nonnegative real constant $C$ and a positive antitone function $\tau$ on the natural numbers.
For each intermediate field $F$ relatively algebraically closed in $K$, the hypothesis on boxes is

$$
\operatorname{trdeg}_F K=d<n,\quad
\operatorname{Box}(k,F,U^j,N),\quad j>0
\quad\Longrightarrow\quad \tau(d)N\le j,
$$

where $F=K$ is included when $n>0$, since then $d=0<n$.
The extraction input at a field $F$ of positive remaining transcendence degree supplies a nontrivial intermediate extension $F'$ that is relatively algebraically closed in $K$.
It supplies a positive integer $j'$, a real number $r\ge0$, and a rank comparison for every intermediate field $E/F$ of transcendence degree $q$:

$$
r_F(i)\le(ri+1)^q r_E(i)
\qquad(i>0,\ j'\mid i).
$$

It also supplies positive integers $J',N'$ with a box over $F'$ in the $`J'`$th power of the $F$-span of $U$ and $rJ'\le CN'$.
The divisibility condition on $`i`$ is part of the extraction input and is retained in the induction.

The strong induction variable in v113546 is the remaining transcendence degree $d=\operatorname{trdeg}_F K$.
At an intermediate stage the data include a positive modulus $`j`$, an exponent $J$ and a positive box size $`N`$.
There is a box over $F$ in $U^J$, and a nonnegative real parameter $\rho$ with

$$
\rho J\le(n-d)CN.
$$

For all positive $`i`$ divisible by $`j`$, the accumulated estimate is

$$
r_k(i)\le P_d(i)r_F(i),\qquad
P_d(i)=\prod_{x=d}^{n-1}(nCi/\tau(x)+1).
$$

If $J\ne0$, the stronger estimate for an intermediate $E/F$ of transcendence degree $q$ is

$$
r_k(i)\le P_d(i)(\rho i+1)^q r_E(i).
$$

All the product factors are nonnegative because $C\ge0$, $\tau(x)>0$ and $i\ge0$.
These two rank inequalities are separately carried as induction hypotheses; the stronger one is not required when $J=0$.

At $d=0$, the algebraicity criterion for transcendence degree zero says that $K/F$ is algebraic.
Since $F$ is relatively algebraically closed in $K$, every element belongs to the image of $F$.
Thus the dimension of $K$ over $F$ is one.
This is how the source obtains finite dimension even though finite dimension was not a general hypothesis of the descent.
Every $F$-span of $U^i$ consequently has dimension at most one.
For any lower cutoff $`m`$, the index $i=j(m+1)$ is positive, divisible by $`j`$, and at least $`m`$.
Apply the accumulated estimate and replace $r_F(i)$ by one.
The interval of indices in $P_0(i)$ is precisely the initial range of length $n$.
This proves the frequently-at-top conclusion in the base case, not a bound for every $`i`$ without its divisibility constraint.

For positive $d$, apply the extraction input at $F$.
Write $d'=\operatorname{trdeg}_{F'}K$.
The strict dimension drop follows from the nontriviality of $F'/F$ together with the relative algebraic closedness condition on $F$.
Write $d=p+d'$ with $p\ge1$.
The tower identity for transcendence degree gives $\operatorname{trdeg}_F F'=p$.
We must preserve the old rank information while using the new extraction comparison.
The source chooses a nonnegative parameter $s$ with $s\le r$, $sJ\le(n-d)CN$ and the stronger rank estimate with factor $(si+1)^q$ for indices divisible by $jj'$.
If $rJ\le\rho J$, choose $s=r$.
Then the bound on $sJ$ follows from the previous budget.
Compose the previous accumulated rank inequality with the new extraction comparison at $E$.
The required indices are multiples of both moduli, as follows from divisibility by their product.
If $rJ>\rho J$, choose $s=\rho$.
Since $J\ge0$, this inequality implies $\rho<r$.
It also implies $J\ne0$, so the previous stronger rank estimate is available.
The source uses exactly that estimate in this case.
The choice avoids increasing the old budget when bringing the new rank comparison into the induction.

The boxes are combined in [P.M84011 45–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M84011.lean#L45-L57).
The new box over $F'$ can be raised to the $`N`$th power, multiplying its size by $`N`$.
The old box over $F$ can be raised to the $`N'`$th power, multiplying its size by $`N'`$.
The box-stability input w230998 then combines them along the field tower.
The new box over $F'$ has exponent $JN'+J'N$ and size $NN'$.
In rewriting the submodule in the extraction input the source uses w066715:
the $`i`$th power of the $F$-span of $U$ equals the $F$-span of $U^i$.
This identity follows from the product-of-spans identity and the transitivity of scalar extension for spans.
It is used here to ensure that the combined box concerns powers of the original $k$-submodule.
The nonnegative parameter $s$ satisfies

$$
s(JN'+J'N)
\le (n-d)CNN'+CNN'
\le (n-d')CNN'.
$$

The first summand uses $sJ\le(n-d)CN$.
The second uses $s\le r$ and $rJ'\le CN'$.
The last inequality uses $d-d'=p\ge1$.
The calculation is valid also when $J=0$.
Both $`N`$ and $`N'`$ are positive.

The hypothesis on boxes over smaller-dimensional fields applies to $F'$ viewed as an intermediate field over $k$.
It bounds $\tau(d')NN'$ by $JN'+J'N$.
Multiply by $s\ge0$ and combine with the previous inequality.
Cancel the positive factor $NN'$ to obtain

$$
s\tau(d')\le(n-d')C\le nC.
$$

For every $x$ in the interval $d'\le x<d$, antitonicity gives $\tau(x)\le\tau(d')$.
Thus $s\tau(x)\le nC$.
Dividing by the positive $\tau(x)$ and multiplying by the nonnegative $`i`$ gives

$$
si+1\le nCi/\tau(x)+1.
$$

Multiplying these $p$ inequalities yields a bound for $(si+1)^p$ by the product of the new factors on the interval $[d',d)$.
Combining this product with the old $P_d(i)$ gives $P_{d'}(i)$.
For an intermediate field $E/F'$ of transcendence degree $q$, the tower formula gives $\operatorname{trdeg}_F E=p+q$.
Apply the stronger estimate with exponent $p+q$ and absorb the first $p$ factors just as above.
The remaining factor is $(si+1)^q$.
For $E=F'$ the remaining exponent is zero, giving the ordinary accumulated estimate.
This establishes both rank inequalities for the next induction stage.
The modulus is now $jj'$, the box is the combined one, and the parameter is $s$.
The strict decrease to $d'$ permits the strong induction hypothesis.
No bound on the number of descent stages other than the dimension decrease is needed.
The resulting conclusion is

$$
\exists^\mathrm{freq} i\to\infty:\quad
r_k(i)\le \prod_{x<n}(nCi/\tau(x)+1).
$$

### Using the explicit intermediate-field extraction theorem

The wrapper w102136 in [P.M45922 9–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45922.lean#L9-L31) supplies the extraction input required by v113546.
Here $K/k$ is finitely generated, $k$ is relatively algebraically closed in $K$, $U$ is finitely generated and nonzero, and its ratios generate $K$.
Take $n=\operatorname{trdeg}_k K$. The constant for the descent is $C=2^{2(n+2)^2}$.
For any coefficient field $F$ encountered in the descent, $K/F$ remains finitely generated: use the same finite generating set as for $K/k$.
The $F$-span of $U$ is finitely generated by the same finite set of vectors as the original $k$-span.
Its ratios generate $K$ over $F$ since the original ratios already generate over $k$.
Characteristic zero transfers from $k$ to $F$ by injectivity of the algebra map.
Apply w310173 to this span in dimension $d$.
It returns a nontrivial relatively algebraically closed field $F'$ and positive parameters $j,T,j'$ together with a box of size $`N`$.
The rank comparison w915899 concerns powers of the $`j`$th power of the $F$-span.
Its parameter $T$ is a natural number.
For indices $`i`$ divisible by $`j`$ write $i=ja$.
The rank comparison becomes the desired estimate with real parameter $r=T/j$:

$$
r_F(i)\le(ri+1)^q r_E(i).
$$

The equality of the two versions of the span under scalar extension is w066715.
The equality $r(ja)=Ta$ uses $j>0$.
The box exponent for the original $F$-span is $J=jj'$.
The quantitative part of w310173 gives $Tj'\le 2^{2(d+2)^2}N$.
Positivity of $T,j'$ forces $N>0$.
Since $d\le n$, the right-hand constant is at most $C$.
Consequently $rJ=Tj'\le CN$, as required by the abstract descent.
The wrapper starts that descent with $F=k$, $d=n$, $j=1$, $J=0$, $N=1$, $\rho=0$.
The trivial box condition follows from nonvanishing of the zeroth submodule power and the first clause of w230998.
The accumulated product is empty and the rank comparison reduces to the identity for a $k$-span.
The stronger estimate has the false premise $J\ne0$.
This proves w108477 with the exact constant in its statement.

### Choosing the least degree and the shifted induction weights

Return to [P.M34301 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M34301.lean#L8-L22).
There is some witness degree $l'$; choose the least degree $l$ satisfying $L_l(D,\mu)$.
In particular $l>0$.
Set $\beta(0)=1$ and $\beta(d+1)=b(d)$.
Monotonicity follows at zero from $b(0)>0$ and at successors from monotonicity of $b$.
Thus every $\beta(d)$ is positive.
The original product over the smaller dimensions equals the product over the shifted range:

$$
\prod_{d<n} b(d)=\prod_{d<n+1}\beta(d).
$$

Put $A=32(n+3)^3$.
The proof splits according to whether $l\le2A\beta(n)$.
The small case is the numerical lemma w445136 in P.M63908 47–50.
Since every other factor is at least one, $\beta(n)$ is at most the product of all the shifted weights.
The numerical size estimate described below bounds $2A$ by $2^{4(n+3)^3}$.
This immediately gives the required induction bound in that case.

In the other case $l>2A\beta(n)$.
The auxiliary field is $M=K(Y)$ with $Y$ the rational-function indeterminate.
The lemma v439092, [P.M63908 8–17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63908.lean#L8-L17), proves its finite generation over $k$, the transcendence-basis condition for the tuple $(Y,z)$ and relative algebraic closedness of $k$ in $M$.
Finite generation uses generation of $M$ by the single indeterminate over $K$ and the tower rule.
The new indeterminate is a transcendence basis over $K$, so combining the bases and reindexing by the option type gives the displayed basis over $k$.
For the last property an element of $M$ algebraic over $k$ is algebraic over $K$.
A rational function that is not constant is transcendental over $K$.
Therefore this element is a constant from $K$, and relative algebraic closedness of $k$ in $K$ puts that constant in $k$.
The source chooses a dual derivation frame on $M$ for this enlarged basis.
The graded-span growth input w329354 yields a positive $J$ and a submodule

$$
U=v844034(D,\mu,Y,2lJ)
$$

whose ratios generate $M$.
Its powers satisfy the lower estimate

$$
l(iJ)^{n+1}\le(n+1)!r_k(i)
$$

for every positive $`i`$.
The submodule is finitely generated and nonzero.
Indeed the lower estimate at $i=1$ excludes the zero submodule since $l,J>0$.
The product rule for the graded spans proves by induction that the $`(j+1)`$st power of the span at degree $c$ is contained in the span at degree $(j+1)c$.

To apply the upper growth bound in dimension $n+1$, choose

$$
\tau(d)=\frac1{4A\beta(d)J}.
$$

All denominators are positive.
Monotonicity of $\beta$ gives antitonicity of $\tau$.
We must check the box hypothesis for every relatively algebraically closed intermediate $F$ with $\operatorname{trdeg}_F M=d<n+1$.
Suppose there is a box over $F$ in $U^j$ of size $`N`$, where $j>0$.
If $N=0$, the required inequality is immediate.
Otherwise the power containment for graded spans carries the box into the graded span of degree $w=2ljJ$.
The source performs this by composing the witness inclusion in the box data with the submodule power containment.
The degree is positive.
Let $t=\lfloor w/N\rfloor+1$, so $w\le tN$.
The box degree theorem w018890 now supplies a basis witness of degree $m\le A\beta(d)t$.
For $d=d'+1$ its required smaller-dimensional bound is $b(d')=\beta(d)$, available because $d'<n$.
For $d=0$ no such predecessor hypothesis is needed.
The other hypotheses are exactly those of the box degree theorem: positive bound, relative algebraic closedness over $F$, and the specified transcendence degree.
Leastness of $l$ implies $l\le m$.
Since $\beta(d)\le\beta(n)$, the large case implies $2A\beta(d)<l$.

The arithmetic lemma v455516, [P.M63908 18–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63908.lean#L18-L22), now applies with $C=A\beta(d)$.
It assumes $2C<l$ and $l\le C(\lfloor2ljJ/N\rfloor+1)$.
Multiplying the latter inequality by $`N`$ and using the division remainder bound gives

$$
lN\le C(2ljJ+N).
$$

The first hypothesis gives $2CN\le lN$.
Combining these inequalities gives $lN\le4CljJ$ and hence $N\le4CjJ$, since $l>0$.
This is precisely $\tau(d)N\le j$.
Thus every box required by the upper growth theorem has the needed inequality.
The argument uses the least witness degree in an essential way; an arbitrary degree with a witness would not provide the lower bound $l\le m$.

### Comparing the upper and lower growth bounds

The lemma v655071 in [P.M63908 32–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63908.lean#L32-L46) compares the lower estimate with the frequently-at-top upper estimate in dimension $n+1$.
Choose one positive integer $`i`$ at which the upper estimate holds.
There is such an integer because the upper estimate holds frequently at the at-top filter.
Writing $D_0=(n+1)2^{2(n+3)^2}$, the upper factors are

```math
D_0 i\,4A\beta(d)J+1.
```

The expression is a natural number cast to the reals, so the inequality converts back to the natural-number rank bound.
Each product term without the final one is positive.
Hence adding one is at most doubling that term.
The resulting bound for each factor is $`D_0\,8A\,\beta(d)(iJ)`$.
Multiplying over $d<n+1$ yields

```math
r_k(i)\le (D_0\,8A)^{n+1}
(iJ)^{n+1}\prod_{d<n+1}\beta(d).
```

Substitute into the lower estimate and cancel the positive power $(iJ)^{n+1}$.
This gives

```math
l\le(n+1)!(D_0\,8A)^{n+1}
\prod_{d<n+1}\beta(d).
```

The constant estimate size, [P.M63908 23–31](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M63908.lean#L23-L31), bounds the first two factors by $2^{4(n+3)^3}$.
It uses $n+3\le2^{n+3}$, $n+1\le2^{n+3}$ and $(n+1)!\le(n+1)^{n+1}$.
Replace each of the factors $n+1$ and $n+3$ by those powers of two, while keeping the explicit powers $8=2^3$ and $32=2^5$.
The exponent after collecting powers is bounded above by $4(n+3)^3$ using the nonnegativity of $n^2,n^3$.
The same size estimate also bounds $2A$ in the small case: the other factors of the size expression are positive and its exponent $n+1$ is positive.
Both cases therefore give the original result

$$
l\le 2^{4(n+3)^3}\prod_{d<n}b(d).
$$

This completes w872102 and explains the factor in the subsequent numerical recurrence.

### Removing relative algebraic closedness without changing the degree

The second assembly w547041 in [P.M02004 8–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02004.lean#L8-L22) takes a bound valid under relative algebraic closedness and proves the version without that hypothesis.
It does not enlarge the bound.
Take $F$ to be the relative algebraic closure of $k$ in $K$.
The construction w220534 in [P.M81389 13–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81389.lean#L13-L23) supplies the field and scalar-tower structures with $F$ finitely generated over $\overline{\mathbb Q}$ and $K$ finitely generated over $F$.
The finite generation of the relative algebraic closure as an intermediate field follows from finite generation of $K/k$.
The algebraic closure here means the subfield of elements of $K$ algebraic over $k$, not a separately adjoined algebraic closure of $K$.
An element of $K$ algebraic over $F$ is algebraic over $k$ by transitivity and hence belongs to $F$.
Thus $F$ is relatively algebraically closed in $K$.
Because $F/k$ is algebraic, a tuple is a transcendence basis over $k$ if and only if it is one over $F$.

The relative discrete valuation conditions over the two fields also agree by w628036, [P.M81389 7–12](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M81389.lean#L7-L12).
The discrete-valuation-ring condition is unchanged.
If the ring contains $k$, every element of $F$ is integral over $k$ and therefore integral over the ring.
A valuation ring is integrally closed in its fraction field, so it contains the image of $F$.
The reverse containment follows by the scalar-tower identity.
The equivalence is for the same valuation subring of $K$, not for a choice of a new extension of that valuation.
In particular the generic-multiplicity-one hypothesis transfers using the same finite set of witnesses.

Choose a derivation frame $D'$ over $F$ dual to the original coordinate tuple.
This is possible by preservation of the transcendence basis.
The frame comparison clause of w605964 gives $c\ne0$ and an equivalence of local determinant bounds over $F$ after multiplying by $c^m$ at degree $`m`$.
Using the equivalence of relative valuation conditions and commuting $c^m$ with the uniformizer twist gives

$$
gc^m\in R_m(D',\mu)\quad\Longleftrightarrow\quad
g\in R_m(D,\mu).
$$

The membership equivalences with the adapted predicates are used at both ends of this calculation.
For a witness at degree $`m`$ over $k$, replace its nonzero multiplier $g$ by $gc^m$.
The coordinate tuple remains a transcendence basis over $F$.
For each product with a basis coordinate, the membership equivalence gives membership in the new section space.
Conversely for a witness over $F$, divide its multiplier by $c^m$.
Nonvanishing and the inverse membership equivalence follow because $c\ne0$.
Both directions preserve the witness degree exactly.
Apply the original bound over $F$ using the transferred witness, the same positive weights, and the same dimension.
Its output degree is within the unchanged bound, and the inverse witness transport gives a witness at that degree over $k$.
This is w491596, which is applied after each geometric induction step in the numerical assembly of the double-exponential bound.

See [the upper growth descent](../../Edition/P/UniformPoints/S/SubspaceGrowthByFieldDescent.lean#L14-L81),
[its explicit wrapper](../../Edition/P/UniformPoints/E/ExplicitSubspaceGrowthBound.lean#L14-L36),
[the comparison of lower and upper growth](../../Edition/P/UniformPoints/C/CountingBoundsForPositiveWeights.lean#L13-L55),
[the dimension induction](../../Edition/P/UniformPoints/T/TranslationAndVolumeAssembly.lean#L13-L47),
[the relative algebraic closure](../../Edition/P/UniformPoints/A/AlgebraicBaseChangeAndDimension.lean#L12-L28),
and [the witness transport](../../Edition/P/UniformPoints/G/GradedBoundsUnderBaseExtension.lean#L13-L27).

## Why sufficiently high regular ratios generate the function field

The ratio-generation theorem used to choose the common denominator below is not merely a consequence of the definition of general type.
It is the specialization to weight one of a theorem about determinant-controlled sections with varying valuation weights.
The assembly is [P.M83751 8–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83751.lean#L8-L24) (original w105376), using the controlled-ratio theorem from [P.M78904 96–113](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L96-L113).
The latter uses both a bounded-degree witness theorem and a large-degree generation theorem; the cutoff comes from their combination.
This passage follows those calls and the direct auxiliary proofs in P.M88234 and P.M79677.

### The weighted section criterion and its zero-degree case

Fix a characteristic-zero base field $k$, a finitely generated extension $K/k$, a transcendence basis $z=(z_i)_{i<n}$, and derivations $D_i$ dual to $z$.
The matrix of the values $D_i(z_j)$ is the identity.
The controlled-ratio theorem also assumes that elements of $K$ algebraic over $k$ belong to the image of $k$.
This last assumption is the relative algebraic closedness predicate v775441, not algebraic closedness of the whole field $K$.
For a function $\mu$ assigning a natural number to every valuation subring, let $V_m(\mu)$ be the $k$-span of the elements satisfying the adapted height predicate w141995 with value-group bound one.
The definition in [P.M61470 17–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L17-L19) uses a span, not a priori a subalgebra.
The separate weighted-section properties theorem proves that membership is equivalent to the original adapted height predicate.
It is this equivalence that permits repeated application of the valuation inequalities to elements already known to belong to the span.

For each discrete valuation ring $O$ containing the image of $k$ and each uniformizer $\pi$, the determinant condition controls

$$
v_O\bigl(g\pi^{m-\lceil m/\mu(O)\rceil}\bigr).
$$

The exponent uses the source's natural-number ceiling-division convention, including its zero-denominator case.
The required upper bound is the $`m`$th power of the valuation of a determinant of the $D_i$ evaluated on a tuple of elements of $O$.
For general value-group bounds, the predicate w141995 also includes a multiplicative factor in that inequality.
Here the factor is one.
In [P.M45545 8–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45545.lean#L8-L16), the field generated over $k$ by all ratios of pairs of determinant-controlled elements at degree $`m`$ is w546738.
The lemma [P.M88234 13–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L13-L27) identifies the determinant condition phrased with irreducible elements of $O$ with the adapted-height formulation.
In a discrete valuation ring, irreducibility of $\pi$ means that its principal ideal is the maximal ideal.
Membership in the principal ideal is the inequality $v_O(a)\le v_O(\pi)$, expressed by divisibility in the ring.
Membership in the maximal ideal is $v_O(a)<1$.
Thus an irreducible $\pi$ is nonzero, has valuation below one, and bounds the valuation of every element of valuation below one.
Conversely those three conditions identify its principal ideal with the maximal ideal.
This proves the uniformizer equivalence used in both directions of the adapted-height comparison.
The tuple witnessing the determinant inequality can consequently be converted between elements of $O$ and elements of $K$ with membership proofs.
No change in the exponent or the valuation estimate is required.

The resulting field identity is [P.M78904 62–66](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L62-L66):

$$
F_m(\mu)
 = k\bigl(g/g':g,g'\in V_m(\mu)\bigr).
$$

The statement includes all pairs of elements, with Lean's convention for division by zero.
The notation does not require an independent assertion that every denominator is nonzero.
For nonzero ratios used as generators later, the proof does verify the chosen common denominator is nonzero.
In this notation $L_w(D,\mu)$ means

$$
w>0,\quad
\exists y,g\colon
 y\text{ is a transcendence basis over }k,\quad
 g\ne0,\quad
 g,\ gy_i\in V_w(\mu).
$$

The basis $y$ in this witness need not be the original basis $z$ dual to the derivations.
The parameter $`w`$ is a degree at which the witness is available.
The finite-exception condition w049370 says that some finite set $T\subset K$ forces $\mu(O)=1$ for the relevant valuation subrings containing $T$.
The controlled-ratio theorem assumes this condition in the stronger form for all valuation subrings containing $T$.

Suppose $K$ is algebraic over $F_w(\mu)$ for some degree $`w`$.
The goal of the first reduction in [P.M78904 88–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L88-L94) is either to obtain $L_w(D,\mu)$ or to show that every intermediate field is already the top field.
The degree-zero case cannot simply invoke the positive-degree witness theorem.
At degree zero the product rule for adapted-height bounds in [P.M78904 68–71](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L68-L71) gives multiplicative closure of $V_0(\mu)$.
Both inputs have degree zero and value-group factor one.
Their product has degree $0+0=0$ and factor $1\cdot1=1$.
The finite-exception condition supplies finite generation of this submodule via the weighted-section properties theorem.

The auxiliary lemma triv in [P.M88234 53–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L53-L63) applies to a submodule $U$ whose ratio field makes $K$ algebraic.
It assumes either $`U=\{0\}`$ or that $U$ is finitely generated as a $k$-module and closed under multiplication.
If $`U=\{0\}`$, all its elements belong to the bottom intermediate field.
Otherwise every $a\in U$ sends $U$ into itself by multiplication.
The integrality criterion for multiplication on a nonzero finitely generated module gives integrality, hence algebraicity, of $a$ over $k$.
Relative algebraic closedness places $a$ in the bottom intermediate field again.
It follows that every ratio of two members of $U$ lies in that field.
The entire ratio field is therefore bottom.
By the assumed algebraicity of $K$ over the ratio field, every element of $K$ is algebraic over $k$.
Relative algebraic closedness then places all of $K$ in the bottom field.
Every intermediate field equals top in this situation.
This also treats positive degree when $`V_w(\mu)=\{0\}`$.

For $w>0$ and $`V_w(\mu)\ne\{0\}`$, the final clause of the first weighted-section-properties conjunction (P.M61470 48–49) gives $L_w(D,\mu)$ from algebraicity over the ratio field.
These are the only cases in low.
The proof does not infer a basis witness from an empty section space.

### Removing zero multiplicities without changing the desired conclusion

The theorem for a finitely generated base requires all weights to be positive.
The original $\mu$ may have zero values.
The repair in [P.M88234 76–111](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L76-L111) starts from a genuine $L_l(D,\mu)$ witness with $l>0$, basis $y$ and nonzero $g$.
For any relevant valuation, the height $H_y(O)=\max(1,v_O(y_i))$ is attained by a nonzero element $\beta$ of $`\{1\}\cup\{y_i\}`$.
The witness bounds $g\beta$ at degree $l$ with factor one.
Multiply by $\beta^{-1}$ to get a bound on $g$ at degree $l$ with factor $H_y(O)^{-1}$.
The equality of valuations of $\beta$ and $H_y(O)$ is why the inverse-height factor is exactly the required one.
The multiplicative property of the adapted-height bounds then proves by induction on $e$ that for every $`a\in\{1\}\cup\{y_i\}`$,

```math
g\,a\,g^e
```

has degree $(e+1)l$ and value-group factor $H_y(O)^{-e}$.
For $e=0$ this is the original witness.
For the successor step, multiply by the new bound on $g$; the degrees and inverse-height exponents add.
The valuation-weight function remains $\mu$ throughout this induction.

Apply the height comparison w681056 from [P.M32657 66–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L66-L67) to the finite tuple enumerating $T$, whose entries are algebraic over $k(y)$, and the basis $y$.
Every element of $T$ is algebraic over $k(y)$, because $y$ is a transcendence basis.
The input gives a nonzero multiplier $d$, an exponent $e$, and a height inequality for $d$ in terms of the heights of $y$ and $T$.
In the local multiplication step of lines 93–96, that inequality is used in the form

$$
v_O(d)H_y(O)^{-e}\le H_T(O)^{-1}.
$$

Here $H_T(O)$ is the height of the tuple enumerating $T$.
Set $w=(e+1)l$, which is strictly positive, and $`G=d\,g^{e+1}`$.
It is nonzero because both $d$ and $g$ are nonzero.
For every $a$ in the witness set the new product $Ga$ satisfies the bound at degree $`w`$ with the inverse-$`H_T`$ factor.

Define $\nu(O)=w$ when $\mu(O)=0$, and $\nu(O)=\mu(O)$ otherwise.
To prove the determinant inequality for this new weight, distinguish the two cases.
If $\mu(O)\ne0$, the weight is unchanged and $H_T(O)^{-1}\le1$, so the stronger estimate implies the desired one.
If $\mu(O)=0$, the assumption on $T$ implies that some $t\in T$ is not in $O$.
Consequently $v_O(t)>1$ and $t^{-1}$ has valuation below one.
The uniformizer property gives $v_O(t^{-1})\le v_O(\pi)$.
Since $H_T(O)\ge v_O(t)$, it follows that $H_T(O)^{-1}\le v_O(\pi)$.
Multiplication of the controlled expression by $\pi^{-1}$ therefore allows its value-group factor to be increased to one.
The old exponent at $\mu(O)=0$ is $`w`$, whereas at the new positive weight $`w`$ it is $w-1$.
The cancellation of one factor of $\pi$ is exactly this change of exponent.
The proof explicitly uses ceiling division by zero and ceiling division of $`w`$ by itself.
It yields $L_w(D,\nu)$ with the same transcendence basis $y$ and the new common multiplier $G$.

The theorem reduce2 (original v040221), [P.M78904 73–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L73-L86), packages the local repair.
The new weight is positive at every valuation.
It still has generic multiplicity one, witnessed by the same finite set $T$:
if $T\subseteq O$, the old weight was one and the repaired weight is unchanged.
The weight-monotonicity clause of the control-assignment theorem shows

$$
V_m(\nu)\subseteq V_m(\mu)
\quad\text{for every }m .
$$

At an old nonzero weight the two weights agree; at an old zero weight the special zero-weight clause of that theorem applies.
It is not necessary to assert ordinary monotonicity in a numerical weight without this exceptional clause.
Thus generating $K$ using the repaired weights suffices for generating it using the original weights.

### The double-exponential witness bound

The bounded witness theorem is assembled from the induction interfaces in [P.M61470 46–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L46-L53) and [P.M61470 119–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L119-L121).
For a base field finitely generated over $\overline{\mathbb Q}$, the predicate v413262 asks for a positive-degree basis witness of degree at most a given bound $B$ whenever one exists.
The first argument of v413262 is a proposition.
When it is true the relative algebraic closedness hypothesis on $K/k$ is required; when false the implication requiring that hypothesis is vacuous.
The dimension is the number of derivations.
The weights must be positive, and the finite-exception condition is retained.
The induction-step input uses all dimensions $d<n$, with their bounds $b(d)$ in the false version.
It supplies the true version in dimension $n$ at

$$
2^{4(n+3)^3}\prod_{d<n} b(d).
$$

Its assumptions include monotonicity of $b$ and positivity of $b(0)$.
The remove-companion input turns the true version into the false version at the same bound.
The numerical induction below therefore applies to the false version throughout, without losing the relative algebraic closedness assumption in any theorem that still needs it.

The exact recurrence in [P.M79677 4–14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M79677.lean#L4-L14) is

$$
e_0=108,\qquad
e_{n+1}=2e_n+12n^2+84n+148 .
$$

Its key identity is

$$
e_n=4(n+3)^3+\sum_{d<n}e_d.
$$

For $n=0$ the sum is empty and $4\cdot3^3=108$.
At the successor step the new sum is the previous sum plus $e_n$.
Subtracting the previous cubic contribution from the next cubic contribution gives $12n^2+84n+148$.
Inserting the induction hypothesis yields the stated recurrence.
Exponentiation with base two turns the identity into

$$
2^{4(n+3)^3}\prod_{d<n}2^{e_d}=2^{e_n}.
$$

The exponents are nondecreasing by the recurrence, hence so is the bound function $b(n)=2^{e_n}$.
Also $b(0)>0$.
The strong-induction lemma v777704 in lines 23–25 uses exactly this $b$.
At dimension $n$ the strong induction hypotheses provide every needed $p(d,b(d))$ with $d<n$.
The product identity rewrites the resulting bound as $b(n)$.

For the final numerical comparison the source proves the stronger invariant

$$
e_n+12n^2+108n+268\le 2^{n+10}
$$

by ordinary induction (P.M79677 15–22).
At zero, the left side is $108+268$.
For the successor step, twice the previous polynomial correction is
$24n^2+216n+536$.
The new recurrence correction plus the new polynomial correction is
$12n^2+84n+148+12(n+1)^2+108(n+1)+268$.
Expanding gives $24n^2+216n+536$ again.
Thus twice the previous bound supplies the new one.
Dropping the nonnegative correction and exponentiating gives $2^{e_n}\le2^{2^{n+10}}$.
The theorem mono in [P.M72162 5–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M72162.lean#L5-L9) increases a witness bound by retaining the very same witness degree.
The theorem all first applies the strong induction with the geometric induction-step and companion-removal inputs composed, then uses mono with this numerical comparison.
Hence the false-version witness theorem holds at $B=2^{2^{n+10}}$ in every dimension.
This does not re-prove the geometric induction step; it traces exactly the numerical argument and the logical change of the first proposition argument.

The final degree comparison is a different bound, [P.M88234 65–74](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L65-L74).
Given $l\le B=2^{2^{n+10}}$ and $m\ge2^{2^{n+12}}$, the source shows $(n+2)(l+1)^2\le m$.
Indeed $n+10<B$, so $n+2\le B$; also $l+1\le2B$ and $4\le B$.
The calculation is

$$
(n+2)(l+1)^2\le B(2B)^2=4B^3\le B^4=2^{2^{n+12}}.
$$

The fourth power arises from the two-unit increase in the inner exponent.
This explains the shift from $n+10$ in the basis-witness bound to $n+12$ in the field-generation cutoff.
The large-degree generation input w026154 has precisely the hypothesis $m\ge(n+2)(l+1)^2$.

### Descent to a finitely generated base and lifting the sections

In [P.M78904 14–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L14-L38), the base is first assumed to have an algebra structure over $\overline{\mathbb Q}$ but need not itself be finitely generated over it.
The proof reduces to a finite model containing the original coordinates $z_i$, the witness coordinates $y_i$, and the nonzero multiplier $g$.
The model lemma [P.M88234 29–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L29-L46) applies more generally to a tower $q\subset\Omega\subset R$ and a finite subset $A\subset R$.
Assume $R/\Omega$ is finitely generated and $\Omega$ is relatively algebraically closed in $R$.
The finite-descent input supplies finite sets $s\subset\Omega$ and $G_0\subset R$, with $A\subseteq G_0$.
It gives generation of $R$ from $G_0$ over $\Omega$ and preservation of transcendence degree for intermediate coefficient fields containing $s$.
Form $R_1=q(\operatorname{image}(s),G_0)$ inside $R$.
It is finitely generated over $q$ because the displayed generating set is finite.
Take $\Omega_0$ to be its inverse image under the embedding of $\Omega$ in $R$.
The equivalence $x\in\Omega_0\iff x\in R_1$ under that embedding gives $s\subseteq\Omega_0$.
Let $R_0=\Omega_0(G_0)$ inside $R$.
Its image together with $\Omega$ generates $R$, by generation from $G_0$ over $\Omega$.
The transcendence-degree equality follows from the finite-descent input, since $\Omega_0$ contains $s$.
These are the two requirements of the embedding comparison used for base change.

The image of $\Omega_0$ is an intermediate subfield of the finitely generated field $R_1$ over $q$.
The finite-generation theorem for intermediate fields gives finite generation of this image; transport it back along the induced field equivalence.
The extension $R_0/\Omega_0$ is finitely generated by the finite set $G_0$.
To check relative algebraic closedness, take an element of $R_0$ algebraic over $\Omega_0$.
Its image in $R$ is algebraic over $\Omega$ by extension of scalars and hence lies in the image of $\Omega$.
On the other hand it belongs to $R_1$, since the generators and the images of $\Omega_0$ lie there.
Its preimage in $\Omega$ therefore belongs to $\Omega_0$ by the defining inverse-image condition.
This proves relative algebraic closedness in the smaller model as well.

The lemma [P.M88234 48–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M88234.lean#L48-L51) transports transcendence bases along an embedding with the two comparison properties just obtained.
In the forward direction, the base-change theorem gives independence and algebraicity over the field generated by the image tuple.
In the reverse direction, independence descends by restriction of scalars and injectivity.
The preserved transcendence degree and the finite index type give the maximal cardinality needed for the original tuple to be a transcendence basis.
Thus both the original duality basis and the basis occurring in $L_w$ can be lifted to the finite model, where they remain transcendence bases.

Apply the finite-model lemma with $q=\overline{\mathbb Q}$ and the finite set consisting of $z,y,g$.
Call the smaller fields $k_1,K_1$ and write $j:K_1\to K$ for the inclusion.
The original $z,y,g$ are images of $z_1,y_1,g_1$ in $K_1$, with $g_1\ne0$ by injectivity.
The derivation-frame theorem supplies derivations $D_1$ over $k_1$ dual to $z_1$.
Choose the option-indexed tuple $b$ of length $n+1$ in $K_1$:
$b_{\mathrm{none}}=g_1$ and $b_{\mathrm{some}(i)}=g_1y_{1,i}$.
Its images are exactly the elements of the original basis witness.
The second weighted-section-transfer clause (P.M61470 54–56) applies at the original positive degree $`w`$ and positive weights $\mu$.
It gives uniform level control of every $b_i$ in the smaller field.
It also guarantees that for every degree $`m`$, the image of every element of the section space with the smaller model's canonical weight belongs to the original space $V_m(\mu)$.

The canonical weight in P.M61470 19 is a maximum of one and an infimum of admissible positive weights for the finite tuple $b$.
It is positive by construction.
The second clause of the weighted-section properties gives the finite-exception condition and membership of each $b_i$ in that canonical space at degree $`w`$.
Consequently $y_1,g_1$ give the smaller-field witness $L_w$.
Apply the double-exponential basis-degree bound in dimension $n$ over $k_1$.
This is permitted because $k_1$ is finitely generated over $\overline{\mathbb Q}$.
The output is another witness, now at some $l\le2^{2^{n+10}}$.
The proof does not require that this new witness have the original basis or common multiplier.
At $m\ge2^{2^{n+12}}$, the numerical comparison just proved verifies the large-degree generation hypothesis.
It follows that ratios of the canonical sections generate $K_1$ over $k_1$.
Because the image of $K_1$ together with $k$ generates $K$, the ratio-generation transport lemma gives generation over $k$ by ratios from the $k$-span of the image sections.
Every generator of that span belongs to the original section space by the weighted-section-transfer clause.
The inclusion extends to the span.
Monotonicity of ratio generation under inclusion, P.M78904 12, gives generation of $K$ by ratios from $V_m(\mu)$.
This proves mid without imposing finite generation on the original base field over $\overline{\mathbb Q}$.

### Extending the base to contain algebraic numbers and descending the result

The theorem top in [P.M78904 40–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L40-L60) removes the assumption that $k$ contains $\overline{\mathbb Q}$.
Take $F$ to be an algebraic closure of $k$.
Since $k$ has characteristic zero, there is an embedding of $\overline{\mathbb Q}$ into $F$ over $\mathbb Q$.
Use the base-change input to obtain an extension $L/F$ and a $k$-embedding $j:K\to L$ with the generating-image and equal-transcendence-degree properties.
This is not a choice of an arbitrary field extension lacking those properties.
The original finite generation and the generating-image condition give finite generation of $L/F$.
The transported $jz$ is a transcendence basis over $F$ by the preceding basis comparison.
Choose the derivations $D'$ dual to that basis.

Pull the valuation weight to $L$ by the definition in P.M61470 34.
The value is one when the valuation ring contains every image of an element of $K$.
Otherwise it is the old weight of the inverse-image valuation subring.
In both branches the new weight $\nu$ is positive.
The first weighted-section-transfer clause, using the finite-exception condition for $\mu$, gives the equality

$$
V_m(D',\nu)=\operatorname{span}_F j(V_m(D,\mu))
$$

at every degree.
The original basis witness $y,G$ transports to a witness with $jy,jG$:
the basis comparison preserves the basis condition, the embedding preserves nonvanishing, and the span equality supplies section membership.
The base-change input also supplies the relative algebraic closedness condition needed for mid on $L/F$.
That theorem now gives ratio generation over $F$ at the same cutoff $2^{2^{n+12}}$.
Substitute the equality of section spaces in that conclusion.
The descent step uses preservation of linear independence. If a family in $K$ is linearly independent over $k$, its image under $`j`$ is linearly independent over $F$ ([P.M32657 84–85](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L84-L85)).
The ratio-field descent lemma uses this property in P.M78904 line 60 to deduce generation over $k$ by ratios of the original sections.
The conclusion depends on this descent lemma, not on an assumption that a general field extension reflects equality of arbitrary intermediate fields.

Combining low, the positivity repair and top gives w283281 in [P.M78904 96–103](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M78904.lean#L96-L103).
In the nontrivial case the repaired section spaces generate, so the inclusion into the old spaces implies generation there as well.
Rewrite the field of determinant-controlled ratios using the identity above.
In the degenerate case low has proved every intermediate field is top, and the conclusion follows directly.
The final wrapper w504903 (lines 105–113) converts the finite-generation, transcendence-basis and dual-matrix hypotheses into the derivation-frame structure.
The witness that some controlled-ratio field makes $K$ algebraic supplies its degree $l$.
The theorem applies for every $`m`$ at least the stated double-exponential cutoff, not just for one degree produced by the proof.
This is the predicate w206550 in P.M45545 15–16.

### Recovering the ordinary regular-ratio theorem

In [P.M83751 8–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M83751.lean#L8-L24) the weight is constantly one.
Then $\lceil m/1\rceil=m$ and the uniformizer twist has exponent zero.
The controlled condition is independent of the uniformizer.
Every discrete valuation ring has an irreducible element, which allows the uniformizer quantifier to be eliminated in the forward direction.
The reverse direction simply reinstates it.
For any tuple $u$ in the valuation ring, the inequality
$v_O(g)\le v_O(\det(D_i(u_j))^m)$
is equivalent to existence of an element of $O$ multiplying that determinant power to give $g$.
The valuation-divisibility equivalence includes the possible zero determinant.
Together with commutation of the existential quantifiers this is exactly the regular-section definition, GT.v703907.
Therefore the field of controlled ratios at weight one is the field of ratios of regular sections of order $`m`$.

The general-type input w710439 in P.M32657 line 68, used here in line 18, supplies an order $l>0$ and a nonzero $g$ with the local determinant estimates including the height of the original basis $z$.
For an element $a$ satisfying $v_O(a)\le H_z(O)$ at every valuation ring, multiply this estimate by $a$.
The inequality $v_O(a)H_z(O)^{-1}\le1$ changes the value-group factor to one.
Thus $ag$ is controlled at order $l$ and weight one.
Apply this first to each $a=z_i$, and then to $a=1$.
Each $z_i$ is the ratio $(z_i g)/(1g)$ of two controlled elements, since $g\ne0$.
The field of controlled ratios at order $l$ contains the field generated by $z$.
The transcendence basis condition makes $K$ algebraic over the latter field and therefore over the controlled-ratio field.
The finite-exception condition holds for the constantly-one weights with the empty finite set.
Apply w206550 to obtain the top intermediate field at every order $m\ge2^{2^{n+12}}$.
Finally the regular-section equivalence identifies that conclusion with w380666, the ordinary regular-ratio generation theorem.
In the source assembly [P.M22716 72–78](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22716.lean#L72-L78), the double-exponential witness theorem, the large-degree generation theorem and the controlled-ratio theorem are already proved inputs of this final step.
In P.M22716 line 75, w052666 applies w514042, which passes the general-type input to w105376 in [P.M75758 line 5](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M75758.lean#L5). The application below in P.M68881 uses the full hypotheses and the same cutoff.

See [the reading filtration auxiliaries](../../Edition/P/UniformPoints/F/FiltrationAuxiliaryFacts.lean#L19-L117),
[the controlled-ratio field proof](../../Edition/P/UniformPoints/D/DerivationFiltrationGeneratesField.lean#L18-L119),
[the recurrence](../../Edition/P/UniformPoints/D/DoubleExponentialInductionBounds.lean#L9-L33),
[the witness-bound assembly](../../Edition/P/UniformPoints/D/DoubleExponentialBasisDegreeBound.lean#L10-L14),
and [the ordinary ratio-generation theorem](../../Edition/P/UniformPoints/G/GeneralTypeRatioGeneration.lean#L14-L30).

---

Next · [Regular sections and Galois descent](GaloisDescent.md)
