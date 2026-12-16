# Logarithmic residues and descent

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## Controlled logarithmic residues and the other valuation places

The local-section induction uses the theorem w783174, stated in [P.M61470 87–88](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M61470.lean#L87-L88).
The proof is w072485 in P.M37912, with its local differential lemmas in P.M69536.
This is the residual-control input, distinct from the existence of an attaining section and from the power-lifting and degree-compression results.
In particular, this theorem proves a bound on the residue of an already given twisted section.

Use the data of w309057: a finitely generated characteristic-zero extension $L/k$, a finite transcendence basis $u$ with dual derivations $E$, an adapted valuation subring $O$ with distinguished index $`i`$, and a surjective local map $\phi:O\to S$ compatible with $`k`$.
Write $\pi_0=u_i$, which is a uniformizer.
The residual coordinates $w$ are indexed by the nondistinguished indices via the specified equivalence $\varepsilon$, and $\Delta$ is their dual frame over $`k`$.
The finite set $A$ satisfies w219439 for this adapted data.
Thus $A$ lies in $O$ and contains all the $u_j$. The associated ring w231743 of elements integral at every valuation ring over $`k`$ containing $A$ satisfies the derivative-closure condition in w116281. Any valuation subring containing $A$ with the same adapted tuple and distinguished index is $O$.
The weight function $\mu$ has a finite witnessing set $T$ for w049370.
There is the additional condition

$$
U\text{ discrete over }k,\quad A\subseteq U,\quad v_U(\pi_0)=1
\quad\Longrightarrow\quad \mu(U)=1.
$$

It is not a condition on all valuation subrings containing $A$.
Let the positive section degree be $`n`$.
Assume w141995 for $g$ with degree $`n`$, weights $\mu$ and conductor factor $H_A(U)^{-1}$.
The height here is the maximum of one and the values of the elements of $A$.
The local formulation of this hypothesis at a discrete place $U$ with uniformizer $\pi$ is

$$
\operatorname{Bound}_{E,U,n}
 \bigl(g\pi^{n-n\lceil/\rceil\mu(U)},H_A(U)^{-1}\bigr).
$$

Here $\operatorname{Bound}_{E,U,n}(x,\gamma)$ denotes w588642: there exists an integral witness tuple whose Jacobian determinant gives the specified degree-$`n`$ valuation inequality for $x$, with factor $\gamma$.
We use the intrinsic multiplicative valuation $v_U$; all the inequalities at a particular place are in its own value group.
The theorem concludes, at every other discrete place $U\ne O$, both w056814 for the constant weight function $`n`$ and, if $A\subseteq U$, the inverse-coordinate bound w588642 for $\pi_0^{-1}$ in degree one.
It also proves that $\pi_0^ng$ belongs to $O$ and that its residue satisfies w345036 for the frame $\Delta$ in degree $`n`$.
These are separate conclusions; integrality at $O$ alone is not the residual differential bound.

### Local changes in the twisting exponent

The elementary bound transformations are in [P.M69536 12–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L12-L38).
The natural ceiling-division identities w141647 and w514658 are used for weight one and for weight equal to the positive degree, respectively.
For weight one the twisting exponent is zero.
For $n=m+1$ and weight $`n`$, the ceiling quotient is one, so the twisting exponent is $`m`$.
This use of a positive degree is the reason the main proof writes the degree as a successor.
In w000499, if a bound holds for $g\pi^{n-c}$, it also holds for $g\pi^n$ with the same valuation factor.
Multiply the former element by $\pi^{n-(n-c)}$.
This multiplier has value at most one because $\pi$ is a uniformizer.
The sum of these two natural exponents is $`n`$, since $n-c\le n$.
The argument works with truncated natural subtraction and does not assume $c\le n$.

The complementary cancellation lemma v709357 starts with $a\notin U$.
Then $a$ is nonzero and $v_U(a)>1$.
Its inverse has value strictly below one, hence

$$
v_U(a^{-1})\le v_U(\pi)
$$

by maximality of the uniformizer value.
Dividing by the positive value of $\pi$ shows that $(a\pi)^{-1}$ has value at most one.
In w403882 a degree-$`m+1`$ determinant bound for $a(g\pi^{m+1})$ therefore implies the same bound for $g\pi^m$.
Indeed multiply the first tested element by $(a\pi)^{-1}$ and use its value bound.
The identity uses nonvanishing of both $a$ and $\pi$.
This is how a missing integral generator of $A$ compensates for removing one uniformizer factor.

The height bound w269537 uses $v_U(x_j)\le H_x(U)$.
Multiplication by $x_j$ converts a determinant bound with factor $H_x(U)^{-1}$ to one with factor one.
No division by the coordinate $x_j$ is needed here.
The companion v911437 simply drops the inverse height factor, since $H_x(U)\ge1$.
For w499968, the Jacobian of the original coordinates with respect to their dual frame is the identity matrix and has determinant one.
It follows in w813940 that if all coordinates are integral and the tested element is integral, then the bound with factor one holds in every degree using this very tuple as witness.
The reindexing statement w252179 preserves the duality and basis properties under an equivalence of index types.
It is used for both the finite logarithmic-frame input and the residual derivations.

### Uniformizer factorizations and composition of places

The lemma v989340 in [P.M69536 40–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L40-L48) is a factorization in the original valuation ring.
For $x\ne0$ in a discrete valuation subring $U$, first choose an irreducible $\varpi$ of that ring.
The discrete valuation ring factorization gives $v_U(x)=v_U(\varpi)^a$ for some natural $a$, since the value of the unit factor is one.
Apply the same factorization to the given uniformizer $\pi$.
Its exponent is nonzero because its value is strictly below one.
Thus $v_U(\pi)\le v_U(\varpi)$, whereas the uniformizer condition supplies the reverse inequality.
The source applies the uniformizer factorization lemma with the resulting comparison of the powers.
It obtains an element $\eta$ of value one such that $x=\pi^a\eta$.
This assertion includes an equality of field elements, rather than merely an equality of valuation values.
In particular $\eta$ and $\eta^{-1}$ are integral and $\eta\ne0$.
The distinction is needed when differentiating this equality before passing to residues.

The composition lemma comp in [P.M69536 50–64](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L50-L64) takes a local ring map $\phi:O\to S$ and an arbitrary valuation subring $P$ of $S$.
It constructs a valuation subring $Q$ of the original field $L$ with the exact membership criterion

$$
x\in Q \quad\Longleftrightarrow\quad
x\in O\text{ and }\phi(x)\in P.
$$

First pull back the subring $P$ along $\phi$ and map it into $L$ along the inclusion of $O$.
The displayed criterion is the subring membership condition.
To establish the valuation-ring dichotomy, first consider an element $x\in O$.
If its residue is zero, then its residue lies in $P$.
Otherwise its residue is a unit of $S$, and locality of $\phi$ implies that $x$ is a unit of $O$.
Thus $x^{-1}\in O$ and its residue is the inverse of the residue of $x$.
Apply the valuation-ring dichotomy in $P$ to these two residues.
For a general $x\in L$, at least one of $x,x^{-1}$ belongs to $O$.
Applying the preceding argument to that element gives membership in the pulled-back subring for one of the two.
This proves that the subring is a valuation subring and verifies the criterion.
There is no claim here that the composed ring $Q$ is discrete.
In the application, support statements valid for all valuation subrings over $`k`$ will be evaluated at $Q$, whereas the differential estimates requiring discreteness are proved first at other rings.

### A determinant estimate with two row blocks

The matrix lemma w683382 in [P.M69536 66–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L66-L79) is used for logarithmic derivatives after frame change.
Let $P$ be a valuation subring, $M$ a square matrix indexed by $\rho\oplus\tau$, and $J$ a square matrix indexed by $\tau$.
The rows in the first block of $M$ are integral.
Suppose the second block is obtained by multiplying the rows $N_\ell$ by $J$:

$$
M_{j b}=\sum_\ell J_{j\ell}N_{\ell b}.
$$

For each $\ell$, choose a factor $c_\ell$ so that $c_\ell N_{\ell b}$ is integral for all columns $b$.
Factor $M$ as the block diagonal matrix $\operatorname{diag}(1,J)$ times the matrix whose first rows are those of $M$ and whose other rows are $N_\ell$.
The factorization follows entrywise in the two row blocks.
Scale the rows of the second factor by $c_\ell$ and its first rows by one.
All entries of the resulting matrix are integral by the stated assumptions.
Consequently its determinant has value at most one.
The determinant of the block diagonal factor is $\det J$.
Using the determinant scaling formula and multiplicativity of determinants gives

$$
v_P\left(\det M\prod_\ell c_\ell\right)\le v_P(\det J).
$$

This proof does not require that $J$ be invertible, and it does not cancel $\det J$ in the value group.
It also applies when one of the index blocks is empty.
See [the local bound transformations, composition and matrix estimate](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L17-L84).

### Choosing local logarithmic-frame data

The auxiliary theorem v319415 in [P.M69536 82–94](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L82-L94) prepares the input to the uniform approximation theorem w108480.
For a frame $(z,D)$ indexed by $\operatorname{Fin}(n)$, the extension over $k(z)$ is finite and separable.
Choose a primitive element $\theta$ over $k(z)$, so that $k(z,\theta)=L$.
For a finite set $T$, apply the coefficient-height theorem w681056 to the tuple consisting of $\theta$ and all the elements of $T$, indexed by $\operatorname{Option}(T)$.
Every entry is algebraic over $k(z)$ by the basis property.
The theorem returns a common nonzero multiplier $d$ and a natural height exponent $`l`$ for this tuple.
Set

```math
s=n+[L:k(z)]+\#T+l.
```

It bounds the basis cardinality, the degree of the finite extension and the cardinality of $T$.
It also bounds the height exponent of every individual entry $t$ of the tuple.
Indeed the singleton height of $t$ is at most the height of the tuple, and increasing the exponent from $`l`$ to $s$ preserves the bound because the height of $z$ is at least one.
The same $d$ works for these singleton inequalities.
In this lemma the set $T$ need not exclude zero; that hypothesis is supplied separately when invoking w108480.

The theorem w511153 in [P.M37912 10–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37912.lean#L10-L19) uses the resulting size parameter.
Reindex the given frame by the equivalence with the standard finite index type.
Apply v319415 to the reindexed frame and the finite set $T$.
When $0\notin T$, all hypotheses of the uniform approximation result w108480 at parameter $s$ hold.
Apply that result and choose the local data at the specified valuation subring over $`k`$.
Discard the global cardinality and height bounds for the finite covering set; this application only needs the existence of a finite $B$ in the specified ring and of the data $(B,\beta,h)$ satisfying w873598.
Reindex the resulting tuple $`h`$ and its dual frame back to the original index type.
Reindexing preserves the derivative conditions and the following unit condition. At any valuation ring $U$ over $`k`$ containing $B$ with $v_U(\beta)=1$, every member of $T\cup\operatorname{range}h$ has value one.
Thus at a chosen valuation subring $Q$ over $`k`$ one can obtain the required logarithmic frame with $B\subseteq Q$.
This is the local form of the uniform approximation input, not a new bound on the size of $B$.
See [the primitive-element parameter](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L87-L99) and [the local frame choice](../../Edition/P/UniformPoints/C/ControlledLogarithmicResidueAssembly.lean#L15-L24).

### Adaptedness or a bound for the inverse coordinate

The criterion w982965 in [P.M69536 96–106](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L96-L106) assumes all $u_j\in U$ and $v_U(u_i)<1$.
If for all $j\ne i$ the derivations $E_j$ satisfy $v_U(E_jc)\le v_U(c)$ on the whole field, then $u$ is adapted at $`i`$.
To verify the polynomial condition, use the earlier polynomial induction w451839 on nonzero polynomials whose variables avoid $`i`$.
A nonzero constant has value one because $U$ is over the ground field.
The derivative step uses the dual-frame identity for evaluating a polynomial partial derivative.
The determinant for the dual frame is one.
The bound for the derivative gives the lower estimate on the value of the polynomial under the induction hypothesis.
The upper estimate is integrality of its evaluation, since all coefficients and all the coordinates belong to the ring.
Thus the value equals one, as required.
Characteristic zero is used by the polynomial induction in this argument.

For the comparison w553964 in [P.M69536 110–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L110-L119), let $t$ be adapted at $U$ with distinguished index $`i`$.
Let $`h`$ be another basis with dual frame $D'$ and assume

$$
v_U(h_jD'_j c)\le v_U(c)
$$

for every $j,c$.
Suppose the degree-$`n`$ bound for $g\pi^n$ holds for every uniformizer at $U$.
Choose one uniformizer and replace the distinguished coordinate of $t$ by it, using the adapted-basis theorem.
The local Jacobian bound w931621 converts the assumed determinant bound to the comparison for the resulting adapted tuple.
Change from the original frame $E$ to $D'$ by the determinant transformation theorem.
The determinant estimate w834566 with the logarithmic bounds and the distinguished uniformizer gives the bound required by v873229.
The source then cancels the nonzero power of the uniformizer.
Its conclusion is

$$
g\left(\frac{\prod_jh_j}{J_E(h)}\right)^n\in U.
$$

The hypothesis here is the full uniformizer power, unlike the earlier comparison with exponent $n-r$.

We next follow v798554 in [P.M69536 123–164](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L123-L164).
Fix a discrete valuation subring $U$ over $`k`$ and assume all the coordinates $u_j$ belong to it.
The result is the disjunction

$$
\operatorname{Bound}_{E,U,1}(u_i^{-1},1)
\quad\text{or}\quad
w220459(k,U,u,i).
$$

If $v_U(u_i)=1$, then $u_i^{-1}\in U$ and w813940 gives the first alternative directly.
In the strict case $v_U(u_i)<1$, apply the earlier dichotomy w999701.
It either gives degree-one bounds for every field element, which implies the desired first alternative, or it supplies an adapted tuple $t$ with a distinguished uniformizer.
In the latter branch, modify the original tuple by replacing $u_j$ by $1+u_j$ precisely when $j\ne i$ and $v_U(u_j)\ne1$.
Denote the new tuple by $`h`$.
Its $`i`$th entry is unchanged.
For $j\ne i$, all its entries have value one: when a replacement is made, $v_U(u_j)<1$ and the valuation of $1+u_j$ is one.
Its derivative matrix with respect to $E$ equals that of $u$, since each change is addition of a constant.
The coordinate $u_i$ is nonzero by algebraic independence.
Factor it as a power $\pi^N$ of the chosen uniformizer times an element of value one by v989340.
Thus the modified tuple has the required common lower bound $v_U(\pi)^N$ on all its coordinate values.

Apply the monomial alternative w288552 to the modified tuple.
In its first case it yields the comparison between the Jacobian of $`h`$ and the product of its coordinates using the adapted tuple $t$.
The Jacobian is one because the derivative matrix is unchanged.
The value of the coordinate product equals $v_U(u_i)$ because every other entry has value one.
The resulting comparison is exactly the degree-one inverse-coordinate bound with integral witness $t$.
In the other case w288552 gives an adapted tuple $y$ and distinguished index $i_0$, with the specified power ratios of the entries of $`h`$.
The distinguished coordinate has value below one, and is equal to $h_{i_0}$.
Since all $h_j$ for $j\ne i$ have value one, this forces $i_0=i$.

For $j\ne i$, the original dual derivation satisfies $E_j(u_i)=0$.
To show the valuation-preserving inequality for $E_j$ on the whole field, use the extension theorem w872861 with the newly obtained adapted tuple $y$.
For a nondistinguished coordinate $y_\ell$ that theorem needs integrality of its derivative.
The power-ratio expression for that coordinate has the form $h_\ell^a/h_i^b$ with the exponents supplied by w288552.
Since $h_i=u_i$, the denominator is killed by $E_j$.
Differentiating the quotient gives

```math
E_j(y_\ell)=y_\ell\,a\,E_j(h_\ell)h_\ell^{-1}.
```

This identity includes the case $a=0$, handled separately in the original proof.
The factor $y_\ell$ is integral by adaptedness.
The natural scalar $a$ is integral.
The derivative $E_j(h_\ell)=E_j(u_\ell)$ is either zero or one.
The inverse $h_\ell^{-1}$ is integral because $v_U(h_\ell)=1$ for $\ell\ne i$.
Thus $E_j(y_\ell)\in U$.
The extension theorem also uses $E_j(u_i)/u_i=0$ and the nonzero element $u_i$ of value strictly below one.
It yields $v_U(E_j c)\le v_U(c)$ for every field element $c$.
Apply w982965 to the original tuple $u$ to deduce that $u$ is adapted at $`i`$.
This completes the disjunction; the proof does not assert that the two alternatives are mutually exclusive.
See [the adaptedness and inverse-coordinate estimates](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L101-L169).

### The logarithmic Jacobian after taking residues

The theorem w349983 of [P.M69536 166–183](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L166-L183) gives a degree-one determinant bound for a matrix with an integral row block and a logarithmic derivative row block.
At a discrete valuation subring $U$, take a uniformizer $\pi$, a matrix $M$ indexed by $\rho\oplus\sigma$, and nonzero entries $z_b$.
The first block of rows is integral and the other block has entries $E_j(z_b)/z_b$.
Again apply w999701; if every field element has a degree-one bound, the conclusion is immediate.
Otherwise choose an adapted tuple $t$ with distinguished index $`i`$ and uniformizer $t_i$.
Use its dual frame $D$.
The frame expansion v113546 gives

$$
E_j(z_b)/z_b=\sum_\ell E_j(t_\ell)D_\ell(z_b)/z_b .
$$

For the row factors in w683382 take one for every nondistinguished index and $t_i$ at the distinguished index.
The derivation extension theorem w872861 shows that these scaled logarithmic derivatives are integral.
For the nondistinguished coordinate tests of that theorem, use the dual-frame identities.
For the distinguished uniformizer test, the factor $t_i$ gives the integral quotient at $`i`$, and the other derivatives give zero.
The determinant estimate therefore gives

$$
v_U(\det M\cdot t_i)\le v_U(J_E(t)).
$$

The product of the row factors is exactly $t_i$.
By maximality of its uniformizer value, $v_U(\pi)\le v_U(t_i)$.
Consequently the same inequality holds with $\pi$ instead of $t_i$ on the left.
The tuple $t$ is integral, so it witnesses the degree-one bound for $\det M\cdot\pi$.

The central logarithmic residue lemma w674535 is in [P.M69536 185–232](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M69536.lean#L185-L232).
Use the adapted tuple $u$ and uniformizer $\pi_0=u_i$ at $O$, with residual frame $w,\Delta$.
Suppose the entries of a tuple $`h`$ are nonzero and integral at $O$.
Write

$$
h_b=\pi_0^{a_b}\eta_b,\qquad v_O(\eta_b)=1
$$

using v989340 separately for every $b$.
Both $\eta_b$ and $\eta_b^{-1}$ lie in $O$.
Their residues have product one because the product of these elements is one in the ring.
The residue of $\pi_0$ is zero: otherwise locality would imply that $\pi_0$ is a unit of $O$, contradicting its value strictly below one.
The adapted-frame derivation theorem supplies integrality of the derivatives $E_c(\eta_b)$; uniqueness of the dual frame identifies its chosen derivations with $E$.

Define a matrix over $O$ by the entries

$$
M_{cb}=
\begin{cases}
a_b+\pi_0 E_c(\eta_b)/\eta_b,&c=i,\\
E_c(\eta_b)/\eta_b,&c\ne i.
\end{cases}
$$

All these entries are integral by the preceding facts, including the natural scalar in the distinguished row.
Let $r=\det M$, as an element of $O$.
Under the inclusion in the field $L$, this matrix equals the logarithmic derivative matrix for the entries $h_b$ with its distinguished row multiplied by $\pi_0$.
Indeed, use the factorization $h_b=\pi_0^{a_b}\eta_b$ and the Leibniz rule.
For $c=i$, the derivative of $\pi_0$ equals one, and multiplication by $\pi_0$ gives the term $a_b$.
For $c\ne i$, the derivative of $\pi_0$ is zero and only the derivative of the unit factor remains.
The calculation at $a_b=0$ is handled separately before the cancellation for the successor case.
No inverse of $h_b$ inside $O$ is needed; the inverse in this identity is taken in $L$.
The determinant column-scaling formula for $h_b^{-1}$ and the distinguished row-scaling formula give

```math
r=\pi_0\,J_E(h)/\prod_b h_b
```

as an equality in $L$.
Thus the specified logarithmic determinant with its uniformizer factor has an integral representative.

Now reduce $M$ by $\phi$ and reindex both rows and columns by the equivalence between $`\{i\}\oplus\tau`$ and $\sigma$.
Its determinant is $\phi(r)$ by functoriality of the determinant and simultaneous permutation of rows and columns.
The distinguished row reduces to the natural scalars $a_b$ because $\phi(\pi_0)=0$.
These scalars belong to every valuation subring $P$ of $S$.
For the remaining rows the logarithmic specialization theorem w938007 identifies the residue of $E_c(\eta_b)$ with the derivative of the unit residue in the residual frame.
Here the reindexing w252179 is applied to that frame.
The residue of $\eta_b^{-1}$ is the inverse of the nonzero residue of $\eta_b$, by the product identity.
Consequently the remaining rows are exactly the logarithmic derivative rows of the nonzero residues of the unit factors.
Apply w349983 in $S$ to this matrix for any discrete valuation subring $P$ over $`k`$ and any uniformizer $\pi$ at $P$.
The conclusion is

$$
\operatorname{Bound}_{\Delta,P,1}(\phi(r)\pi,1).
$$

The lemma allows $r=0$; it does not need a nonzero logarithmic Jacobian.
It provides both the integral representative and the differential bound at every discrete residual place.
See [the logarithmic determinant and its residue](../../Edition/P/UniformPoints/L/LogarithmicJacobianResidueBounds.lean#L171-L237).

### Integrality of the original twisted section

We now follow the assembly w072485 in [P.M37912 21–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M37912.lean#L21-L91).
Identify the derivations in the derivative-closure data for $A$ with the original frame $E$ by uniqueness.
Write $n=m+1$ and use $u_i\ne0$.
The first goal, at lines 27–39, is the support assertion

$$
w231743(k,A,u_i^n g).
$$

This is integrality at every valuation subring over $`k`$ containing $A$.
The reduction theorem w560818 applies because $A$ contains the transcendence basis $u$.
Thus it suffices to test rings containing $A$ that admit an adapted tuple whose nondistinguished coordinates all lie in $A$, as required by w563048.
Take such a ring $U$ and choose a uniformizer $\pi$ using its adapted data.
The support subalgebra for $A$ contains the generators and generates $L$ as a field.
The derivative-closure condition for $A$ and w296086 give integrality of the derivatives of every integral element at this test ring.
In particular the tuple $u$ with its dual derivations meets the integrality condition w351783 at $U$.
The determinant comparison w786402 for this tuple specializes using $J_E(u)=1$.
The hypothesis on $g$ yields a degree-$`n`$ determinant bound with factor $H_A(U)^{-1}$; drop this factor by v911437.

If $v_U(u_i)=1$, the condition on $\mu$ for rings containing $A$ gives $\mu(U)=1$.
The twisting exponent becomes zero by w141647.
The determinant comparison now gives integrality of $g$ at $U$.
Multiplying by the integral element $u_i^n$ proves the required assertion.
If $v_U(u_i)<1$, use w000499 to enlarge the twisting exponent of the given bound to the full degree $`n`$.
The determinant comparison yields integrality of $g\pi^n$.
Maximality of the uniformizer value gives $v_U(u_i)\le v_U(\pi)$.
Hence $v_U(u_i^ng)\le v_U(\pi^ng)\le1$.
This proves the support assertion after reduction, for both cases.
The original ring $O$ is over $`k`$ by compatibility of $\phi$ with $`k`$, and contains $A$.
In particular $u_i^ng\in O$, providing an actual element of the domain of the residue map.

### Bounds at the other original places

At lines 41–52 fix a discrete valuation subring $U\ne O$ over $`k`$.
If it contains $A$, all the $u_j$ are integral there.
The disjunction v798554 then gives either the degree-one bound for $u_i^{-1}$ or adaptedness of $u$ at $`i`$.
The latter alternative would give $U=O$ by w219439.
Thus it gives the inverse-coordinate bound in this branch.
This verifies the second local conclusion of w783174.

For the first conclusion, the constant weight function $n=m+1$ has twisting exponent $`m`$ by w514658.
Take an arbitrary uniformizer $\pi$ at $U$.
When $A\subseteq U$, raise the inverse-coordinate bound to the power $`n`$.
Multiply the tested element $u_i^{-n}$ by $u_i^ng\pi^m$.
The multiplier is integral: the support assertion gives integrality of $u_i^ng$ and the uniformizer power is integral.
The multiplication rule for w588642 therefore gives the degree-$`n`$ bound for $g\pi^m$, after cancellation of $u_i^n$.
In the other branch there is $a\in A$ not in $U$.
Apply w000499 to the original conductor-weight hypothesis to obtain the full twisting power $\pi^n$.
Then w269537 multiplies the tested element by the selected coordinate $a$ and removes the inverse height factor.
Apply w403882 to the resulting bound for $a(g\pi^n)$ to obtain the bound for $g\pi^m$.
The nonintegrality of $a$ is exactly the hypothesis needed for this last cancellation.
Thus the constant-weight conclusion holds at every other place, independently of whether it contains $A$.

### Transferring the bound to a residual place

The remaining proof, P.M37912 53–91, takes a discrete valuation subring $P$ of $S$ over $`k`$ and an arbitrary uniformizer $\pi$ there.
We must show the degree-$`n`$ bound for $\phi(u_i^ng)\pi^m$.
Use comp to construct the valuation subring $Q$ of $L$ lying over the residue condition at $P$.
It contains $`k`$ by the compatibility of $\phi$ and the assumption on $P$.
If $Q$ contains $A$, the support assertion puts $u_i^ng$ in $Q$.
Hence its residue is integral in $P$.
Every coordinate of the residual basis also belongs to $P$: choose its nondistinguished index in $u$ by surjectivity of $\varepsilon$, then use membership of that coordinate in $A\subseteq Q$ and the residue relation.
Since $\pi^m$ is integral at $P$, the dual-frame witness lemma w813940 gives the desired degree-$`n`$ bound immediately.

Suppose instead $A$ is not contained in $Q$.
Choose $a\in A$ with $a\notin Q$.
It belongs to $O$ and is nonzero.
By the defining criterion of $Q$, its residue does not belong to $P$.
Choose a finite set $T$ witnessing w049370. Apply w511153 at $Q$ to $`T\setminus\{0\}`$ because the approximation step needs nonzero elements.
This gives a finite $B\subseteq Q$, a nonzero $\beta\in B$ and a logarithmic frame $h,D'$ with the properties w873598.
All $h_j$ lie in $B$ and are nonzero by the basis property.
Their Jacobian $J_E(h)$ is nonzero by the change-of-frame theorem.
We claim that

$$
H=a g\left(\frac{\prod_jh_j}{J_E(h)}\right)^n
$$

satisfies w231743 for $B$.
Using the basis $`h`$ to meet the field-generation hypothesis, the source again reduces to the test rings w563048 containing $B$. Each has a witnessing adapted tuple with all nondistinguished coordinates in $B$.
At such a ring $U$, the logarithmic-frame theorem w300620 provides its two cases for the value of $\beta$.
Choose a uniformizer at $U$ from the adapted-basis theorem.

If $v_U(\beta)=1$, the unit property implies that all nonzero elements of $T$ are units in $U$.
The zero elements of $T$ are also integral.
Therefore the witnessing condition on $T$ gives $\mu(U)=1$.
The original twisting exponent of the conductor bound is zero.
Use w269537 with $a\in A$ to remove the inverse height factor and obtain the determinant bound for $ag$.
The frame $`h`$ has integral dual derivations at $U$ by the equality branch of w300620.
The comparison w786402 bounds $ag$ by the $`n`$th power of the determinant $J_E(h)$.
After dividing by the nonzero determinant power, the quotient is integral.
The product of the $h_j$ is integral because each $h_j\in B\subseteq U$.
Multiplying by its $`n`$th power gives $H\in U$.
This is the first case of the support proof.

If $v_U(\beta)<1$, the other branch of w300620 provides the inequality for every logarithmic derivation $h_jD'_j$ on the whole field.
For each uniformizer, apply w000499 and w269537 to the conductor hypothesis, obtaining the bound for $ag$ times the full uniformizer power.
The local comparison w553964 applies with $ag$ as its tested element and the logarithmic frame $h,D'$.
It gives $H\in U$.
These two cases prove the support assertion for $B$.
As $B\subseteq Q$ and $Q$ is over $`k`$, it follows that $H\in Q$.
In particular there is an integral representative of $H$ at $O$ whose residue belongs to $P$.
This is where the proof uses composition of places rather than requiring $Q$ to be a discrete ring.

Every $h_j\in B$ lies in $Q$, hence in $O$.
Apply w674535 to $`h`$ and the original adapted data at $O$.
It gives $r\in O$ with $r=u_iJ_E(h)/\prod_j h_j$ and the degree-one bound for $\phi(r)\pi$ at $P$.
Raise this bound to degree $`n`$ and multiply by the integral residue of $H$ at $P$.
The result is the degree-$`n`$ bound for the residue of $Hr^n$ times $\pi^n$.
The field identity

$$
Hr^n
=a g\left(\frac{\prod_j h_j}{J_E(h)}\right)^n
 \left(\frac{u_iJ_E(h)}{\prod_j h_j}\right)^n
=a u_i^ng
$$

uses the nonzero product and Jacobian, as checked in the final lines of P.M37912.
The same equality holds between the corresponding integral representatives by subtype extensionality.
Therefore the bound is for $\phi(a)\phi(u_i^ng)\pi^n$.
But $\phi(a)\notin P$, so the cancellation lemma w403882 at $P$ removes both $\phi(a)$ and one factor of $\pi$.
This gives the degree-$`n`$ bound for $\phi(u_i^ng)\pi^{n-1}$.
Since $n-1=m$, it is the precise twist for the residual homogeneous bound w345036.
The proof applies at every discrete residual valuation subring over $`k`$ and every uniformizer.
This completes the residual conclusion and hence w783174.

See [the controlled logarithmic residue assembly](../../Edition/P/UniformPoints/C/ControlledLogarithmicResidueAssembly.lean#L26-L96).
The assembly at P.M22716 59 uses this theorem as the residual-control input w058258; the subsequent lower-dimensional proof uses it before changing weights and choosing the consecutive nonzero residue degrees.

## Selecting a point on a prescribed minimal prime

The auxiliary input `MinimalPrimeBoundedPoints` (P.M16746 42–43) is used at P.M93940 25–26 to obtain bounded subfield generators. Its proof is [P.M02556 173–230](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L173-L230), original `v044035`. Let $K$ be an uncountable algebraically closed field over $\overline{\mathbb Q}$. Take finite index sets $\iota,\pi$ for the parameters and points with $|\iota|+|\pi|\le s$. The set $S\subseteq K^\iota\times K^\pi$ must be invariant under the bounded vanishing tests of P.M33179 27–28. If two tuples have the same vanishing polynomials among those over $\overline{\mathbb Q}$ satisfying `productCoeff s`, either both belong to $S$ or neither does.

Fix $\kappa\in K^\iota$ and write $`A=\{p:(\kappa,p)\in S\}`$. In this paragraph $I(p)$ is the kernel of evaluation at $p$ for polynomials over $K$. For each minimal prime $\mathfrak q$ of the vanishing ideal of $A$, the conclusion chooses **one** point $p\in A$ with $\mathfrak q\subseteq I(p)$. Each coordinate $p_l$ has a bounded polynomial relation over the parameters, with a witness of nonvanishing when just the distinguished variable is changed. The conclusion does not require $I(p)=\mathfrak q$.

The component-isolating lemma [P.M02556 55–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L55-L77) (original `v709014`) uses the fibre-ideal bound $B=U(9,s)$. For each other minimal prime $\mathfrak r$, choose a polynomial of degree at most $B$ in $\mathfrak r\setminus\mathfrak q$. If every bounded-degree generator of $\mathfrak r$ belonged to $\mathfrak q$, minimality would force equality. For $\mathfrak r=\mathfrak q$, use $1$. Their product $f$ has degree at most $D=B^2$, is outside $\mathfrak q$, and hence is nonzero somewhere on $A$. If $f(p)\ne0$ for $p\in A$, a minimal prime contained in $I(p)$ must be $\mathfrak q$, since the factor for any other minimal prime would vanish. This proves the required inclusion.

### The bounded-section construction and the non-freeness test

Here are the auxiliary steps behind the use of the bounded-section
lemma in P.M02556 173–230. Write $k_0=\overline{\mathbb Q}$,
$\mathcal P_h(J)$ for the polynomials on a finite index set $J$
satisfying the original size predicate `productCoeff h`,
and $z\sim_h z'$ for agreement on their vanishing tests.
A set invariant under this equivalence is called a section-defect
set at $`h`$ in the source. This condition concerns bounded tests,
not equality of the full polynomial evaluation kernels.

**Operations on bounded tests (P.M02556 14–18, 36–41).**
The lemma `w392549` restricts the relation $z\sim_h z'$
along an injective coordinate map $i:J\to J'$.
For a test $P$ on $J$, its renaming along $`i`$ has the
same size bound, using $1\le h$.
The evaluation of the renamed polynomial at $z$ is the
evaluation of $P$ at $z\circ i$, and likewise for $z'$.
Consequently the inverse image of a section-defect set
under this coordinate restriction is again invariant at $`h`$
(`w099961`). The complement is invariant by symmetry
of the equivalence (`w413520`).
For $h\ge2$, the coordinate equality $z_i=z_j$ is itself
an invariant condition (`w873941`): the polynomial
$X_i-X_j$ has degree at most one, and its coefficients are
among $0,1,-1$. The source verifies the size predicate also
when $i=j$, in which case the polynomial is zero.

**Free coordinates and the finite exceptional set.**
In [P.M02556 19–35](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L19-L35), a coordinate $`l`$ of $z$
is free at $`h`$ if every $P\in\mathcal P_h(J)$ vanishing at $z$
still vanishes at every replacement of the $`l`$-th value.
The definition only speaks about tests that are zero at $z$.
To preserve the other tests, the source uses `v852754`.
For a fixed polynomial $P$ with $P(z)\ne0$, specialize
all variables other than $X_l$ at the coordinates of $z$,
and leave $X_l$ as the univariate indeterminate $Y$.
Call the resulting polynomial over $K$ $Q_P(Y)$.
Composition of the two evaluations gives

$$
Q_P(a)=P(z[l\leftarrow a]).
$$

In particular $Q_P(z_l)=P(z)\ne0$, so $Q_P$ is nonzero.
Its zero set is finite.
If the family of size-$`h`$ tests is finite, form the set

```math
E_l=\bigcup_{\substack{P\in\mathcal P_h(J)\\P(z)\ne0}}
\{a\in K:Q_P(a)=0\}.
```

It is a finite union of finite root sets.
For a replacement $a\notin E_l$, any test previously nonzero
stays nonzero, by the definition of $E_l$.
Any test previously zero stays zero by freeness.
Thus the full bounded equivalence $z\sim_h z[l\leftarrow a]$
holds outside $E_l$.
This is the lemma `w196953.fin`.
The exceptional set depends on the tuple and the coordinate;
the source requires neither a uniform list of exceptions
nor an explicit cardinal bound on this set.

**Finiteness even when the isolating polynomial varies.**
The following observation in [P.M02556 43–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L43-L53),
`v939934`, is used after projection in the final argument.
For an arbitrary set $A\subseteq K^J$ with finite $J$, put

```math
D_A(f)=\{x\in A:f(x)\ne0\},\qquad
\mathfrak a=\{f\in K[X_J]:D_A(f)\text{ is finite}\}.
```

The source equips $\mathfrak a$ with the structure of an ideal:
$D_A(0)$ is empty, $D_A(f+g)$ lies in
$D_A(f)\cup D_A(g)$, and $D_A(cf)$ lies in $D_A(f)$
for any polynomial multiplier $c$.
The polynomial ring in the finite variable set is Noetherian.
Take a finite generating set $f_1,\ldots,f_m$ of $\mathfrak a$.
A point $p\in A$ outside every $D_A(f_i)$ has evaluation
kernel containing all the generators, hence all of $\mathfrak a$.
It cannot have $f(p)\ne0$ for any $f\in\mathfrak a$.
Consequently

```math
\{p\in A:\exists f,\ p\in D_A(f),\ D_A(f)\text{ finite}\}
\subseteq\bigcup_{i=1}^m D_A(f_i).
```

The right-hand side is finite.
Notice that $A$ need not itself be finite or closed,
and the polynomial certifying membership on the left may
vary with the point.

**A bounded tuple of free natural constants.**
In [P.M02556 88–121](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L88-L121), fix a parameter tuple
$x:\sigma\to K$, an auxiliary index set $\tau$, and suppose
that the size-$`h`$ test family on $\sigma\sqcup\tau$ contains
at most $N$ polynomials. The goal of `w623496` is to choose
$b:\tau\to\mathbb N$ with each $b_l\le Nh$,
such that all the auxiliary coordinates of $(x,b)$ are free
at $`h`$ simultaneously.
Here and below a natural constant is mapped into $K$.

For each test $P$, use partial evaluation

$$
R_P(Y)=P(x,Y)\in K[X_\tau].
$$

The composition identity in lines 93–95 gives
$R_P(y)=P(x,y)$ for every $y$.
The total degree of $R_P$ is at most the original total degree:
in each monomial, substituting a constant for a parameter
variable replaces its contribution to degree by zero, while
leaving each remaining variable's exponent unchanged.
Applying the degree bounds to the finite monomial sum
gives $\deg R_P\le\deg P\le h$.

Discard the tests with $R_P=0$ as polynomials and take

```math
H(Y)=\prod_{\substack{P\in\mathcal P_h(\sigma\sqcup\tau)\\R_P\ne0}}
R_P(Y).
```

This product is nonzero because the coefficient ring is a field.
Its total degree is at most $Nh$ by the number of retained tests
and the bound on each factor.
In particular, its degree in each variable is at most $Nh$.
The map from natural numbers into $K$ is injective:
$K$ contains $k_0$ and has characteristic zero.
The grid $`\{0,1,\ldots,Nh\}^\tau`$ therefore has $Nh+1$
distinct values available for each coordinate.
If $H$ vanished everywhere on this product of finite sets,
the polynomial evaluation lemma used at line 112 would give
$H=0$, since every individual variable degree is smaller
than the size of its corresponding set.
This contradiction chooses a tuple of natural constants
$b$ at which $H$ is nonzero.

Now if a size-$`h`$ test vanishes at $(x,b)$ and its partial
evaluation $R_P$ were nonzero, it would be a factor of $H$
vanishing at $b$. Thus $R_P=0$ as a polynomial.
Any replacement of one auxiliary coordinate still has the
same parameter tuple $x$, so the test continues to vanish.
This gives the claimed freeness for every auxiliary coordinate
with one common choice of $b$.
The proof does not choose the constants successively using
the exceptional sets of the previous lemma.

**Projecting predicates and transporting freeness.**
For [P.M02556 124–134](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L124-L134) the field is also
algebraically closed. The equivalence-extension input
allows a witness $w$ attached to one tuple $z$ to be
replaced by a witness $w'$ attached to $z'$:
under the total coordinate-count bound,

$$
z\sim_{U(9,h)}z'
\quad\Longrightarrow\quad
(z,w)\sim_h(z',w')
$$

for some $w'$ and each given $w$.
Thus projection of a section-defect set at $`h`$ is invariant
at $U(9,h)$ (`w796031`).

The freeness predicate itself is invariant at $U(9,h)$
when $|J|+1\le h$ (`w032519`).
To see the direction of the argument, let $z$ be free
at coordinate $`l`$ and $z\sim_{U(9,h)} z'$.
Take a test $P$ of size $`h`$ vanishing at $z'$, and an arbitrary
replacement $w=z'[l\leftarrow a']$.
By weakening the bounded equivalence, $P(z)=0$.
Apply equivalence extension in the direction from $z'$ to $z$
with the single extra value $a'$.
It gives an extra value $a$ at $z$ and equivalence at $`h`$
of the two enlarged tuples $(z',a')$ and $(z,a)$.
The injection from $J$ into $`J\sqcup\{\ast\}`$ that sends $`l`$
to the new index and every other coordinate to its old index
restricts this equivalence to

$$
z'[l\leftarrow a']\sim_h z[l\leftarrow a].
$$

Freeness of $z_l$ gives $P(z[l\leftarrow a])=0$.
Transfer the vanishing through the last equivalence to $w$.
This is why the proof needs one extra index rather than simply
applying the old equivalence to arbitrary replacements.

The cardinality estimate `w361913` comes from the supplied
polynomial-closure-properties input with the second index set
empty: if $|J|\le h$, then
$|\mathcal P_h(J)|\le U(1,h)$.
This input supplies the finite test family used in the
following construction.

**Sections with maximal coordinate constraints.**
The lemma `v537254` in [P.M02556 136–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L136-L168)
starts with $S\subseteq K^{\sigma\sqcup\tau}$ invariant at $`h`$
and the inequality $|\sigma|+2|\tau|+2\le h$.
For $I\subseteq\tau$, define a set of triples by

```math
T_I=\{(y,b,p):(y,p)\in S,\ p_l=b_l\text{ for }l\in I\}.
```

The retained coordinate indices inject into the full index set.
Precomposing a tuple with this injection drops its middle block.
The projection of tuples can identify distinct tuples.
The equalities $p_l=b_l$ are bounded tests, so $T_I$ is
invariant at $`h`$ by the preceding closure lemmas.
Its projection

```math
D_I=\{(y,b):\exists p,\ (y,b,p)\in T_I\}
```

is invariant at $U(9,h)$.
The source constructs $G_I\subseteq T_I$ by adding two conditions:
every $`b_l`$ in $(y,b)$ is free at $U(9,h)$, and
$`(y,b)\notin D_{I\cup\{l\}}`$ for every $`l\notin I`$.
The second condition is maximality of the set of imposed
equalities for that fixed pair $(y,b)$.

All three conditions defining $G_I$ transfer under
equivalence at $U(18,h)$.
For the first condition weaken the tests to $`h`$.
For freeness use the just-proved freeness invariance at
$U(9,U(9,h))$, bounded by $U(18,h)$.
For the maximality conditions use the complement of each
projected set $`D_{I\cup\{l\}}`$, invariant at $U(9,h)$,
and restrict the full triple to its first two blocks.
These are the three components of the first conclusion of
the lemma, at lines 150–154.

Fix $(y,b,p)\in G_I$.
For every $`l`$, freeness and finiteness of the test family
give a finite exception set $E_l$ as above, at $U(9,h)$.
Consider any point $`p'`$ of the section

```math
A_I(y,b)=\{p':(y,p')\in S,\ p'_j=b_j\text{ for }j\in I\}.
```

The source proves $`p'_l\in E_l\cup\{b_l\}`$ for every $`l`$.
Suppose instead that $`p'_l\notin E_l\cup\{b_l\}`$.
Then $`l\notin I`$.
Replace the middle value $`b_l`$ by $`p'_l`$, writing the
new middle tuple as $`b'`$.
Freeness outside the exception set gives
$`(y,b)\sim_{U(9,h)}(y,b')`$.
All equalities for indices in $`I`$ are still satisfied by $`p'`$,
since none of them uses the changed coordinate.
The extra equality at $`l`$ holds by construction.
Thus $`(y,b')\in D_{I\cup\{l\}}`$ with witness $`p'`$.
Invariance of this projection transfers membership back to
$(y,b)$, contradicting the defining maximality of $G_I$.
Therefore

```math
A_I(y,b)\subseteq\prod_{l\in\tau}(E_l\cup\{b_l\}).
```

The product is finite. This proves the finite-section
conclusion without assuming that the original fibre of $S$
at $y$ is finite.

For the existence conclusion, suppose $y$ has a witness in $S$.
Use the bounded-natural-constants lemma at $U(9,h)$
on the pair $(y,b)$.
The cardinal bound on the tests is $U(1,U(9,h))=U(10,h)$,
so the selected constants satisfy
$b_l\le U(10,h)U(9,h)$.
Choose an inclusion-maximal $`I`$ among the finite subsets
of $\tau$ for which $D_I$ contains $(y,b)$.
The empty set is feasible because the fibre is nonempty.
A witness $p$ for the maximal set then belongs to $G_I$,
by the already established freeness and maximality.
This is the existence part at lines 164–168.

**Why the final free-coordinate contradiction uses the original section.**
Here $(\sigma,\tau)=(\iota,\pi)$ in the notation of the preceding argument.
The point-selection theorem starts by isolating the chosen minimal
prime with a nonzero polynomial $f$ of degree at most $D$.
At [P.M02556 79–86](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L79-L86), `v010477` writes
$f$ with coefficients indexed by the box
$\Lambda=\tau\to\operatorname{Fin}(D+1)$.
Every monomial in its support lies in this box since each
exponent is bounded by the total degree.
The map from the box into finitely supported exponents is
injective, and assigning the original coefficient to each
box entry (zero off the support) gives the identity

$$
f(p)=\sum_{w\in\Lambda}c_w\prod_jp_j^{w_j}.
$$

In lines 178–196 the coefficients are treated as variables.
The count $|\Lambda|\le(D+1)^s$ and the sum of exponents
at most $sD$ control the monomials
$C_w\prod_jX_j^{w_j}$ in the enlarged coordinate ring.
The polynomial-closure input bounds the entire sum at
$g=U(1,2(D+1)^s+sD+2s+2)$.
Consequently nonvanishing of the sum is an invariant
condition at $g$, and the finite-section construction applies
to the enlarged family.

The chosen section point has fixed original parameters
$\kappa$, fixed natural constants $b$, and a coefficient
tuple for $f$. In [P.M02556 201–218](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L201-L218)
the source projects a set with variables consisting of the
distinguished value $a$, the pair $(\kappa,b)$, the coefficient
array $c$, and a prospective point $`p'`$.
In lines 204–208 the retained indices inject into the larger index set.
Precomposition forgets $a$ and puts the retained coordinates in the order
$((\kappa,c),b,p')$ required by $G_I$.
The condition is membership in $G_I$ together with
$a=p'_l$.
Since $G_I$ is invariant at $U(18,g)$, this condition is
also invariant there, using the coordinate equality lemma.
Projection onto $(a,\kappa,b)$ is invariant at
$U(9,U(18,g))\le U(27,g)$.

Suppose the distinguished value $p_l$ were free at $`U(27,g)`$
in the tuple $(p_l,\kappa,b)$.
The finite exceptional set lemma would give the same
bounded tests for every replacement $a$ outside a finite set.
Projection invariance would therefore produce, for every
such $a$, some coefficient array $c'$ and point $`p'`$ with
$p'_l=a$ and $((\kappa,c'),b,p')\in G_I$.
The coefficient array is permitted to vary with $a$.
The point $`p'`$ lies in the fixed section

```math
A_I=\{x:(\kappa,x)\in S,\ x_j=b_j\text{ for }j\in I\}
```

of the original family, and the polynomial given by $c'$
is nonzero at $`p'`$.
The finite-section conclusion for the enlarged family
says precisely that the part of $A_I$ on which that polynomial
is nonzero is finite.
By `v939934`, only finitely many points of $A_I$ can belong
to any finite principal open of $A_I$.
Their $`l`$-th coordinate values form a finite set.
This contradicts infinitude of $K$, because every $a$
outside the finite exception set was obtained in this way.
It is not sufficient to apply finiteness to a single
coefficient array: the Noetherian-ideal argument above
is needed for the union over the varying arrays.

Negate the freeness predicate. The witness is a size-$`U(27,g)`$
polynomial $P$ vanishing at $(p_l,\kappa,b)$, together with
a tuple differing only in the distinguished coordinate
at which $P$ does not vanish.
In lines 221–230 the polynomial substitution sends the
distinguished variable to $X_{\mathrm{none}}$,
the original parameter variables to $X_{\mathrm{some}(i)}$,
and the middle variables to constants $b_j$ in $k_0$.
Each integer $b_j$ is at most $U(10,g)U(9,g)$. The coefficient lemma
needs a strict inequality, so the proof uses the larger budget
$U(27,g)+U(10,g)U(9,g)+1$ (P.M99259 41 and P.M02556 225–228).
The polynomial-closure substitution bound gives the
new size $U(1,U(27,g)+U(10,g)U(9,g)+1)$.
Composition of evaluation with substitution preserves
both the vanishing at $(p_l,\kappa)$ and the nonvanishing
at the replacement distinguished value.
This yields the separating witness of the original
minimal-prime theorem.

See the [reading free-coordinate and finite-open lemmas](../../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L20-L59),
[monomial box and bounded constants](../../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L85-L127),
[projection and finite sections](../../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L130-L174),
and [point selection and substitution](../../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L179-L236).

### Applying the finite sections to the chosen component

In lines 176–200 the proof writes $f$ using a bounded monomial array and treats its coefficients as extra parameters. Apply the bounded-section lemma [P.M02556 136–168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L136-L168) to the enlarged family with the condition $f(p)\ne0$. With

$$
g=U(1,2(D+1)^s+sD+2s+2),
$$

it supplies an index subset $`I`$, natural constants $b_l\le U(10,g)U(9,g)$ and a point $p$ on the selected section. Its section in the enlarged fibre, where the coordinates indexed by $`I`$ equal $`b_l`$, is finite. The chosen point still satisfies $f(p)\ne0$, so the inclusion above applies.

For each $`l`$, lines 201–218 show that the distinguished value $p_l$ is not free for the bounded relations at $`U(27,g)`$ with the parameters $(\kappa,b)$ fixed. Here free means that every bounded polynomial vanishing at the tuple would continue to vanish after replacing that coordinate by any value. If it were free, all but finitely many replacements would have the same bounded relation tests, by P.M02556 19–35. The projected section condition transfers to these replacements. Each would then occur as the $`l`$-th coordinate of a point of the fixed section of the original fibre lying in some finite principal open of that section. By [P.M02556 43–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M02556.lean#L43-L53), only finitely many such points exist, even though the witnessing principal open may vary. Indeed the polynomials with finite nonzero locus on a set form an ideal, and finitely many generators suffice by Noetherianity. This contradicts infinitude of $K$.

Negating freeness produces a bounded polynomial vanishing at $p_l$ but not at some other distinguished value. In lines 219–230 substitute the constants $`b_l`$ and keep the parameter variables and distinguished variable. The evaluation identity for this substitution preserves both witnesses. The polynomial-size bound becomes

$$
C(s)=U(1,U(27,g)+U(10,g)U(9,g)+1).
$$

The estimates in [P.M99382 9–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99382.lean#L9-L23) give $C(s)\le\operatorname{ackIterate}(7,100^3,s)$. The intermediate indexed bound for $g$ is `Control 7 300 s`, the three subsequent bounds have indices $900,900,901$, and the final composition yields the stated common bound. The bound applies to the chosen point on each minimal prime. Other points of the fibre may have larger degree.

See the [reading proof](../../Edition/P/UniformPoints/S/SectionDefectClosureProperties.lean#L179-L236) and [growth assembly](../../Edition/P/UniformPoints/G/GradeFunctionGrowthBounds.lean#L14-L28).

## Local order criteria and the ramification weights for descent

Two local comparison inputs enter the global proof at P.M22716 41–42.
The first, w916509, tests a weighted determinant bound using a corrected field element and its natural valuation order.
The second, w224452, transports the regular determinant bounds from a finite Galois extension to weighted bounds on the original field.
The weights in the second result are obtained from ramification indices, rather than chosen arbitrarily to satisfy the local tests.
We follow the two computations separately, retaining the local dichotomy in each.

### The monomial alternative at a discrete place

Use a characteristic-zero field extension $K/k$ with a finite frame $(z,D)$ as in w387038.
Fix a discrete valuation subring $O$ over $`k`$, and write $v_O$ for its intrinsic multiplicative valuation.
For a finite tuple $`h`$, write $J_D(h)=w707046(D,h)$ for its Jacobian determinant.
The monomial alternative w239808 in [P.M99919 13–77](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99919.lean#L13-L77) begins with an adapted tuple $v$ whose distinguished coordinate $v_i=\pi$ is a uniformizer.
Suppose the entries $h_j$ belong to $O$, and suppose natural numbers $a_j$ satisfy $v_O(h_j)=v_O(\pi)^{a_j}$.
The conclusion is the disjunction

$$
v_O(J_D(h))\le v_O\left(J_D(v)\prod_j h_j\right)
$$

or the existence of an adapted tuple $y$ with distinguished index $i_0$, satisfying

$$
y_{i_0}=h_{i_0},\qquad
y_j=h_j^{a_{i_0}}/h_{i_0}^{a_j}\quad(j\ne i_0).
$$

At this stage the $h_j$ are not assumed to form a transcendence basis.
Their nonvanishing follows instead from the positive value of the uniformizer and the equations for their values.

The adapted frame theorem w537204 gives the frame $E$ dual to $v$, the determinant transformation, and integrality of derivatives of elements of $O$ in this frame.
The adapted-basis theorem gives the ground-field inclusion and the determinant estimate for this frame.
Since the value of $\pi$ is positive, every power of it is positive, and hence $h_j\ne0$ for every $j$.
The determinant transformation gives $J_D(h)=J_D(v)J_E(h)$.
If the first alternative in the disjunction fails, the inequality $v_O(J_E(h))\le v_O(\prod_jh_j)$ must fail too.
Indeed multiplication by $v_O(J_D(v))$ would otherwise give the first alternative.
We work with this failure in the adapted frame.

If every $a_j$ were zero, all $h_j$ would have value one.
The derivative-closure property would make the matrix of their derivatives in $E$ integral.
Its determinant would have value at most one by the integral determinant estimate.
The product of the $h_j$ would have value one as well.
This contradicts the failed inequality.
Therefore some index $i_0$ satisfies $a_{i_0}\ne0$.
Choose one such index; the proof does not require an index of maximal or minimal positive order.

Define $y$ by the displayed power ratios and by retaining $h_{i_0}$ at the distinguished index.
For $j\ne i_0$, the numerator and denominator have equal positive value, since

$$
a_j a_{i_0}=a_{i_0}a_j.
$$

Thus $v_O(y_j)=1$.
The distinguished coordinate belongs to $O$ by assumption on $`h`$, and its value is strictly below one because $a_{i_0}>0$.
In particular every entry of $y$ is integral.
The remaining work is to prove the basis and polynomial unit conditions, not merely to check the values of the entries individually.

### The Jacobian of the ratio tuple

For the determinant computation in P.M99919 37–60, introduce

$$
s_{i_0}=1,\qquad s_j=y_j a_{i_0}/h_j\quad(j\ne i_0).
$$

For a nonzero field element $c$ and a natural $b$, differentiation gives

```math
E_\ell(c^b)=c^b\,b\,E_\ell(c)/c.
```

The proof treats $b=0$ first and uses the Leibniz power identity and the nonzero denominator in the successor case.
Apply this identity and the quotient rule to the coordinates of $y$.
For $j\ne i_0$ one gets

$$
E_\ell(y_j)=s_j E_\ell(h_j)
 -\frac{y_j a_j}{h_{i_0}}E_\ell(h_{i_0}).
$$

For the distinguished coordinate, $E_\ell(y_{i_0})=E_\ell(h_{i_0})$.
Transpose the derivative matrices so that the coordinate index is the row index.
After scaling the rows of the old matrix by $s_j$, the new matrix differs only by adding multiples of the distinguished row to the other rows.
The determinant identity for these row operations is valid also when there is only one coordinate.
Transposition leaves determinants unchanged.
Consequently

$$
J_E(y)=\left(\prod_j s_j\right)J_E(h).
$$

The product of the $s_j$ times the product of the $h_j$ has value $v_O(h_{i_0})$.
For each nondistinguished factor, $s_jh_j=y_ja_{i_0}$, which has value one.
Here $a_{i_0}$ is nonzero in the characteristic-zero ground field, and its value is one since the valuation is over $`k`$.
For the distinguished factor, $s_{i_0}h_{i_0}=h_{i_0}$.
This also proves that the value of the product of the $s_j$ is positive.
If $v_O(J_E(y))\le v_O(h_{i_0})$, the two determinant/product identities and cancellation of that positive value would imply $v_O(J_E(h))\le v_O(\prod_jh_j)$.
That contradicts the failed inequality.
Hence the new tuple satisfies the strict estimate

$$
v_O(J_E(y))>v_O(h_{i_0}).
$$

In particular its Jacobian is nonzero.

The source proves algebraic independence directly using the polynomial induction w451839.
A nonzero constant does not evaluate to zero in the field.
For the derivative step, replace the coordinate at an index $j$ by the evaluation of a polynomial whose relevant partial derivative evaluates to a nonzero element.
The determinant identity w292125 identifies the resulting determinant with the original determinant times that evaluated partial derivative.
If the polynomial evaluates to zero, the replaced coordinate is zero and its derivative column vanishes.
This contradicts the nonzero determinant established above.
The polynomial induction therefore excludes all nonzero polynomial relations.
The cardinality of the tuple equals that of the original transcendence basis, since the index type is unchanged.
The finite-cardinality criterion for transcendence bases makes this algebraically independent tuple a transcendence basis.
This is the first component of adaptedness for $y$.

It remains to verify the valuation-one property for nonzero polynomials using only the nondistinguished variables.
Apply the same polynomial induction, now restricted to the indices other than $i_0$.
A nonzero constant has value one because the valuation contains the ground field.
In the derivative step choose $P$ and $j\ne i_0$ such that $v_O((\partial_j P)(y))=1$.
Its evaluation at $y$ is integral, since all the coefficients and coordinates are integral.
If its value is not one, the value is strictly below one.
By maximality of the uniformizer value it is at most $v_O(\pi)$.
Replace $y_j$ by this evaluation.
The determinant identity multiplies $J_E(y)$ by $(\partial_j P)(y)$. The new Jacobian therefore has the same valuation as $J_E(y)$.
The adapted-frame determinant estimate for the modified tuple gives

```math
v_O(\pi)\,v_O(J_E(y))
 \le v_O\left(\prod_{\ell\ne j}y_\ell\cdot P(y)\right).
```

Only the distinguished factor and the replaced coordinate can have value below one in this product.
Thus the right side is at most $v_O(h_{i_0})v_O(\pi)$.
Cancel the positive value of $\pi$.
The conclusion contradicts the strict estimate for $J_E(y)$.
This verifies the polynomial unit property and completes w239808.
It is important that the original proof proves adaptedness after the determinant computation; equal values of individual monomial ratios do not by themselves give adaptedness.
See [the monomial alternative](../../Edition/P/UniformPoints/L/LocalJacobianAndOrderCriteria.lean#L18-L82).

### The exact order of the corrected element

The natural order w875373 in [P.M33025 17](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33025.lean#L17) is the supremum of the natural $b$ for which $v_O(x)\le v_O(\pi)^b$ for every uniformizer $\pi$.
The helper w006822 of [P.M99919 79–81](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99919.lean#L79-L81) proves that if $v_O(x)=v_O(\pi)^a$, this supremum is $a$.
For any other uniformizer its value is at least that of $\pi$, by the defining maximality condition.
Hence $a$ is in the set defining the supremum.
Conversely, if $b$ belongs to that set, apply its defining inequality at $\pi$.
Because $0<v_O(\pi)<1$, the power inequality gives $b\le a$.
Thus $a$ is the greatest element of the set.
This argument does not require assigning an infinite integer order to zero.

The predicate v904517 of [P.M33025 23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33025.lean#L23) is the existence of the adapted power-ratio tuple, now using these intrinsic natural orders.
The local bound w056814 is at line 26.
For a frame $h,D'$ with all $h_j$ integral at $O$, a field element $g$, and $e\ne0$, put

$$
G=g\left(\frac{\prod_jh_j}{J_D(h)}\right)^m/e.
$$

The basis property gives $h_j\ne0$, and the frame-change theorem gives $J_D(h)\ne0$.
Write $r=m\lceil/\rceil\mu(O)$, which satisfies $r\le m$.
The theorem w916509 of [P.M33025 37–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33025.lean#L37-L39) has two conditional clauses.
If v904517 fails, $G\in O$ implies the weighted bound.
If v904517 holds, the valuation of an element cannot increase under any logarithmic derivation $h_jD'_j$, and the weighted bound is equivalent to $G\in O$ together with $r\le w875373(O,G)$ when $G\ne0$.
The order condition is conditional on nonvanishing even though the integrality condition is not.
Neither clause says that integrality alone is sufficient in the second case.

The local computation w017091 in [P.M99919 99–166](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M99919.lean#L99-L166) first takes an arbitrary natural-order function with the power-identification property of w006822.
Choose a uniformizer $\varpi$ and the factorization of nonzero integral elements into a unit times a power of $\varpi$.
For any uniformizer $\pi$ the two uniformizer values agree by maximality.
It follows that every nonzero $x\in O$ satisfies $v_O(x)=v_O(\pi)^{\operatorname{ord}(x)}$ for the given order function.
In particular this holds for all the entries of $`h`$.

When v904517 fails, use w999701 at $O$.
If every field element has the degree-one determinant bound, apply it to $J_D(h)/\prod_jh_j$.
Otherwise w999701 supplies an adapted tuple with its distinguished coordinate a uniformizer.
Apply w239808 using the orders of the entries of $`h`$ just obtained.
Its power-ratio alternative is excluded by failure of v904517.
Its determinant alternative therefore gives the degree-one bound for $J_D(h)/\prod_jh_j$, with that adapted tuple as witness.
Raise this bound to degree $`m`$.
For any uniformizer $\pi$, multiply the tested element by $G\pi^{m-r}e$.
If $G\in O$, the multiplier has value at most $v_O(e)$ because $\pi^{m-r}$ has value at most one.
The multiplicative bound rule gives a degree-$`m`$ bound with factor $v_O(e)$.
Cancel the reciprocal determinant factors, the nonzero $e$, and the nonzero product of the entries of $`h`$ in the tested element.
The result is the weighted determinant bound for $g\pi^{m-r}$.
This proves the first clause for every uniformizer.

Now suppose v904517 holds, with adapted tuple $y$ and distinguished index $i_0$.
For a fixed $`i`$ use the derivation $\delta=h_iD'_i$.
For every $j$, the quotient $\delta(h_j)/h_j$ is zero or one by duality.
For each nondistinguished coordinate the quotient-rule identity w213559 at P.M99919 83–91 gives

$$
\delta(y_j)=y_j\left(
 a_{i_0}\frac{\delta(h_j)}{h_j}
 -a_j\frac{\delta(h_{i_0})}{h_{i_0}}\right).
$$

The factor $y_j$ is integral by adaptedness.
All the other terms of this expression are integral, so the derivative is integral.
For the distinguished coordinate $y_{i_0}=h_{i_0}$, the corresponding logarithmic quotient is also zero or one.
The coordinate is nonzero and has value below one.
The extension theorem w872861 applied to this adapted tuple now gives

$$
v_O(h_iD'_i c)\le v_O(c)
$$

for all field elements $c$.
This is the additional differential conclusion of the second clause of w916509.

### Equality of the two local Jacobian comparisons

Fix a uniformizer $\pi$ at $O$.
Replace $y_{i_0}$ by $\pi$ to obtain an adapted tuple $v$ using the adapted-basis theorem.
Take its dual frame $E$.
For clarity, denote the following values in the one value group at $O$ by

$$
p=v_O(\pi),\quad H=v_O(\prod_jh_j),\quad
J=v_O(J_D(h)),\quad U=v_O(J_D(v)).
$$

The quantities $p,H,J$ are positive by the relevant nonvanishing.
The key identity proved at P.M99919 147–157 is

$$
UH=Jp.
$$

For one inequality, apply the determinant estimate to the matrix with entries $h_iD'_i(v_j)/v_j$.
They are integral by the logarithmic derivative bounds and nonvanishing of all coordinates of $v$.
Its determinant has value at most one.
The determinant scaling formula gives

```math
H\,v_O(J_{D'}(v))\le v_O(\prod_jv_j)\le p.
```

The last inequality uses integrality of every nondistinguished coordinate and $v_{i_0}=\pi$.
Multiply by $J$ and use the frame-change identity to obtain $UH\le Jp$.
For the other inequality, use the adapted-frame determinant estimate for $E$ on the integral tuple $`h`$.
It gives $`p\,v_O(J_E(h))\le H`$.
Multiply by $U$ and apply the frame transformation $J_D(h)=J_D(v)J_E(h)$.
This proves $Jp\le UH$.
Both comparisons use the original determinant estimates, rather than identifying the valuations of all determinants without proof.

Write $m=r+t$ using $r\le m$.
The local Jacobian criterion w931621 at the adapted tuple $v$ says that the bound for $g\pi^{m-r}$ with factor $v_O(e)$ is equivalent to

$$
v_O(g)p^t\le v_O(e)U^{r+t}.
$$

The ordered-group identity w011199 at P.M99919 93–97 uses $U(H/J)=p$.
Multiply the inequality by $(H/J)^{r+t}$, which is positive.
Cancel the positive factor $p^t$ and divide by $v_O(e)>0$.
The resulting inequality is precisely

$$
v_O(G)\le p^r.
$$

Every operation is reversible under the nonvanishing hypotheses.
This proves the equivalence separately for each uniformizer.

If the weighted bound holds for all uniformizers, apply the equivalence at the chosen $\varpi$.
Since its value is less than one, the resulting inequality gives $G\in O$.
If $G\ne0$, the factorization identifies its value with $v_O(\varpi)^{\operatorname{ord}(G)}$.
Comparison of powers of a value strictly below one gives $r\le\operatorname{ord}(G)$.
Conversely, suppose the integrality and the conditional order bound hold.
For $G=0$, the needed valuation inequality is immediate.
For $G\ne0$, apply the factorization with any uniformizer and use the inequality of the exponents to obtain $v_O(G)\le p^r$.
The local equivalence then gives the bound at that uniformizer.
This completes w017091 without taking an order of a zero element.

Finally w189195 at P.M99919 168–171 proves the inequality $m\lceil/\rceil\mu\le m$.
For $\mu=0$ it follows from the natural-number division convention.
For positive $\mu$, the ceiling-division characterization reduces it to $m\le\mu m$.
The assembly w725579 in [P.M32040 7–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32040.lean#L7-L9) supplies w017091 with the actual natural-order function, w006822, and this inequality for $r$.
This is exactly w916509.
See [the local order criterion](../../Edition/P/UniformPoints/L/LocalJacobianAndOrderCriteria.lean#L84-L176) and [its assembly](../../Edition/P/UniformPoints/L/LocalValuationInputAssembly.lean#L12-L14).

### Extending and restricting discrete places

We turn to the descent statement w224452 in [P.M33133 24–25](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M33133.lean#L24-L25).
The hypotheses include the Galois extension $N/K$ from w139441 and the frame $D$ on the image of a tuple $z$ from $K$.
The conclusion provides a dual frame $D_0$ for $z$ over $`k`$ in $K$ and a positive natural weight $\mu$ on valuation subrings of $K$.
For every finite tuple $x$ in $K$, integer $c$, degree $`m`$ and $g\in K$, the weighted global bound for $D_0,\mu$ with factor $H_x^c$ is equivalent to the ordinary global bound for $D$ on the images, with factor $H_{\bar x}^c$.
The same $\mu$ must work for all these inputs.
Its construction uses the local ramification comparison in P.M70366.

The first helper w074524 in [P.M70366 15–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70366.lean#L15-L26) starts with a discrete valuation ring $V$ of $K$ and a Dedekind domain $B$ with fraction field $N$.
The compatible ring map from $V$ to $B$ carries a chosen irreducible $\pi_0$ into a prime $P$ lying over the maximal ideal of $V$.
The image of $\pi_0$ in $N$ is nonzero by injectivity of the field map.
Therefore $P$ is nonzero.
The associated height-one prime of $B$ supplies a discrete valuation of $N$.
Its valuation subring $O$ contains the image of $V$ because every element of $B$ has value at most one at that prime.
The comap of $O$ to $K$ is not the whole field.
Otherwise $\pi_0^{-1}$ would have value at most one, contradicting the value strictly below one of the image of $\pi_0$.
The maximality of a discrete valuation subring among proper valuation overrings now gives $O\cap K=V$.
Here the intersection denotes comap along the field embedding, not a comparison of the underlying value-group types.

For a finite separable extension $N/K$, take $B$ to be the integral closure of $V$ in $N$.
It is a Dedekind domain with fraction field $N$ by the imported finite-extension theorems.
Lying over supplies a maximal ideal of $B$ over the maximal ideal of $V$.
Apply w074524 to this ideal and the canonical algebra map.
This is v834982 at P.M70366 28–33, giving a discrete extension of every discrete place downstairs.

Conversely v586620 at P.M70366 35–43 restricts a discrete place $O$ of an algebraic extension $N/K$ over $`k`$.
The valuation-subring restriction theorem says the comap is either discrete or the whole field.
If the whole field $K$ were contained in $O$, algebraicity of $N/K$ would imply integrality of every element of $N$ over $O$.
In particular the inverse of a uniformizer of $O$ would be integral over $O$.
Since valuation rings are integrally closed in their fraction field, it would belong to $O$.
This contradicts its value strictly greater than one.
Thus the comap is discrete.
It contains the image of $`k`$ by the scalar-tower identity and the over-$`k`$ condition on $O$.

At a discrete valuation ring, w951349 at P.M70366 45–47 expresses the value of any nonzero element of value below one as a strictly positive natural power of the value of a chosen uniformizer.
This follows from the uniformizer factorization with an exponent of the form $a+1$.
The next lemma v116123 extends the assertion to all nonzero field elements using integer powers.
For an element of value below one, take the positive exponent just obtained.
For value one take exponent zero.
For value above one, apply the positive exponent result to its inverse, and negate the exponent.
The result is a value identity, not a choice of a unit factor in the field.
See [the place extension and order lemmas](../../Edition/P/UniformPoints/R/RamificationAndValuationBounds.lean#L20-L58).

### The ramification exponent in the determinant bound

The two ordered arithmetic lemmas w868153 and w365333 in [P.M70366 54–68](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70366.lean#L54-L68) prepare the local comparison.
For $0<p<1$, $J>0$ and integer exponents $a,b$, cancellation of $J^m$ gives

$$
J^mp^a\le (Jp^b)^m\quad\Longleftrightarrow\quad bm\le a.
$$

The reversal of order comes from the base $p<1$ and is valid for integer, not just natural, powers.
For a positive natural $e$, the ceiling-division characterization gives

$$
(1-e)m\le en
\quad\Longleftrightarrow\quad
0\le n+(m-m\lceil/\rceil e)
$$

for $n\in\mathbb Z$.
In the source, first establish $m\lceil/\rceil e\le m$ to rewrite the cast of the natural subtraction.
In the forward direction, the integer inequality implies $n+m\ge0$.
Represent this integer by a natural $t$.
Then $m\le et$, so the ceiling quotient is at most $t=n+m$.
In the reverse direction, multiply the lower bound on $n+m$ by $e$ and use $m\le e(m\lceil/\rceil e)$.
These two implications prove the exact exponent without replacing ceiling division by real division.

The local theorem v807956 in [P.M70366 75–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70366.lean#L75-L120) compares two discrete places $O$ upstairs and $V$ downstairs with $O\cap K=V$.
Choose uniformizers $\pi$ and $\pi_0$ respectively and a positive $e$ such that

$$
v_O(\bar\pi_0)=v_O(\pi)^e.
$$

An overbar indicates the field embedding into $N$.
The desired equivalence is between the degree-$`m`$ bound with factor one for $\bar g$ at $O$ and the degree-$`m`$ bound with factor one for $g\pi_0^{m-m\lceil/\rceil e}$ at $V$.
First restrict the discrete place by v586620.
The uniqueness of extension of derivations in the algebraic characteristic-zero extension gives compatibility of the derivative matrices for tuples from $K$.
Applying the determinant to this entrywise compatibility gives $J_D(\bar w)=\overline{J_{D_0}(w)}$.

Apply the dichotomy w999701 at the downstairs place.
If all elements have the degree-one bound, treat degree zero separately.
In degree zero the two bounds simply assert the respective valuation inequalities with factor one.
The twisting exponent is zero.
Comparison of valuations under comap identifies these inequalities.
For degree $`m+1`$, the product of a degree-$`m`$ bound for one and a degree-one bound for any given element yields a degree-$`m+1`$ bound downstairs.
The original degree-one bounds give both of these factors, by taking powers as necessary.
In particular the twisted element on the downstairs side has the desired bound.
To get the upstairs bound for $\bar g$, map a witness tuple for $g$ downstairs to $N$.
The comap identity gives integrality of the mapped tuple at $O$.
The determinant compatibility and comparison of valuations give the required bound there.
Thus both sides of the equivalence hold in this branch for positive degree.

In the other branch let $w$ be the adapted tuple downstairs with distinguished coordinate $w_i$ a uniformizer.
Its image in $N$ is adapted at $O$: the basis ascends through the algebraic extension and the polynomial unit conditions follow by comap.
Its distinguished coordinate has value strictly below one.
Replace that coordinate upstairs by $\pi$ using the adapted-basis theorem.
Choose the frames dual to the mapped tuple and to this updated tuple.
The logarithmic specialization input w938007 compares the derivative of the old distinguished coordinate in the updated frame with a nonzero natural scalar.
More precisely, the difference between the ratio of the scaled derivative and that natural scalar has value below one.
The natural scalar has value one because it is nonzero in the characteristic-zero ground field and its inverse is also in the ground field.
The nonarchimedean equality for a difference of value below one therefore makes the scaled derivative ratio have value one.
The old distinguished coordinate has value $v_O(\pi)^e$: downstairs $w_i$ and $\pi_0$ have equal uniformizer values, and equality of values transfers under comap.
Solving the ratio identity gives value $v_O(\pi)^e/v_O(\pi)$ for the derivative of the old distinguished coordinate in the updated frame.
The change-of-frame determinant identity then yields the determinant value

```math
v_O(J_D(\bar w[i\mapsto\pi]))
 =v_O(\overline{J_{D_0}(w)})\,v_O(\pi)^{1-e}.
```

The exponent here is an integer and can be negative.
The determinant of the original frame on the downstairs tuple is nonzero by the basis property.
The determinant comparison is applied to the updated adapted tuple upstairs and the original adapted tuple downstairs.

If $g=0$, both local bounds hold directly.
Otherwise use v116123 on the nonzero element $g/J_{D_0}(w)^m$ downstairs.
For some integer $`n`$ this gives

$$
v_V(g)=v_V(J_{D_0}(w))^m v_V(\pi_0)^n.
$$

By comparison under comap, the analogous equality holds upstairs for the images of these elements.
Using the ramification identity, the final factor upstairs is $v_O(\pi)^{en}$.
The adapted determinant criterion upstairs, the determinant update formula, and w868153 turn the upstairs bound into $(1-e)m\le en$.
The adapted determinant criterion downstairs turns the twisted bound into $0\le n+(m-m\lceil/\rceil e)$.
By w365333 these are equivalent.
This proves v807956, with the exact correction dictated by ramification at the two places.
See [the ramification comparison](../../Edition/P/UniformPoints/R/RamificationAndValuationBounds.lean#L59-L125).

### Height factors and the global minimum of ramification indices

The theorem v044035 in [P.M70366 122–160](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M70366.lean#L122-L160) assembles the global equivalence.
The image of $z$ is a transcendence basis upstairs, so $z$ is a transcendence basis downstairs.
The downstairs field is finitely generated by the descent theorem for the finite generation hypothesis.
Choose its dual frame $D_0$ using w846000.
The extension $N/K$ is finite, by algebraicity together with finite generation, and separable by characteristic zero.

For each valuation subring $V$ of $K$, define $\mathcal E(V)$ to be the set of positive integers $e$ for which some discrete valuation subring $O$ of $N$ over $`k`$ comaps to $V$, with uniformizers $\pi,\pi_0$ satisfying $v_O(\bar\pi_0)=v_O(\pi)^e$.
For every discrete $O$ upstairs over $`k`$, restriction to $K$ is discrete by v586620.
Choose uniformizers at both places.
The image of the downstairs uniformizer is nonzero and has value below one upstairs.
The positive power lemma w951349 gives a witness $e$ in the set.
The weight is defined on all valuation subrings by

$$
\mu(V)=\max(1,\inf\mathcal E(V)).
$$

The infimum is the natural-number infimum used by the source.
This definition gives a positive weight even when the set is empty.
For a discrete $V$ over $`k`$, extension of places and the preceding construction show the set is nonempty.
The natural-number infimum is then attained and positive.
Thus at such a place the weight is the least of the eligible ramification indices.
No assertion that the indices are all equal is needed for the construction.

For a finite tuple $x$ in $K$ and an integer $c$, the local comparison must also handle the factor $H_x(V)^c$.
Use the height-maximum input top to choose $b\ne0$ in $K$ whose value at $V$ equals $H_x(V)$ and whose value is bounded by the height at all places upstairs after applying the field embedding.
At the given extension place $O$, the comap comparison gives the reverse height inequality:
the value of one and the value of every $\bar x_j$ are bounded by $v_O(\bar b)$.
Hence $v_O(\bar b)=H_{\bar x}(O)$.
The helper w714484 at P.M70366 71–72 moves a nonzero valuation factor to the tested element by multiplying by the inverse of the corresponding field element.
Use this helper with $b^c$ downstairs and $\bar b^c$ upstairs; both are nonzero even for negative $c$.
The field map commutes with integer powers.
The local equivalence v807956 for $b^{-c}g$ now gives the desired equivalence with height factors on both sides.
The downstairs twisting exponent is still $m-m\lceil/\rceil e$.
This establishes the auxiliary local equivalence lc before the global quantifiers are used.

Suppose the global weighted bound holds downstairs with the constructed $\mu$.
Take an arbitrary discrete upstairs place $O$ and the corresponding restriction and ramification data.
Since its index $e$ belongs to $\mathcal E(V)$, we have $\mu(V)\le e$.
Because both natural numbers are positive, the ceiling-division comparison gives

$$
m\lceil/\rceil e\le m\lceil/\rceil\mu(V).
$$

Therefore the twisting exponent required for $e$ is at least the exponent in the weighted hypothesis.
Write the larger exponent as the smaller exponent plus a natural $r$.
The extra multiplier $\pi_0^r$ has value at most one.
The multiplication rule for the determinant bounds gives the required bound downstairs for index $e$, preserving the height factor.
Apply lc to obtain the bound at $O$.
The argument holds at every discrete place upstairs, proving the ordinary global bound.

Conversely suppose the ordinary global bound holds upstairs.
Fix a discrete $V$ over $`k`$ and any chosen uniformizer $\pi_1$ downstairs.
Use the finite separable place extension lemma to show that $\mathcal E(V)$ is nonempty.
Choose witnesses at its least element by the natural-number infimum membership theorem.
Call this least positive index $e$ and the corresponding upstairs place $O'$.
Then $\mu(V)=e$.
The downstairs uniformizer in the witness for $e$ may differ from $\pi_1$.
Their intrinsic values at $V$ are equal by the two maximality conditions.
Comparison under comap transfers equality to $O'$.
Hence the same ramification power identity holds for the chosen $\pi_1$.
Apply the ordinary bound at $O'$ and the reverse local comparison lc using this uniformizer.
It gives the weighted bound with exponent $m-m\lceil/\rceil\mu(V)$ and factor \(H_x(V)^c\).
Since the original $V$ and $\pi_1$ were arbitrary, this is the required global weighted bound.
The construction of $\mu$ and the two directions do not depend on the height tuple, its exponent, the section degree or the tested element.

The wrapper in [P.M22883 5–7](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M22883.lean#L5-L7) invokes v044035 under the Galois hypotheses of w224452.
See [the global weight construction](../../Edition/P/UniformPoints/R/RamificationAndValuationBounds.lean#L127-L165) and [the descent assembly](../../Edition/P/AdditionalResults/U/UniformPointsGaloisWeightDescent.lean#L12-L14).
These are the weighted bounds used by the later Galois descent argument; the trace/norm descent and final automorphism count remain separate published steps.

---

Previous · [Dimension growth in the residue field](ResidueDimension.md)

Next · [Generators of bounded degree](BoundedGenerators.md)
