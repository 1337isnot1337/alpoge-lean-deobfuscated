# Effective Subspace and the height of a hyperplane

The conclusion asks for a short equation through a given point $x$. The first step is to see whether a nonzero form in the list vanishes at $x$. If all selected values are nonzero, the proof uses their sizes to construct successive minima. A gap between consecutive minima determines a space containing $x$. Its minors then provide a short equation.

The [entry point](../EntryPoints/project-11/EffectiveSubspace.lean#L25-L42) identifies nine definitions and the final theorem by `rfl`. This guide follows the original Alpöge–Anonymous–Claude project 11 sources. The estimates below are statements and arguments from the text, without a new Lean build or independent verification of the imported results.

## Read the height definitions first

In `Statements.EffectiveSubspace 18–40, 61–68` take $d=[K:\mathbb Q]$, $r\ge2$ variables and a list of $R$ linear forms with coefficients in $K$. At every infinite place and every finite place in $T$, select $r$ linearly independent forms from the list. Call them $L_{v,i}$. Put $m_v=$ `w.mult` at an infinite place and $m_v=1$ at a finite place. For $x\ne0$, write

$$
\|x\|_v=\max_i |x_i|_v,\qquad
H_K(x)=\prod_v\|x\|_v^{m_v},\qquad h(x)=d^{-1}\log H_K(x).
$$

The Lean name `relativeLogHeight` denotes the **product** $H_K$. The logarithm and division occur in `affineHeight`. All finite places enter that product, even those outside $T$. Only the selected places enter the approximation inequality. The list height is $h_L=\max_j h(1,L_j)$, so the extra coordinate $1$ is present for forms.

Write $\ell(a)=\lfloor\log_2 a\rfloor$, $D=|\mathrm{discr}(K)|$ and $N_v$ for the absolute ideal norm at $v$. The explicit threshold is

$$
A=2^{[16(r+R+1)]^{3r+70}(d+1)^7(n+1)^6[\ell((d+1)(n+1))+1]^7}.
$$

`Statements.EffectiveSubspace 50–68` requires both

$$
\prod_{v\mid\infty\ \text{or}\ v\in T}\prod_{i=1}^r
\left(\frac{|L_{v,i}(x)|_v}{\|x\|_v}\right)^{m_v}
\le H_K(x)^{-r-1/(n+1)}
$$

and $h(x)>A(1+h_L+\log D+\sum_{v\in T}\log N_v)$. The conclusion is a nonzero $y\in K^r$ with

$$
y\cdot x=0,\qquad h(y)\le4^r(r+1)^2(1+h_L).
$$

The witness may depend on $x$. The height bound for $y$ involves only $r$ and $h_L$. The degree, discriminant, exceptional places and approximation exponent affect how large $x$ must be.

`P.M50883 16–35` rewrites the exponential in the published hypothesis as the power above and the logarithm of a product of norms as a finite sum. `P.M55144 5–8` and `P.M21481 84–86` give the comparison of the internal bound with $A$. In the internal argument, $n$ often denotes dimension and $t$ indexes the exponent. We retain the public notation here.

## Why a gap has to occur

**Normalize.** `P.M49589 16–46` handles a zero among the selected values by taking that form itself. Linear independence makes the row nonzero. Otherwise multiply each form by a positive integer to obtain integral coefficients, and rescale $x$ by $\mu\in K^\times$ to get an integral point $x'$. The proof tracks the cost of clearing denominators. Rescaling the point preserves its height and the normalized product (`P.M49589 65–105`).

**Use the point as a measuring stick.** For each infinite place take $b_{w,i}=\log|L'_{w,i}(x')|_w$. At the finite places in $T$ choose integer exponents $a_{v,i}$ from the values at $x'$. Consider integral $z$ satisfying the finite constraints $|L'_{v,i}(z)|_v\le N_v^{-a_{v,i}}$, and measure their size by

$$
B(z)=\max_{w\mid\infty,\,i} e^{-b_{w,i}} |L'_{w,i}(z)|_w.
$$

`P.M49589 106–115` shows that $x'$ is admissible with $B(x')=1$. In `P.M77914 29–46` the independent vectors $z_0,\ldots,z_{r-1}$ attain successive minima $\lambda_j=B(z_j)$ outside the span of the preceding vectors. Let $k_0$ be the least number of initial vectors spanning $x'$. Then $1\le k_0\le r$ and $\lambda_{k_0-1}\le1$, since $x'$ itself was eligible at that step (`P.M49589 158–177`).

**Suppose every later gap were small.** Put $\eta=h(x)/(n+1)$ and $\delta=\eta/r^2$. If $\log(\lambda_k/\lambda_{k-1})<\delta$ for every $k_0\le k<r$, summing from a minimum at most one gives

$$
\sum_j\log\lambda_j\le\frac{r(r-1)}{2}\delta\le\eta/2.
$$

This is the estimate in `P.M49589 288–315`. The comparison in `P.M30141 23–30` bounds the absolute value of

$$
d\sum_j\log\lambda_j+
\sum_{w\mid\infty}m_w\sum_i b_{w,i}-
\sum_{v\in T}\sum_i a_{v,i}\log N_v
$$

by a controlled error. The approximation inequality contributes $-rdh(x)-d\eta$ on taking logs. After restoring the local denominators, the $rdh(x)$ terms cancel. The upper bound on the sum of log minima leaves at least $d\eta/2$ to be absorbed by the errors. `P.M49589 316–391` shows that this would bound $h(x)$ by the very threshold it strictly exceeds.

## From a large gap to a short equation

Take a gap at $k\ge k_0$ and let $U$ be the span of the first $k$ vectors. It contains $x$ since $x'=\mu x$. Let $\omega$ be the vector of all $k$-row minors of a basis matrix of $U$, its Plücker coordinates. For a $k$-tuple $J$ of forms from the list, let $L_J$ denote their corresponding vector of minors.

The key condition `w833705` in `P.M77914 63–88` says that $U$ is nonzero and proper, and

$$
\{v:\ \forall J,\ L_J\cdot\omega=0\Rightarrow L_J\cdot v=0\}=K\omega.
$$

Thus the equations from the list that vanish on $\omega$ determine its line. To get this condition, the large-gap estimate in `P.M30141 79–91` is used at parameters giving $R^r h(\omega)\le\delta/2$. A separate error is strictly below $\delta/2$. `P.M49589 250–287` combines these with the gap and transfers the equations back from the scaled forms.

Two lemmas now remove the remaining dependence on $x$.

* `w070808` (`P.M25325 224–246` and `P.M25325 355–377`) bounds the height of the Plücker line by $4^r r(h_L+r)$. The coordinate count $\binom rk\le2^r$ enters near the start.
* `w919296` (`P.M63654 186–212`) obtains a nonzero normal vector $y$ to $U$. Each entry is zero or a signed minor. The resulting local suprema give $h(y)\le h(\omega)$.

`P.M16428 43–60` finishes with $r(h_L+r)\le(r+1)^2(1+h_L)$.

### Following the three steps in the source

**The gap gives the line condition.** Line 250 of `P.M49589` takes $k\ge k_0$ with $\delta\le\log(\lambda_k/\lambda_{k-1})$, writing $r^2(n+1)$ as $(r^2(n+1)-1)+1$. Lines 256–258 apply the large-gap bound with $s=r^2(n+1)-1$, $u=2R^r\,r^2(r+R+1)(n+1)-1$ and $h=h(x)$. Its threshold hypothesis is checked in lines 224–231. Here $\omega$ is the minor vector of the first $k$ minima $z_0,\dots,z_{k-1}$. The conclusion $h(\omega)\le(r+R+1)h(x)/(u+1)$ becomes (lines 261–268)

$$
R^r h(\omega)\le\frac{h(x)}{2r^2(n+1)}=\frac\delta2 .
$$

The scaled forms are $L'_j=m_jL_j$ with positive integers $m_j$. Their coefficient bound is $h_1=C_s(1+h_L)$ (lines 39–46). Lines 269–276 show that $C_7$ times the field error term at $h_1$ is below $\delta/2$. The sum is therefore below the gap, which is the hypothesis of `P.M30141 102–112`. Lines 277–278 obtain the line condition for $L'$ at $\omega$. Since $L'_J=\bigl(\prod_a m_{J(a)}\bigr)L_J$ with a nonzero factor, `w879615` (`P.M17469 34–43`) shows that the relation space is the same for $L$ and $L'$. `w907734` (`P.M17469 120–132`) passes from the minima to the basis of $U$ chosen in Lean. A change of basis $P$ multiplies the minor vector by $\det P\ne0$ (lines 53–76), and $1\le k<r$ makes $U$ nonzero and proper. Finally $x'$ lies in the span of the first $k_0\le k$ vectors and $x=\mu^{-1}x'$ (lines 284–287).

**Eliminating $x$.** From here on `w070808` (`P.M25325 224–377`) uses only the line condition. Put $k=\dim U$ and $N=\binom rk$. Line 234 records $N\le2^r$. Since the basis is independent, at least one minor is nonzero, so $\omega\ne0$. By rank–nullity, the rows $L_J$ with $L_J\cdot\omega=0$ span a space of dimension $N-1$ (`w895140`, lines 92–191). Choose $N-1$ independent rows of this kind and a unit vector $e_{j_0}$ outside their span. The resulting matrix $A$ is invertible, with row $i_0$ equal to $e_{j_0}$. Its Cramer vector $v$ satisfies $Av=\det(A)\,e_{i_0}$. Therefore $v$ is orthogonal to every relation row, and the line condition gives $v=c\,\omega$ with $c\ne0$. The coordinate $v_j$ is the determinant of $A$ with column $j$ replaced by $e_{i_0}$. In row $i\ne i_0$ the replacement entry is zero. Each remaining entry is a $k\times k$ minor, and `w069745` (lines 194–211) bounds it by

$$
|(L_J)_I|_w\le c_w\prod_{a=1}^k\|(1,L_{J(a)})\|_w,\qquad c_w=k!\ \text{for}\ w\mid\infty,\quad c_w=1\ \text{otherwise}.
$$

Entries of row $i_0$ are $0$ or $1$. Expanding the $N\times N$ determinant costs another $N!$ at infinite places. A comparison of local suprema (lines 40–75) then bounds $H_K(v)$ (lines 320–331). Each of the $Nk$ factors has height at most $h_L$, and the filler factors in row $i_0$ have height $0$. Lines 333–377 give

$$
h(\omega)=h(v)\le\log\bigl(N!\,(k!)^N\bigr)+Nk\,h_L .
$$

`w778729` (`P.M36955 107–148`) uses $\log N!\le N\log N\le Nr$, which comes from $N\le2^r$, and $\log k!+kh_L\le r^2+rh_L$. Together with $1+r+h_L\le2^r(h_L+r)$ these give

$$
\log\bigl(N!\,(k!)^N\bigr)+Nk\,h_L\le Nr(1+r+h_L)\le4^r\,r\,(h_L+r).
$$

**A normal vector from signed minors.** Let $u_1,\dots,u_k$ be the chosen basis of $U$, with $k<r$. `w054260` (`P.M63654 96–184`) finds a $k$-set $I$ of coordinates with nonzero minor (lines 57–94) and picks $j\notin I$. Order $I\cup\{j\}$ as $e_0<\dots<e_k$ and set

$$
y_{e_i}=(-1)^i\det\bigl(u_b(e_{i'})\bigr)_{i'\ne i,\ 1\le b\le k},\qquad y_m=0\ \ (m\notin I\cup\{j\}).
$$

For each $b_0$, $y\cdot u_{b_0}$ is the expansion along the first column of the $(k+1)\times(k+1)$ matrix with columns $u_{b_0},u_1,\dots,u_k$ restricted to the rows $e_0,\dots,e_k$. Two columns agree, so $y\cdot u_{b_0}=0$ (lines 152–168). At $j$ the entry is $\pm$ the nonzero minor on $I$ (lines 138–151). Every coordinate is $0$ or $\pm\omega_J$ for some $k$-set $J$ (lines 173–184). `w919296` (lines 186–212) extends orthogonality to $U$ by linearity. The supremum comparison $\|y\|_v\le\|\omega\|_v$ holds at every place, and the local comparison in lines 32–44 turns it into $H_K(y)\le H_K(\omega)$. Hence

$$
y\cdot x=0,\qquad h(y)\le h(\omega)\le4^r\,r\,(h_L+r).
$$

**Closing the arithmetic.** If the first branch supplies a nonzero form $L_j$ vanishing at $x$, lines 44–48 of `P.M16428` take $y=L_j$. Otherwise lines 49–60 chain the two lemmas and use $r(h_L+r)\le(r+1)^2(1+h_L)$ for $h_L\ge0$ (lines 53–54). The result is the constant $4^r(r+1)^2$ defined on line 30.

See the reading [gap step](../Edition/P/ExplicitBounds/S/ScaledFormSubspaceBoundAssembly.lean#L269-L310), [Cramer matrix](../Edition/P/ExplicitBounds/S/SubspaceHeightFromCramerMinors.lean#L97-L196) and [height bound](../Edition/P/ExplicitBounds/S/SubspaceHeightFromCramerMinors.lean#L229-L382), [factorial estimate](../Edition/P/ExplicitBounds/R/RigidSubspaceHeightBound.lean#L113-L154), [signed-minor normal](../Edition/P/ExplicitBounds/S/SmallHeightSubspaceAnnihilator.lean#L101-L217) and [final assembly](../Edition/P/ExplicitBounds/S/SubspaceTheoremFinalAssembly.lean#L49-L66).

## Where the Witt polynomials enter

The step bounding $h(\omega)$ **relative to the gap** uses substantial arithmetic. A useful point of entry is `P.M51821 20–35`. Under local bounds on $N-1$ independent integral vectors and a strict quantitative saving in their total log sizes, this intermediate theorem bounds the height of an annihilating vector by $J/(u+1)$. `P.M21481 30–62` builds the input using the following two results assembled in `P.M50883 12–14`.

See the line-anchored passage translation at the end of this guide for the entry-point statement read hypothesis by hypothesis.

1. **Produce a nonzero polynomial by counting.** For an exponent block $\alpha$, put $w(\alpha)=\sum_{j=0}^m p^j\alpha_j$. `P.M17711 44–77` factors the sum of $\exp(-cw(\alpha)/(\theta p^m))$ into geometric series. `P.M56745 334–464` uses the estimate to find a total weight $S$ for which the number of arrays of weight $S$ exceeds $q$ times the sum of the counts with an undersized block (`P.M42929 10–36`). Each of $q$ substitutions imposes linear conditions killing those unwanted coefficients. The strict count gives a nonzero kernel vector in `P.M44981 143–166`. Its polynomial is nonzero and satisfies the weight restrictions (`P.M44981 177–204`).
2. **Extract a common factor.** For a Witt vector $u$, write $a=[u_0]$ for its Teichmüller representative. The difference $u-a$ has zeroth coordinate zero, so $(u-a)^{m+1}$ vanishes after truncation to length $m+1$. In the binomial expansion of $u^s$, $s\ge m$, each surviving term has a factor $a^{s-m}$ (`P.M23324 30–48`). `P.M51462 224–282` uses this in a polynomial substitution. The conclusion in `P.M42929 38–49` extracts a common product of powers while keeping the remaining polynomial's weight at most $(s+1)\gamma$.

There is a concrete overlap with [Effective Roth](EffectiveRoth.md). `P.M21481 56–62` and `P.M00090 101–107` invoke the same uniform prime-selection theorem from `P.M51623 32–33`. The [uniform selection translation](../Integration/UniformSelection.lean#L44-L51) displays the two inputs. The two applications use different index sets and lead to different height inequalities.

## Unpacking the elimination and Witt-witness assembly behind $w155753$

The passage translation at the end of this guide reads the statement $w155753$ hypothesis by hypothesis.
It does not follow the two assemblies that prove an instance of it.
There are two different threshold functions and two different Witt assemblies, and conflating them loses the actual quantifiers.
This section traces both, in dependency order: first the counting polynomial and the common-factor extraction, then the binary elimination certificate, then the two certificate frameworks, and finally the prime-selection step that turns null membership into the height bound.

### The two instances of $w155753$

The first instance is in [P.M12257 60–65](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M12257.lean#L60-L65), reading [orthogonalHeightConstant and transferredHeightConstant](../Edition/P/ExplicitBounds/C/ComputableSubspaceConstantsAssembly.lean#L66-L70):

$$w401943=w761581\bigl(w135238\,(w893043\,w658245\,w693281.w713114)\;w854341\bigr),\qquad w772914=w298913\,w401943.$$

In reading names, $w401943$ is `importedKappa30 (productBound (importedKappa31 selectionBound transferBound) importedKappa28)`, and $w772914$ is its image under the finite-place transfer (`normalHeightTransferConstant`).
The second instance is in [P.M21481 37–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L37-L38):

$$w679185=w604560\Bigl(w761581\ \lambda N\,q\,d\,t\,u,\;\bigl(2^{w701091\,N q d t u}+1\bigr)\bigl(w854341\,N q d t u+1\bigr)\Bigr).$$

Here $w604560$ is `adjustedHeightThreshold`.
The two instances therefore differ in the inner function fed to $w761581$ (`importedKappa30`): a product bound built from the selection bound and the integral transfer bound in `P.M12257`, against the explicit product $(2^{w701091}+1)(w854341+1)$ in `P.M21481`.
Neither assembly proves the other's instance.
`P.M12257` proves $w155753\,w772914$ outright at [P.M12257 101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M12257.lean#L101).
`P.M21481` proves $w155753\,w679185$ conditionally on an auxiliary null-membership hypothesis at [P.M21481 40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21481.lean#L40), and then discharges that hypothesis from the counting and factorization inputs.
The rest of this section traces the shared counting, extraction, elimination and closure inputs first, then the `P.M12257` route, and finally the `P.M21481` route, where the prime-selection argument appears in unpacked form inside the hole of $w083402$.

### The counting polynomial: $w340040\to w849243\to w722405$

All of the counting statements are defined in one place, [P.M42929 10–59](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M42929.lean#L10-L59), reading [WittWeightCountingAndFactorization](../Edition/P/ExplicitBounds/W/WittWeightCountingAndFactorization.lean#L15-L64).
For an exponent block $\alpha:\mathrm{Fin}(m+1)\to\mathbb N$ the weight is

$$w355209\ p\ \alpha=\sum_{j=0}^{m}p^{j}\alpha_j,\qquad w424600\ p\ m\ \theta\ c=\sum_{\alpha}\exp\!\Bigl(-\frac{c\,w355209\,p\,\alpha}{\theta p^{m}}\Bigr)\quad\text{in }\mathbb R_{\ge0}\cup\{\infty\}.$$

The partition-sum estimate $w340040$ asks, for $2\le p$ and $0<\theta$, $0<c$, that the sum at $c=1$ be finite and nonzero and that

$$w424600\ p\ m\ \theta\ c\le \frac{\exp(2c/\theta)}{c^{\,m+1}}\;w424600\ p\ m\ \theta\ 1.$$

The counting conclusion $w849243$ is the statement actually consumed downstream.
For parameters with $2\le p$, $1\le N$, $8(q+1)N\le2^{b}$, $16\le X$, $m+1=X^{2}(2b)$ and $8N\le\theta$ (the last inequality read in $\mathbb R$), it produces a single total weight $S$ with

$$(S:\mathbb R)\le N(m+1)\Bigl(1+\frac2X\Bigr)\theta p^{m}$$

and the strict slice inequality

$$q\sum_{i}\#\{a:\textstyle\sum_k w355209\,p\,(a_k)=S,\;w355209\,p\,(a_i)<(m+1)(1-\tfrac1X)\theta p^{m}\}\;<\;\#\{a:\textstyle\sum_k w355209\,p\,(a_k)=S\}.$$

Note the direction and the quantifiers: $S$ is existential, the right side counts all $N$-tuples of blocks of total weight $S$, the left side counts, for each coordinate $i$, those tuples whose $i$-th block is *undersized* by the factor $1-1/X$.
The factor $q$ is the number of matrix substitutions that will later be imposed as linear conditions.

The estimate $w340040$ is proved by $w518264$ in [P.M17711 44–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M17711.lean#L44-L101), reading [tuple_exp_sum_comparison](../Edition/P/ExplicitBounds/W/WittWeightExponentialSumComparison.lean#L49-L107).
With $y_j=p^{j}/(\theta p^{m})$ the exponential of a sum factors as a product over coordinates, the sum over $\alpha$ factors via `w560068` (`tsum_prod_eq_prod_tsum2`, lines 67–77) and evaluates by the geometric-series identity (`ENNReal.tsum_geometric`, line 75) into $\prod_j(1-e^{-dy_j})^{-1}$, and $\sum_j c\,y_j\le2c/\theta$ (lines 79–87, the geometric sum $\sum_{j\le m}p^{j}\le2p^{m}$) gives the factor $\exp(2c/\theta)$ after rescaling each factor by $e^{cy_j}/c$.
Finiteness and nonvanishing at $c=1$ are the two other clauses, obtained from positivity of the same product.

The slice inequality $w849243$ is proved by $w148056$ in [P.M56745 334–464](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M56745.lean#L334-L464), reading [tuple_counting_of_exp_sum_bound](../Edition/P/ExplicitBounds/W/WeightedTupleCountingByExponentialTails.lean#L339-L469).
The proof assumes the negation, so every $S\le V:=\lfloor U\rfloor$ with

$$U=N(m+1)\Bigl(1+\frac2X\Bigr)\theta p^{m},\qquad L=(m+1)\Bigl(1-\frac1X\Bigr)\theta p^{m},$$

fails the strict inequality, and splits the total partition sum $w424600\,p\,m\,\theta\,1^{N}$ into the part with total weight at most $V$ and the tail.
The undersized part is bounded, coordinate by coordinate, by applying $w340040$ at $c=1+1/X$; the tail is bounded by applying it at $c=1-1/X$ after extracting the factor $e^{-U/(X\theta p^{m})}$.
The hypothesis $m+1=X^{2}(2b)$ is used exactly to evaluate $((m+1)/X^{2})=2b$, which bounds the undersized factor (the product of the two explicit $K$ and $R$ terms in the proof) by $2/2^{b}$ (lines 424–426), and together with $8(q+1)N\le2^{b}$ and $3\le b$ (derived at lines 354–358) this makes the undersized contribution at most $1/4$ of the total and the tail contribution at most $1/4$ (lines 433–449).
Their sum is $<1$ times $w424600\,p\,m\,\theta\,1^{N}$, which is nonzero and finite, contradicting the split (the closing computation at lines 450–464).
So the strict inequality is not an averaging heuristic: the constants $8(q+1)N\le2^{b}$, $16\le X$ and $8N\le\theta$ are exactly what make the two error terms each at most a quarter.

From a slice $S$, the polynomial $w722405$ is obtained by $w142011$ in [P.M44981 117–204](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M44981.lean#L117-L204), reading [aux_poly_of_tuple_counting](../Edition/P/ExplicitBounds/H/HomogeneousWittActionAndTupleCounting.lean#L123-L212).
One fixes finite index sets for the weight-$S$ monomials and for the undersized monomials in each coordinate, and the strict slice inequality becomes $q\sum_i(\text{undersized}_i)<(\text{total})$ at line 143.
The coefficient map $L$ sends a coefficient vector $c$ to the coefficients of the substituted polynomials $ev(\text{matrix}_f)(\Phi c)$ at undersized monomials, for all $f\in\mathrm{Fin}\,q$ and $i\in\mathrm{Fin}\,N$ (lines 151–156); its codomain has finrank $q\sum_i(\text{undersized}_i)$ and its domain finrank the total count, so the kernel is nonzero by rank (lines 157–166).
A nonzero kernel vector $c$ gives $P_0=\Phi c\ne0$ whose support lies in the weight-$S$ set (lines 177–188), hence $P_0$ is weighted homogeneous of weight $S$, i.e. exact weight $\gamma=S/p^{m}$, and $(S:\mathbb R)\le N(m+1)(1+2/X)\theta p^{m}$ divided by $p^{m}$ is the stated bound $\gamma\le N(m+1)(1+2/X)\theta$ at line 189.
That every substituted polynomial has no undersized monomial is the kernel condition evaluated at $(f,i)$ (lines 194–204): a monomial of $ev(\cdot)(P_0)$ outside the weight-at-least submodule would have $i$-th slot degree below $(m+1)(1-1/X)\theta$, would be one of the indices of $L$, and its coefficient would be $0$ because $c\in\ker L$; hence it is not in the support.
The output is precisely $w722405$ (`ExactWeightPolynomialExistence`): for every prime $p$, every field $K$ of characteristic $p$, every family of $q$ matrices over Witt vectors, and parameters satisfying the same four inequalities as above, there is a nonzero $P_0$ of exact weight $\gamma$ as displayed with all $q$ substitutions having the prescribed weight at least $(m+1)(1-1/X)\theta$ in each single coordinate.

### The common-factor extraction: $w551268\to w185718$

The second counting input is the factorization $w185718$ (`WittSubstitutionFactorization`), defined at [P.M42929 38–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M42929.lean#L38-L49).
Given $m\le r$, Witt variables indexed by $u:\mathrm{Fin}\,N\to\iota$, a coordinate family $W$ whose $l$-th coefficient has weight at most $p^{l+1}/p^{m+1}$ for $l<m+1$, and a polynomial $Q$ of weight at most $\gamma$ in which every monomial has $k$-th slot degree at least $p^{m}c$ in the weighted sense, it produces $Q'$ of weight at most $(r+1)\gamma$ with

$$ev\Bigl(k\mapsto (\text{Witt variable }u_k)^{r}\cdot W_k\Bigr)(Q)=\Bigl(\prod_k \mathrm{Fr}_p X(u_k)\Bigr)^{(r-m)c}\cdot Q'.$$

The extracted factor is a pure power of the Frobenius lifts of the variables $X(u_k)$; everything else is absorbed into $Q'$, at the cost of the factor $r+1$ in the weight bound.
The hypothesis that makes this possible is the truncated power identity $w551268$ at [P.M42929 51–55](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M42929.lean#L51-L55): for every prime $p$, every commutative $S$ of characteristic $p$, $m\le r$ and every Witt vector $u$,

$$\forall j\le m,\qquad (u^{r}).\mathrm{coeff}\,j=\bigl([u_0]^{\,r-m}\cdot w988884\,p\,r\,m\,u\bigr).\mathrm{coeff}\,j,$$

where $[u_0]$ is the Teichmüller representative (`WittVector.teichmuller p (u.coeff 0)`) and $w988884$ (`truncatedBinomialPower`) is $\sum_{i\le m}\binom ri [u_0]^{m-i}(u-[u_0])^{i}$.

This identity is proved in two steps.
The algebraic step is $w583903$ in [P.M23324 8–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M23324.lean#L8-L28): in any commutative ring, if $V^{m+1}=0$ and $m\le r$, then

$$(T+V)^{r}=T^{\,r-m}\sum_{i=0}^{m}\binom ri T^{\,m-i}V^{i},$$

because in the full binomial expansion every term with $V$-degree at least $m+1$ vanishes and every surviving term has $T$-degree at least $r-m$ (lines 15–28).
The Witt step $w900008$ at [P.M23324 30–48](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M23324.lean#L30-L48) applies this with $T=[u_0]$ and $V=u-[u_0]$: $V$ has zeroth coefficient $0$, so $V^{m+1}$ vanishes after truncation to length $m+1$ (lines 32–37), the identity holds after truncation (lines 38–45), and equality of the $j$-th truncated coefficients for $j\le m$ is the conclusion (lines 46–48).
Read in the reading edition this is [add_pow_of_nilpotent and witt_power_teichmuller_expansion](../Edition/P/ExplicitBounds/N/NilpotentBinomialWittPowerExpansion.lean#L13-L53).

The polynomials step is $w899092$ in [P.M51462 224–283](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51462.lean#L224-L283), reading [polynomial_split_of_witt_expansion](../Edition/P/ExplicitBounds/W/WittPowerFactorExtractionAndWeights.lean#L230-L288).
Its witness $Q'$ is the sum over $a\in\mathrm{supp}\,Q$ of $Q_a\bigl(\prod_k ((\text{Witt variable }u_k).\mathrm{coeff}\,0)^{(r-m)(a_k-p^{m}c)}\bigr)\cdot ev(\text{truncated remainders})(\text{monomial }a)$ (lines 234–237 in the original), where $a_k$ is the $k$-th slot degree of the monomial $a$.
Two estimates make this work.
First, the private lemma $w387387$ at [P.M51462 208–221](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51462.lean#L208-L221) shows that $a\in\mathrm{supp}\,Q$ forces $p^{m}c\le a_k$ for every $k$, by reading the weight-at-least condition at the single coordinate $k$ and cancelling one factor of $p$; this is what makes every exponent $(r-m)(a_k-p^{m}c)$ a genuine natural number.
Second, the weight of the $a$-th summand is at most $(r-m)\cdot(\text{weight of }a)$ from the extracted Teichmüller factors plus the weight of $a$ itself from the remainder factors, and $\text{weight of }a\le\gamma$ gives $(r+1)\gamma$ (original lines 247–266).
The factorization itself is checked monomial by monomial (lines 267–283): the identity $w551268$ evaluated at the variable $u_k$ turns $(\text{variable})^{r}$ into $((\text{variable }u_k).\mathrm{coeff}\,0)^{r-m}$ times a truncated remainder in each slot, the lower bound $p^{m}c\le a_k$ lets one split $a_k=(a_k-p^{m}c)+p^{m}c$ inside the subtracted exponent, and $\mathrm{Fr}_p X(u_k)=((\text{variable }u_k).\mathrm{coeff}\,0)^{p^{m}}$ converts the common part into the displayed Frobenius factor.
No other monomials are created, because evaluation is applied to the monomials of $Q$ and $Q'$ is defined as the corresponding sum.

To inspect the gap argument in part 10 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), follow the [inventory instructions](../CONTRIBUTING.md#trace-the-mathematics) and run

```sh
python3 scripts/inventory.py --read . project-11 P.M49589 | cat -n | sed -n '250,315p'
```

## Line-anchored passage translation: the gap-relative entry point

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-11, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-11 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

Fix a function `w939421` of five natural arguments. The proposition
`w155753 w939421` at `P.M51821:20–35` asks whether the function gives a
sufficient threshold for a height bound. It leaves the choice of function
to the application. Compare the [teaching definition](../EffectiveSubspace/Basic.lean#L171-L186)
with the [specific bound used in the proof](../EffectiveSubspace/Assembly.lean#L263-L268).

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w155753` | `P.M51821:20–35` | `def w155753 (w939421 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N q d t u : ℕ), 2 ≤ N → ∀ (F) [NumberField F], finrank ℚ F = d → ∀ (B : Fin q → Matrix ...), (∀ f, (B f).det ≠ 0) → ... → ∀ ξ ≠ 0, (∀ b, ξ ⬝ᵥ ... = 0) → v818239 ξ ≤ J / ((u : ℝ) + 1)` | the intermediate orthogonal-height statement, parametric in the bound function: reading name `OrthogonalHeightBoundWith` |
| `w715702` | `P.M51821:11–12` | `def w715702 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) : ℝ := max 1 (⨆ f, ⨆ i, ⨆ j, house ((B f i j : 𝓞 F) : F))` | house maximum of a matrix family, at least `1`: reading name `matrixFamilyHouse` |
| `w577833` | `P.M51821:13–15` | `def w577833 (B) (f) (i) (x) : F := ∑ j, ((B f i j : 𝓞 F) : F) * x j` | one row of matrix `B f` applied to a vector `x`: reading name `blockMatrixRow` |
| `w386711` | `P.M51821:17–18` | `def w386711 (T) (B) : ℝ := 1 + Real.log \|(discr F : ℝ)\| + Real.log (w285502 T) + Real.log (w715702 B)` | log-size budget of the field, the place set `T`, and the matrices: reading name `matrixLogBound` |
| `v818239` | `Edition/P/Roth/O/OrthogonalVectorHeightSpecifications.lean:40` | `absoluteLogProjectiveHeight ξ ≤ J / ((u : ℝ) + 1)` | absolute logarithmic projective height of the annihilating vector |

### The statement read in order (`P.M51821:20–35`)

Fix `N ≥ 2`, a number field `F` of degree `d = finrank ℚ F`, parameters
`q, t, u`, and for each place a choice of matrix index
(`w254510` at infinite places, `w461042` at finite places). The data are a
family of `q` matrices `B f` over `𝓞 F`, all nonsingular, and `N − 1` integral
vectors `y b` which are linearly independent over `F` when read in `F`. Fix
weights `c w i ≤ 1` at infinite places, exponents `a v i` at finite places in
`T`, and a scale `J`. The hypotheses are, in source order:

1. **Infinite-place bounds.** For every infinite place `w`, row `i`, and vector
   `b`: the `w`-absolute value of row `i` of the selected matrix `B (w254510 w)`
   applied to `y b` is at most `Real.exp (c w i * J)`. Each row of each `y b` is
   controlled at its own weight `c w i ≤ 1`.
2. **Finite-place bounds.** For every `v ∈ T`, row `i`, and vector `b`: row `i` of
   `B (w461042 v)` applied to `y b`, measured at `v`, is at most the inverse of `absNorm v ^ a v i`. So at the
   finitely many places in `T` the row values are small in the `v`-adic sense,
   with prescribed exponents.
3. **The saving.** The weighted total
   `(∑ w, ∑ i, (w.mult : ℝ) * c w i) * J − ∑ v ∈ T, ∑ i, (a v i) * log(absNorm v)`
   is at most `−(d * J / (t + 1))`. Equivalently, the finite-place sum must
   exceed or equal the weighted infinite-place sum times `J` plus
   `d * J / (t + 1)`. This is a positive margin when `J > 0`.
4. **The size hypothesis.** `(w939421 N q d t u : ℝ) * w386711 T B ≤ J`. The
   scale `J` dominates the bound function times the log-size budget of item
   `w386711`. The bound function is the only unspecified constant of the
   statement. Any proof of this shape must name it.

Every nonzero `ξ : Fin N → F` with `ξ ⬝ᵥ y b = 0` for every `b` satisfies
`v818239 ξ ≤ J / (u + 1)`. The independent vectors span a hyperplane, so
their annihilator is a line. Choosing a different nonzero normal rescales
`ξ` and preserves its projective height.

For fixed positive `J`, increasing `u` sharpens the conclusion. It also
changes the argument of the threshold in hypothesis 4. The definition
imposes no monotonicity condition on `w939421`.

### Upstream results used here

The [assembly](../EffectiveSubspace/Assembly.lean#L263-L268) uses elimination
and uniform selection to supply the required bound. The
[shared selection proof](../Notes/SharedSelection/Check.lean#L76-L77)
then proves the published statement. Here are the other inputs to follow.

- The two input constructions of the guide body: the counting polynomial
  (`P.M17711`, `P.M56745`, `P.M42929`, `P.M44981`) and the common-factor
  extraction (`P.M23324`, `P.M51462`, `P.M42929`), assembled as `w399254` at
  `P.M50883:12–14`. Already traced in the guide above.
- The quantities `house`, `w285502 T` (the norm product over `T`, reading name
  `placesNormProduct` at
  `Edition/P/Roth/O/OrthogonalVectorHeightSpecifications.lean:23`), and
  `v818239` (`absoluteLogProjectiveHeight`). Used at their types only.
<!-- passage-translation:end -->
