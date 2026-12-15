# Uniform Bombieri–Lang, one cover and three consequences

The key object is a cover of the points by irreducible sets that admit no nontrivial general-type quotient in the sense below. Once you know this cover, you can multiply equations to prove non-density or show that each piece contains at most one point. The two deductions need different hypotheses.

The [project-04 reading edition](../EntryPoints/project-04/UniformBombieriLang.lean#L37-L59) follows `Statements.UniformBombieriLangProved 4–22`. Eleven definition comparisons are reflexive. The final `w823025.w765667` uses a second reflexive equality with a conjunction of three theorem types. In `P.M99965 4–6` the three proofs are projections of `v566686` in `P.M84170 6–7`. This is a source walkthrough of the Alpöge–Anonymous–Claude release. The checks here concern file hashes and locations. They do not independently verify the mathematical inputs or rebuild Lean.

## What is uniform?

Read `Statements.UniformBombieriLang 66–74, 86–100`. Fix an algebraically closed field $k$ of characteristic zero and $N\le\sigma$. Choose a set $t\subseteq k$ algebraically independent over $\mathbb Q$ and put $\Omega=\mathbb Q(t)$. Take an intermediate field $K$ between $\Omega$ and $k$ with module rank at most $\sigma$ over $\Omega$. There is no finite size requirement on $t$.

The affine set $X\subseteq k^N$ is the common zero set of a family of polynomials over $k$ of total degrees at most $\sigma$. The family need not be finite. No coefficient height or field discriminant occurs in the final bound. Write $X(K)$ for the points of $X$ with every coordinate in $K$, even if the chosen equations have coefficients outside $K$. Every clause uses the same bound

$$
B=\operatorname{ack}(23,\sigma+1).
$$

- **Uniform.** If `Dominates e X` holds for some $e$, there is a polynomial over $k$ of degree at most $B$ vanishing on $X(K)$ and nonzero at some point of $X$. The witness $e$ may be arbitrarily large.
- **Lang.** Without the dominance assumption, $X(K)$ is covered by at most $B$ irreducible closed subsets $Z$ of $X$. Each is cut out in the ambient space in degree at most $B$, and none satisfies `Dominates e Z` for any $e$. The cover need only contain $X(K)$.
- **Count.** Suppose for every extension $L/k$ and every $\xi\in L^N$ satisfying every polynomial equation over $k$ that holds throughout $X$, the field $k(\xi)$ is of general type over $k$. Then $|X(K)|\le B$.

There is a crucial difference between the generic points in the first clause and the tuples in the third. For `Dominates e X`, the polynomials vanishing at $\xi$ must be **exactly** those vanishing on $X$. There must be $e$ numerators $a_i$ and one denominator $b$, all of degrees at most $e$, for which $W=k(a_i(\xi)/b(\xi):i<e)$ is of general type and strictly larger than the bottom intermediate field. This last test also rules out $b(\xi)=0$, since Lean's division by zero would give only zeros. For `Count` the implication goes one way. It applies to the generic point of every irreducible piece contained in $X$.

The definitions in `Statements.UniformBombieriLang 19–23, 42–48` explain the geometric language. Irreducibility requires relative closedness, nonemptiness and the test that a product vanishing everywhere forces one factor to vanish everywhere. General type requires a finitely generated field extension with a transcendence basis $z_i$, derivations $D_i$ satisfying $D_i(z_j)=\delta_{ij}$, an integer $m>0$ and $g\ne0$. Each of $g,gz_i$ must be regular in the following sense. In every discrete valuation ring $O$ of the field containing the base, the element must be expressible as $a\det(D_i(u_j))^m$ for $a,u_j\in O$.

## The height alternative: from regular ratios to bounded specializations

This step is [P.M29257 8–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M29257.lean#L8-L53), with reading module [ExceptionalOrBoundedSpecialization](../Edition/P/UniformPoints/E/ExceptionalOrBoundedSpecialization.lean). The first theorem (`w338592`) uses a monotone function $G$ and the projective level estimate of P.M93700. Its inputs include a tuple $x$ of length $M\le g$ generating a general-type field $K/\mathbb Q$, a selected transcendence basis $x\circ T$ of length $n$, and a size-$g$ algebraic relation for every coordinate. Here “size” is the original integer-polynomial bound: total degree at most $g$ and sum of absolute coefficients at most $2^g$, not a height bound on $x$. The specialized tuple $y$ lies in a number field $F$ with degree and absolute discriminant at most $g$. The kernel inclusion $I(x)\subseteq I(y)$ is one-way: $y$ may satisfy additional equations.

**Regular ratios and the projective site (lines 13–27).** The map $T$ is injective because $x\circ T$ is algebraically independent, so $n\le M\le g$. The hypothesis $2^{2^{g+12}}\le m$ therefore gives $2^{2^{n+12}}\le m$ and $m>0$. The call to `exists_regular_independent_ratios` (P.M68881, original `w229921`) gives derivations $D_i$ dual to the chosen transcendence basis, and nonzero regular elements $f_0,\ldots,f_n$ whose ratios $f_i/f_0$ for $1\le i\le n$ are algebraically independent. The next call (original `w257994`) packages these derivations as a basis of the derivation space, with the same values $D_i$.

The site has projective coordinates $(1,x_0,\ldots,x_{M-1})$; the selected indices are shifted by one. This preserves field generation and the chosen transcendence basis. Put $q=m+g+1$. The original coordinates have algebraic relations of size at most $g\le q$, and the added coordinate $1$ has the relation $X_{\mathrm{none}}-1$ of size one. Thus the entire site satisfies the size-$q$ predicate. In particular, the proof does not suppose that $x$ has bounded arithmetic height.

**The local condition (lines 28–36).** For each valuation appearing in the projective estimate, the proof obtains the discrete-valuation condition from the supplied adapted-basis input, using the residue tuple of length $n-1$ and finite generation of $K$. The auxiliary regularity lemma `exists_unit_coords_regular_quotient` (P.M68881, original `w674872`) then supplies coordinates $u_j$ of valuation one and

$$
J_D(u)=\det\bigl(D_i(u_j)/u_j\bigr)\ne0,
\qquad f_i/J_D(u)^m\in O.
$$

Here $O$ is the valuation subring, with multiplicative valuation. In that lemma, the original regular expression is $f_i=a\det(D_i(v_j))^m$ with $a,v_j\in O$. A coordinate of valuation strictly less than one is replaced by $1+v_j$; a unit coordinate is unchanged. Derivatives remain unchanged, and all resulting coordinates have valuation one. Hence replacing ordinary by logarithmic derivatives does not change the determinant's valuation. Nonvanishing follows from $f_i\ne0$ and $m>0$; the quotient has the valuation of $a$ and belongs to $O$. Back in P.M29257 the determinant of the site's matrix equals $J_D(u)$ by transpose invariance of the determinant and equality of the two derivation families. With the constant form $1$ and exponent zero, this is precisely the local domination condition used by the projective estimate.

**Specialization and elimination of the counting term (lines 37–45).** Apply the projective level estimate with size parameter $q$, one form $B_0=1$, exponent $e_0=0$, and specialized coordinates $(1,y)$. The nonzero-form condition holds because the constant form evaluates to one. The source proves the counting term is zero: for each place the indexing proposition would give a witness for the constant equation, and its condition at index zero is impossible. The finite sum over that empty proposition vanishes.

For an integer polynomial in the extended coordinates, substitute $1$ for its first variable to obtain a polynomial over $\mathbb Q$ in the remaining coordinates. The evaluation identity of P.M68881 (original `w754557`) identifies its evaluation with evaluation of the extended polynomial. The kernel inclusion $I(x)\subseteq I(y)$ then transfers any vanishing relation on $(1,x)$ to $(1,y)$. This proves the specialization condition without requiring equality of the kernels.

**The two branches (lines 46–53).** The exceptional branch yields an integer polynomial relation on $y\circ T$ with size parameter $G(q)$. By monotonicity of $G$ and $g+1\ge1$, this is at most the final parameter $G(q+g)(g+1)$. The nonexceptional branch, after removing the counting term, gives the projective height bound

$$
h(1,y)\le G(q+[F:\mathbb Q])\bigl(1+\log|\operatorname{disc}(F)|\bigr).
$$

Each coordinate height $h(y_i)$ is bounded by $h(1,y)$ using the projection to $(y_i,1)$. Since $[F:\mathbb Q]\le g$, $|\operatorname{disc}(F)|\le g$ and $\log r\le r$ for $r\ge0$ in the source's real-log convention, the result is

$$
h(y_i)\le G(m+(g+1)+g)(g+1).
$$

The second theorem (original `w864067`, lines 51–53) takes $m=2^{2^{g+12}}$ and $G(v)=\operatorname{ack}(19,v+5)$, the precise function in the recursive projective level estimate. The resulting alternative uses

$$
C(g)=\operatorname{ack}\bigl(19,2^{2^{g+12}}+(g+1)+g+5\bigr)(g+1).
$$

The final `bound` lemma of P.M68881 proves $C(g)\le\operatorname{ackIterate}(19,100,g)$ by the indexed `Control` arithmetic. This is the growth requirement of `ExceptionalOrBoundedHeight` (P.M16746 26–28). The inputs for regular ratio generation, adapted valuation bases and the recursive projective estimate are earlier parts of the published proof; they are explicit inputs at this intermediate step, not new hypotheses of Uniform Bombieri–Lang.

## Where the cover comes from

1. **Obtain a height alternative.** In `P.M29257 8–16, 28–53` the proof uses the generation of the field by ratios of regular forms for $m\ge 2^{2^{n+12}}$ (`P.M45545 17`) and the height input with $G(g)=\operatorname{ack}(19,g+5)$ (`P.M93700 35`). It puts a leading $1$ in front of the specialized tuple and shows the counting term for the constant equation vanishes. In `P.M16746 26–28` a tuple generating a general-type field over $\mathbb Q$ comes with bounded algebraic descriptions relative to selected basis coordinates. A specialization respecting its relations in a number field of degree and absolute discriminant at most $g$ either has a bounded relation on those coordinates or has every coordinate of bounded logarithmic height. The chosen bound is $G(2^{2^{g+12}}+(g+1)+g)(g+1)$.
2. **Vary the equations.** The intermediate results in `P.M16746 54–63` use several points in the same fibre. First the coefficients and a generic array of points together generate a field containing a nontrivial general-type subfield. Then a polynomial in the coefficients and the array vanishes on rational specializations satisfying the parameter relations, yet stays nonzero on at least one array in the given fibre. In `P.M65767 22–48, 52–63` the proof reduces a family of equations to finitely many, treats coefficients as additional variables and applies this machinery to obtain a cut for equations over $\Omega$. The composition of inputs is visible in `P.M93940 20–30`.
3. **Cut repeatedly.** In `P.M24442 43–101, 120–131` the induction requires $N<\operatorname{ht}(I_Z)+n$ on each irreducible piece. Split into components. Keep a component with no dominance witness. Otherwise intersect it with the new equation, preserving all relevant points. This is a proper cut because the equation is nonzero somewhere on the component. Every resulting irreducible piece has a strictly larger prime vanishing ideal, so the height increases by at least one and the recursion can use $n-1$. The call starts at $s+1$ for ambient dimension at most $s$.
4. **Recover the finite extension.** In `P.M93769 111–120` a linear map from $k^{N\sigma}$ to $k^N$ lets each $K$-coordinate tuple lift to an $\Omega$-coordinate tuple. Cover the inverse image and take the Zariski closures of the linear images. The proof transports any hypothetical dominance witness on such a closure back to the corresponding piece. The separate bound on the equations of these closures appears in `P.M16746 64–66`. Finally `P.M87477 7–20` obtains a cover with at most $a$ pieces of degree bound $b$ and $ab+a+b\le B$.

### How the lift and the closure work

Choose an $\Omega$-basis $b_1,\ldots,b_d$ of $K$. The rank hypothesis
gives $d\le\sigma$. Pad each block of $d$ coefficients with zeros. The
linear map $f\colon k^{N\sigma}\to k^N$ sends a coefficient block
$(y_{ij})$ to $x_i=\sum_{j=1}^d y_{ij}b_j$. Every tuple with coordinates in
$K$ is then the image of a tuple of basis coefficients in $\Omega$
(`P.M93769 61–71`), and the cover over $\Omega$ applies to $f^{-1}X$.

For $Z\subseteq k^{N\sigma}$ let $\operatorname{cl}_f Z$ be the Zariski
closure of $f(Z)$. A point belongs to it precisely when every polynomial
that vanishes on $f(Z)$ also vanishes at that point. If $Z$ is an irreducible piece of $f^{-1}X$, this
closure is an irreducible piece of $X$. More is needed for the cover:
a dominance witness on the closure must give one on $Z$, or the
transported cover could contain a piece the $\Omega$ cover excludes
(`P.M93769 29–60`).

The transport is polynomial pullback along $f$. A linear map induces
an algebra map $u$ with $\deg(uP)\le\deg P$ and $(uP)(x)=P(fx)$
(`P.M93769 19–27`). Pulling back the numerators and denominator of a
witness on $\operatorname{cl}_f Z$ preserves each degree bound. To see
why the field condition survives, let $\xi$ be generic for the closure
and $\eta$ generic for $Z$. Then

$$
P(\xi)=0 \quad\Longleftrightarrow\quad (uP)(\eta)=0.
$$

The two evaluations therefore have the same kernel. Lean uses this
to embed a **single residue field** into the two ambient fields.
The ratios of the numerators to the common denominator generate a
subfield there. Its images are the original ratio field and the one
defined by the pulled-back polynomials. Injectivity keeps that second
field larger than $k$, and the general-type transport hypothesis applies
to the isomorphism between the images. Thus a dominance witness on the
closure would give one on $Z$, which the original cover rules out.

Use the pulled-back equations to obtain the cover of $f^{-1}X$ over
$\Omega$, then take the closures of the images. A point of $X$ with coordinates in $K$ lifts through $f$ to
an $\Omega$ point of the inverse image, so it lies in the closure of
its piece. This gives the cover over $K$ (`P.M93769 111–120`). The
second clause of `ComponentAndLinearImageBounds` bounds the equations
of $\operatorname{cl}_f Z$ (`P.M16746 64–65`). At the final assembly
the piece count and this degree bound are named $a$ and $b$, with
$ab+a+b\le B$ (`P.M87477 7–20`). The product below has degree at most
$ab$, each piece degree at most $b$, and there are at most $a$ pieces.

## The short deductions worth reading first

For **Uniform**, choose a generic tuple for $X$. Every covering piece has a defining equation nonzero at that tuple, since otherwise it would equal $X$ and inherit the forbidden dominance witness. Multiply these equations. The product still evaluates nontrivially at the generic tuple, vanishes on the cover and has degree at most $ab$. See `P.M93769 72–84`.

For **Count**, choose a generic tuple for each piece $Z$. If its coordinate field were larger than $k$, the coordinate polynomials and denominator $1$ would witness `Dominates N Z` by the count hypothesis. Thus each generic coordinate equals some scalar $c_i\in k$. Each equation $X_i-c_i=0$ holds on all of $Z$. This forces any two of its points to coincide, giving the bound $a$ in `P.M93769 85–110`.

Use parts 5 and 6 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to follow the two deductions and the recursion.

```sh
python3 scripts/inventory.py --read . project-04 P.M93769 | cat -n | sed -n '72,120p'
python3 scripts/inventory.py --read . project-04 P.M24442 | cat -n | sed -n '43,101p'
```

## Which generic point does each argument use?

<!-- passage-translation:start -->
The common input is a [cover](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L23)
of $P$ by **at most** $c$ pieces $Z\subseteq X$, each cut out in degree at
most $d$. No piece satisfies [the dominance condition](../Edition/P/AdditionalResults/U/UniformGeneralTypePointBounds.lean#L18-L21)
at any parameter. The two arguments use this last fact differently.
All line numbers below refer to project 04, `P.M93769`.

### One polynomial for the whole cover

[The polynomial argument](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L78-L90)
(`v879284`, lines 72–84) starts from a witness that $X$ satisfies the
dominance condition. This gives a tuple $\xi$ at which a polynomial
vanishes exactly when it vanishes throughout $X$.

For each $Z$, choose a defining equation $A_Z$ with
$A_Z(\xi)\ne0$. Why must one exist? If every defining equation vanished
at $\xi$, all would vanish on $X$. They cut out $Z$, so $X\subseteq Z$.
Together with $Z\subseteq X$ this would give $Z=X$, contradicting the
absence of dominance for $Z$ (lines 77–79).

Put $A=\prod_Z A_Z$. Its total degree is at most $cd$. At every point of
$P$ at least one factor vanishes. At **the same tuple $\xi$ for all
factors**, the product is nonzero. If $A$ vanished throughout $X$, it
would vanish at $\xi$ too. Thus some point of $X$ escapes the hypersurface
(lines 80–84).

### Why each piece contributes at most one point

[The counting argument](../Edition/P/UniformPoints/C/CutOutSetsDescentAndProjection.lean#L91-L116)
(`v655071`, lines 85–110) assumes that $k(\xi)$ is of general type for
every tuple over an extension field satisfying all the equations of $X$.
Here the implication goes **one way**. The tuple may satisfy extra equations.

Now choose a generic tuple $\xi$ for **one piece $Z$**. Its equations
include those of $X$ since $Z\subseteq X$ (lines 89–92). The hypothesis
therefore gives the general-type condition on $k(\xi)$. If this field
were strictly larger than $k$, we could use the $N$ coordinate polynomials
and denominator $1$ as witnesses for dominance of $Z$ at parameter $N$.
Their values generate $k(\xi)$, and the degree checks are immediate
(lines 93–101). This is forbidden, so $k(\xi)=k$.

For each $i$, write $\xi_i=c_i$ with $c_i\in k$. The equation
$X_i-c_i=0$ holds at the generic tuple of $Z$ and therefore at every
point of $Z$. Any two points agree in every coordinate (lines 102–110).
With at most $c$ pieces, the cover gives $|P|\le c$.
<!-- passage-translation:end -->
