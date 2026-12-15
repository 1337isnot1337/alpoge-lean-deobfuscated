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

## Where the cover comes from

1. **Obtain a height alternative.** In `P.M29257 8–16, 28–53` the proof uses the generation of the field by ratios of regular forms for $m\ge 2^{2^{n+12}}$ (`P.M45545 17`) and the height input with $G(g)=\operatorname{ack}(19,g+5)$ (`P.M93700 35`). It puts a leading $1$ in front of the specialized tuple and shows the counting term for the constant equation vanishes. In `P.M16746 26–28` a tuple generating a general-type field over $\mathbb Q$ comes with bounded algebraic descriptions relative to selected basis coordinates. A specialization respecting its relations in a number field of degree and absolute discriminant at most $g$ either has a bounded relation on those coordinates or has every coordinate of bounded logarithmic height. The chosen bound is $G(2^{2^{g+12}}+(g+1)+g)(g+1)$.
2. **Vary the equations.** The intermediate results in `P.M16746 54–63` use several points in the same fibre. First the coefficients and a generic array of points together generate a field containing a nontrivial general-type subfield. Then a polynomial in the coefficients and the array vanishes on rational specializations satisfying the parameter relations, yet stays nonzero on at least one array in the given fibre. In `P.M65767 22–48, 52–63` the proof reduces a family of equations to finitely many, treats coefficients as additional variables and applies this machinery to obtain a cut for equations over $\Omega$. The composition of inputs is visible in `P.M93940 20–30`.
3. **Cut repeatedly.** In `P.M24442 43–101, 120–131` the induction requires $N<\operatorname{ht}(I_Z)+n$ on each irreducible piece. Split into components. Keep a component with no dominance witness. Otherwise intersect it with the new equation, preserving all relevant points. This is a proper cut because the equation is nonzero somewhere on the component. Every resulting irreducible piece has a strictly larger prime vanishing ideal, so the height increases by at least one and the recursion can use $n-1$. The call starts at $s+1$ for ambient dimension at most $s$.
4. **Recover the finite extension.** In `P.M93769 111–120` a linear map from $k^{N\sigma}$ to $k^N$ lets each $K$-coordinate tuple lift to an $\Omega$-coordinate tuple. Cover the inverse image and take the Zariski closures of the linear images. The proof transports any hypothetical dominance witness on such a closure back to the corresponding piece. The separate bound on the equations of these closures appears in `P.M16746 64–66`. Finally `P.M87477 7–20` obtains a cover with at most $a$ pieces of degree bound $b$ and $ab+a+b\le B$.

### Transferring general type back from a specialization

The input in P.M16746 (the predicate now named `GeneralTypeFromSpecialization`) is proved by [P.M31477 6–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M31477.lean#L6-L15), original `w352298`. It concerns two field towers $k\subseteq F\subseteq L$ and $k\subseteq F'\subseteq L'$ in characteristic zero. The tuples $\eta,p$ generate $F,F'$ over $k$, and $w,w'$ generate $L,L'$ over their respective base fields. Write $I(\eta)$ and $I(p)$ for their polynomial evaluation kernels over $k$. The input is $I(\eta)\subseteq I(p)$, not equality.

The two field presentations use a common polynomial $R$ in the variables indexed by $\operatorname{Option}(\sigma)$, with coefficients in the parameter polynomial ring over $k$. After evaluation at $\eta$ and $p$, it vanishes at $w$ and $w'$, respectively. The coordinates with index `some` are algebraically independent over the corresponding base field. The specialized polynomial is nonzero, and its distinguished-variable degree before specialization satisfies

$$
\deg_{\mathrm{none}} R
\le
\deg\minpoly_{F'(w'_{\mathrm{some}})}(w'_{\mathrm{none}}).
$$

This last condition is essential: an arbitrary specialization of a presentation is not enough. The conclusion transfers general type of $L'/F'$ to $L/F$, in the reverse direction to specialization.

**The common polynomial step.** In P.M87110, original `w802733` (211–279) and `fin` (354–389), write $R$ as a polynomial in the distinguished variable with coefficients depending on the remaining generators and the parameters. Let $e$ be the supplied degree bound. The specialized univariate polynomial is nonzero, has the distinguished specialized coordinate as a root, and has degree at most $e$. The minimal-degree hypothesis gives the reverse inequality. Thus its degree is exactly $e$.

Under the valuation assumptions of these lemmas, all original coefficients are integral and the coefficient of degree $e$ is a unit, since its specialized evaluation is nonzero. The integral-root argument `w642268` (33–55) then puts the original distinguished coordinate in the valuation ring: if it were outside, multiplying the polynomial equation by the inverse coordinate to the power $e$ would express the unit leading coefficient as a sum of elements of valuation strictly less than one.

For another polynomial relation vanishing after specialization, evaluate its coefficients in the field generated by the specialized remaining coordinates. Divide it by the specialized defining polynomial. The remainder also vanishes at the distinguished specialized coordinate and has strictly smaller degree; if nonzero it would contradict minimality. Hence the remainder is zero. The residue-field embedding on the coefficient field transfers this divisibility identity, so the original evaluation reduces to zero. In `fin`, the Gauss valuation formula handles the independent coordinates. A selected transcendence basis of the specialized combined generators, whose nonzero polynomial evaluations have valuation one, gives the reverse implication. For the entire combined tuple $\xi=(w_{\mathrm{none}},w_{\mathrm{some}},\eta)$ and specialized tuple $\xi'$, the resulting statement is

$$
\xi_j\in O,\qquad
v_O(Q(\xi))<1\ \Longleftrightarrow\ Q(\xi')=0
$$

for every polynomial $Q$ over $k$; the valuation is multiplicative.

**Equal parameter kernels.** The assembly splits on the reverse kernel inclusion. In the equality branch, [P.M87110 422–443](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L422-L443) (original `w549969`) uses the top valuation subring of $L$, where valuation less than one is equivalent to being zero. Algebraic independence verifies the Gauss formula for this trivial valuation. The preceding polynomial step therefore identifies the kernels of the *combined* tuples. The field-lifting lemma `lift'` (10–31) embeds $L'$ into $L$, matching all its generators: it first factors the polynomial evaluation map through the generated algebra and then lifts to its fraction field. The base-change/descent lemma `w839274` (58–89) applies with target base $F$. The images of the specialized parameters lie in $F$, and the image of $L'$ together with $F$ contains the generating tuple $w$, as required. This yields general type of $L/F$.

**Strict parameter inclusion.** In [P.M87110 512–548](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87110.lean#L512-L548) (original `w191938`), choose indices $Y$ for a transcendence basis among the specialized parameters and set $k_2=k(\eta_j:j\in Y)$. Those original coordinates are independent too, by the forward kernel inclusion. The lemma `w150478` constructs a finitely generated $k_2$-subalgebra $A\subset F$ and a nonzero $a\in A$ whose inverse does not belong to $A$. More precisely, it extends parameter specialization to a valuation subring, chooses a finite generating set of $I(p)$, and takes $a$ to be an original evaluation of a generator with maximal valuation among those generators. The strict inclusion ensures this maximum is nonzero in the value group. It adjoins the ratios of the original evaluations of the generators to $a$, as well as the parameters and $a$ itself. Every such generator is integral in the chosen valuation ring. This proves $a^{-1}\notin A$.

The valuation-extension input now supplies an adapted valuation ring containing $A$ with $v(a)<1$. Every specialized polynomial relation has original evaluation of valuation less than one, by the construction of $A$. Nonzero polynomials in the selected independent parameters have valuation one, since their values belong to the coefficient field $k_2$. Algebraicity of the specialized parameters over the selected basis supplies the reverse implication, giving the exact equivalence for parameter polynomials, not just one inclusion.

In P.M87110 445–510 (original `w277558`), extend this valuation to $L$ by the Gauss formula on the independent coordinates of $w$. The common polynomial step gives the equivalence for the combined generators. A local residue map into a field $S$ now yields a $k$-embedding $L'\to S$ matching specialized generators with residues. The adapted-basis inputs identify the remaining base coordinates and the independent fibre coordinates in the residue field. Compatibility of the residue embeddings for $F$ and $L$ makes the images of the specialized parameters algebraic over the field generated by the remaining base residues; the independent fibre residues lie in the image of $L'$. The base-change/descent lemma proves the required general type statement for this residue extension. Finally the supplied `GeneralTypeBasisSpecialization` input lifts that statement back to $L/F$.

The two branches use the same distinguished-variable degree hypothesis. Only the strict branch needs a nontrivial adapted valuation and the final lifting input. These are earlier theorems wired into the assembly, not additional hypotheses of the public Uniform Bombieri–Lang statement. Compare the [reading assembly](../Edition/P/UniformPoints/G/GeneralTypeSpecializationAssembly.lean#L11-L20) and the [reading specialization lemmas](../Edition/P/UniformPoints/G/GeneralTypeUnderParameterSpecialization.lean#L427-L553).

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
