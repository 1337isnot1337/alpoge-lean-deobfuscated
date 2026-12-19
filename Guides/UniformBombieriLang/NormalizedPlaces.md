# Derivations, discrete valuations and residue maps

[Uniform Bombieri–Lang](../UniformBombieriLang.md) · [Short deductions](../UniformBombieriLang.md#the-short-deductions-worth-reading-first)

## How do the proofs obtain chart equations, a degree bound and an algebra stable under derivations?

Two proofs in project-04 use three short modules. P.M60002 is about generic polynomials with prescribed support. P.M71471 counts monomials and bounds a field degree. P.M27874 enlarges a finite subset of a valuation ring until the algebra it generates is stable under the specified derivations.

- The bounded parameterization in [P.M87057 178–241](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L178-L241) ([reading 184–247](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L184-L247)) is discussed in "How coefficient replacement bounds the relation degree from below". It states its conclusion through the generic polynomial `gen` of P.M60002 ([P.M87057 178–183](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L178-L183), [reading 184–189](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L184-L189)). It transfers the rational basis from $W$ to $`L`$ with [`basis_generator_properties_under_inclusion`](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L54-L60) at [P.M87057 187](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L187) ([reading 193](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L193)). It takes the monomial boxes $V$ and $B$ from `box` of P.M71471 at [P.M87057 195–196](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L195-L196) ([reading 201–202](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L201-L202)). It uses [`sum_coeff_smul_eq_aeval`](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L30-L32) and the monomial expansion `rep` to verify the coefficient array $p$ at [P.M87057 215–217](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L215-L217) ([reading 221–223](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L221-L223)). It rewrites the specialized polynomial with [`map_eval_gen`](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L27) to check nonvanishing and the relation. The degree estimate uses [`degreeOf_generic_family_le`](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L33-L34) followed by the bound on the last generator at [P.M87057 228–229](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L228-L229) ([reading 234–235](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L234-L235)). Finally it uses `rep` again at [P.M87057 234](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M87057.lean#L234) ([reading 240](../../Edition/P/UniformPoints/S/SubfieldParametrizationByCoefficients.lean#L240)).
- The place assembly w281308 of P.M21297 is discussed in "A finite set distinguishing an adapted valuation". Its first part calls w416336 and the finite generation lemma w050415 at [P.M21297 15–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21297.lean#L15-L16) ([reading 20–21](../../Edition/P/UniformPoints/P/ProjectorRealizationAssembly.lean#L20-L21)). The center finiteness theorem quoted in its second part is w001209, applied at [P.M21297 29](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21297.lean#L29) ([reading 34](../../Edition/P/UniformPoints/P/ProjectorRealizationAssembly.lean#L34)). The function-update identity w823946 is used at [P.M21297 36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21297.lean#L36) ([reading 41](../../Edition/P/UniformPoints/P/ProjectorRealizationAssembly.lean#L41)).

Several theorems of P.M60002 and P.M71471 are not used by either assembly. These are [`exists_equations_for_ratio_vanishing`](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L36-L52), the counting lemma [`encard_le_of_subsingleton_cover`](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L62-L73) and [`chart_count_le_tower_bound`](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L75-L97). Their consumer is the assembly [P.M45208 18–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45208.lean#L18-L27) ([reading 23–32](../../Edition/P/UniformPoints/T/ThetaSpecialSetAssembly.lean#L23-L32)). The degree bound [`finrank_le_of_degree_bound`](../../Edition/P/UniformPoints/D/DegreeBoundForPolynomialImages.lean#L26-L57) is used in [P.M16681 6](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M16681.lean#L6) ([reading 11](../../Edition/P/UniformPoints/F/FiniteDegreeBoundInstance.lean#L11)), which instantiates the proposition `UniformPoints2.S.polynomialMapDegreeBound`. The statements below explain what these additional theorems contribute.

### Generic polynomials with a prescribed support (P.M60002)

Fix a field extension $L/k$, a variable type $\sigma$, and a finite set $\tau$ of exponent vectors. The polynomial `gen` in [P.M60002 19–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L19-L20) ([reading 25–26](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L25-L26)) is

```math
\mathrm{gen}_{k,\rho,\tau}=\sum_{\gamma\in\tau}Y_\gamma\,X^\gamma .
```

Its variables are $X_s$ for $s\in\sigma$. Its coefficients lie in the polynomial ring over $k$ in the variables indexed by $\rho\oplus\tau$. Only the variables $Y_\gamma$ indexed by $\tau$ occur. The type $\rho$ only reserves room for further parameters. Four small facts follow.

- [P.M60002 21](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L21) ([reading 27](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L27)) (original `w611470`, reading `map_eval_gen`). Specializing the coefficients at $p:\rho\oplus\tau\to k$ gives $\sum_{\gamma\in\tau}p(\gamma)X^\gamma$. Here $p(\gamma)$ abbreviates $p(\operatorname{inr}\gamma)$.
- [P.M60002 22–23](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L22-L23) ([reading 28–29](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L28-L29)) uses `rep` to recover a polynomial from its coefficients. If $\operatorname{supp}R\subseteq\tau$, then $R=\sum_{\gamma\in\tau}R_\gamma X^\gamma$.
- [P.M60002 24–26](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L24-L26) ([reading 30–32](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L30-L32)) (`w177215`, reading `sum_coeff_smul_eq_aeval`). Under the same hypothesis, $`\sum_{\gamma\in\tau}R_\gamma\,\xi^\gamma=R(\xi)`$ for every $\xi:\sigma\to L$.
- [P.M60002 27–28](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L27-L28) ([reading 33–34](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L33-L34)) (`w792774`, reading `degreeOf_generic_family_le`). If $\gamma_s\le e$ for every $\gamma\in\tau$, then the degree of `gen` in $X_s$ is at most $e$.

**Equations over the base.** [P.M60002 8–16](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L8-L16) ([reading 14–22](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L14-L22)) (`v467982`, reading [`exists_equations_over_base_of_eval_eq_zero`](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L14-L22)) concerns any $E\in L[X_\pi]$, with no finiteness assumption on $\pi$ or on $[L:k]$. There is a set $T$ of polynomials over $k$, possibly infinite, with $\deg A\le\deg E$ for each $A\in T$. For every $p:\pi\to k$, all members of $T$ vanish at $p$ if and only if $E(p)=0$. *Proof.* Take $T$ to be the polynomials $\sum_m\varphi(E_m)X^m$ with $\varphi$ ranging over the $k$-linear functionals on $`L`$. Then $\varphi(E(p))$ is the value at $p$ of the polynomial for $\varphi$. An element of $`L`$ is zero exactly when every functional kills it.

**Cleared ratio equations.** [P.M60002 30–46](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L30-L46) ([reading 36–52](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L36-L52)) (`v477196`, reading `exists_equations_for_ratio_vanishing`) is the base-field version of the cleared expression $H(p,\xi)$ of the transfer lemma above. Let $\sigma$ and $\rho$ be finite, $\beta:\rho\to L$, and let every $\gamma\in\tau$ satisfy $\sum_s\gamma_s\le D$. For a coefficient array $p$ on $(\operatorname{Option}\sigma\times\rho)\oplus\tau$ write $a_o(p)=\sum_{l\in\rho}p_{(o,l)}\beta_l$. The theorem gives a set $T$ of polynomials over $k$ of total degree at most $D+1$. For every $p$ with $a_{\mathrm{none}}(p)\ne0$, all members of $T$ vanish at $p$ if and only if the specialized generic polynomial $\sum_\gamma p_\gamma X^\gamma$ vanishes at the ratios $a_{\mathrm{some}(s)}(p)/a_{\mathrm{none}}(p)$. Without $a_{\mathrm{none}}(p)\ne0$ the theorem says nothing. *Proof.* Each $a_o$ is a linear form over $`L`$ in the coefficient variables. Apply the previous theorem to

```math
E=\sum_{\gamma\in\tau}\Bigl(\prod_s a_{\mathrm{some}(s)}^{\gamma_s}\Bigr)a_{\mathrm{none}}^{D-\sum_s\gamma_s}\,Y_\gamma ,
```

which has total degree at most $D+1$. If $a_{\mathrm{none}}(p)\ne0$, then $E(p)$ is $a_{\mathrm{none}}(p)^D$ times the value at the ratios.

**Transfer of a rational basis.** [P.M60002 48–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L48-L54) ([reading 54–60](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L54-L60)) (`v075138`, reading `basis_generator_properties_under_inclusion`) takes an intermediate field $W$ of $L/k$ and a tuple $w:\operatorname{Option}\sigma\to W$. It assumes that $`(w_{\mathrm{some}(s)})_s`$ is a transcendence basis of $`W/k`$ and that $`k(w)=W`$. It concludes three facts about the same elements viewed in $`L`$. The entries $`w_{\mathrm{some}(s)}`$ are algebraically independent over $k$. The whole tuple is not algebraically independent. The tuple generates $W$ as an intermediate field of $`L`$. The second fact holds because $w_{\mathrm{none}}$ is algebraic over the transcendence basis. In P.M87057 these three facts become the hypotheses `f1`, `f2` and `hModelIds`.

**Counting covered points.** [P.M60002 56–67](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L56-L67) ([reading 62–73](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L62-L73)) (`w361913`, reading `encard_le_of_subsingleton_cover`) counts points in a cover by subsingletons. The same original name `w361913` also labels unrelated theorems in other namespaces, for instance in P.M81897. Let $\iota$ be finite. For each $i$ let $\mathcal Z_i$ be a set of cardinality at most $B$. Let each $Z\in\mathcal Z_i$ carry a subset $f_i(Z)$ of $\alpha$ with at most one element. If every point of $s\subseteq\alpha$ lies in some $f_i(Z)$ with $Z\in\mathcal Z_i$, then $`|s|\le|\iota|\,B`$, with $|s|$ counted in $`\mathbb N\cup\{\infty\}`$. *Proof.* Embed each $\mathcal Z_i$ into $`\{0,\dots,B-1\}`$. Then send a point to its index $i$ and the image of a chosen $Z$. This map $`s\to\iota\times\{0,\dots,B-1\}`$ is injective because each $f_i(Z)$ has at most one element.

**A numerical tower bound.** [P.M60002 69–91](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M60002.lean#L69-L91) ([reading 75–97](../../Edition/P/UniformPoints/S/ScaledLocalChartEquations.lean#L75-L97)) (`v952775`, reading `chart_count_le_tower_bound`) is the numerical inequality used to bound the number of charts. The same original name labels the unrelated `Control` lemma of P.UniformPoints.I.IteratedAckermannBounds, which is the one P.M87057 uses at lines 190 and 200. Assume $N+8\le c$ and $D=(N+1)(c+2)^N$. Then

```math
(N+1)(D+1)\bigl(2(D+1)+4\bigr)^{(N+2)(c+N)^N+(D+N+1)^{N+1}}\le 2^{\,c^{\,2^{N+8}}}.
```

*Outline.* Put $`v=c\,(c^2)^N`$. Then $D$, $(N+2)(c+N)^N$ and $c$ are all at most $v$. An induction on $N$ gives $(2N+2)(N+3)\le2^{N+8}$, so $(cv)^{N+3}\le c^{2^{N+8}}$. With $u=cv\ge8v$, each base on the left is at most $2^u$. The total exponent of $2$ is then at most $u^{N+3}$.

### Monomial boxes and a field-degree bound (P.M71471)

[P.M71471 8–18](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71471.lean#L8-L18) ([reading 14–24](../../Edition/P/UniformPoints/D/DegreeBoundForPolynomialImages.lean#L14-L24)) (`box`) holds for a finite type $\iota$ with $n=|\iota|$ and every $N$. There is a finite set $V$ of exponent vectors with $\beta\in V$ exactly when $\sum_i\beta_i\le N$. Its cardinality is $\binom{N+n}{n}$. The proof adds a slack coordinate. It identifies $V$ with the exponent vectors on $\operatorname{Option}\iota$ of total weight exactly $N$.

[P.M71471 20–51](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M71471.lean#L20-L51) ([reading 26–57](../../Edition/P/UniformPoints/D/DegreeBoundForPolynomialImages.lean#L26-L57)) (`w747354`, reading `finrank_le_of_degree_bound`) has these hypotheses. A finite family $x:\iota\to K$ generates $K$ as a field over $k$. There are polynomials $g_i\in k[X_j:j\in\iota]$, indexed by the same type, each of total degree at most $\delta$. The values $g_i(x)$ are algebraically independent over $k$. There is no separate independence hypothesis on $x$. In fact $k(x)$ contains $|\iota|$ algebraically independent elements and is generated by that many elements, so $x$ is also algebraically independent. Let $F=k(g_i(x):i\in\iota)$. The conclusion is $\operatorname{finrank}_F K\le(\delta+1)^{|\iota|}$. This is a statement about Mathlib's `Module.finrank`, which is $0$ for an infinite-dimensional extension. The numerical inequality alone would therefore allow infinite dimension. The counting argument below rules out any family of $(\delta+1)^n+1$ independent elements.

*Outline.* Suppose $m=(\delta+1)^n+1$ elements $v_j$ of $K$ are linearly independent over $F$. Write $v_j=P_j(x)/Q_j(x)$. Multiplying by $\prod_iQ_i(x)$ gives polynomial values $p_j(x)$ with $p_j=\bigl(\prod_{i\ne j}Q_i\bigr)P_j$, still independent over $F$. Let $c$ bound their degrees and put $M=c+n$. Algebraic independence makes the monomials $g(x)^\beta$ linearly independent over $k$. The products $g(x)^\beta p_j(x)$ with $|\beta|\le M$ are therefore $k$-linearly independent. They lie in the $k$-span of the monomials $x^\gamma$ with $|\gamma|\le\delta M+c$. The two boxes give

$$
m\binom{M+n}{n}\le\binom{\delta M+c+n}{n}.
$$

Multiplying by $n!$ and comparing rising factorials with powers gives $(M+1)^n m\le(\delta M+c+n)^n$. This contradicts $(\delta+1)(M+1)\ge\delta M+c+n$.

### Finite sets generating algebras stable under derivations (P.M27874)

Here $O$ is a valuation subring of $K$, and $u$ is adapted at $i$ in the sense of w220459. An *étale generator* (w862183, `IsEtaleGenerator O θ χ`) is defined at [P.M32657 26–27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M32657.lean#L26-L27) ([reading 32–33](../../Edition/P/AdditionalResults/V/ValuationsDerivationsAndGeneralType.lean#L32-L33)). Elsewhere in the edition the same original name is read as `EtaleIdentityChart`. It means that $\chi$ is monic, $\chi(\theta)=0$, every coefficient of $\chi$ lies in $O$, and $v_O(\chi'(\theta))=1$. The definition does not require $\theta\in O$, but this follows because $\theta$ is integral over $O$.

**Integrality from an étale chart.** [P.M27874 9–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L9-L38) ([reading 15–44](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L15-L44)) (`v807956`, reading [`mem_of_etale_chart`](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L15-L44)) works over an arbitrary field $k$. Assume $\theta$ is an étale generator with $\chi\in k[X]$ and $K=k(\theta)$. Let $R$ be a subring of $K$ with three properties:

1. $R$ contains every element of $k$ that lies in $O$.
2. If $\theta\in O$, then $\theta\in R$.
3. $x^{-1}\in R$ whenever $x\in R$ and $v_O(x)=1$.

Then $O\subseteq R$. Here is the argument. Put $A=O\cap k$. Then $\theta$ is a root of a monic polynomial over $A$, so $\theta\in O$. The minimal polynomial $f$ of $\theta$ divides $\chi$ and has coefficients integral over $A$. Since $\chi'(\theta)$ is $f'(\theta)$ times an element of $O$, the condition $v_O(\chi'(\theta))=1$ forces $v_O(f'(\theta))=1$. The conductor-type fact `exists_derivative_mul_eq_and_isIntegral_coeff` puts $f'(\theta)y$ in $R$ for every $y$ integral over $A$. For $a\in O$, `exists_unit_smul_mem_range` of P.AdditionalResults.E.EtaleValuationIntegrality supplies an integral $s$ with $v_O(s)=1$ and an integral $b=sa$. Then $a=(f'(\theta)s)^{-1}\cdot f'(\theta)b\in R$ by the third property. The two integrality lemmas enter here as inputs.

**Derivation lemmas.** [P.M27874 39–44](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L39-L44) ([reading 45–50](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L45-L50)) (`w376406`, reading [`derivation_mem_of_mem_adjoin`](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L45-L50)) states the following. If $S\subseteq R$ for a $k$-subalgebra $R$ and $D(S)\subseteq R$, then $D(k[S])\subseteq R$. [P.M27874 45–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L45-L49) ([reading 51–55](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L51-L55)) (`v449007`, reading [`derivation_eval_sub_mem`](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L51-L55)) concerns $\theta\in R$ and $g\in K[X]$ with $D(g_n)\in R$ for all $n$. It concludes $D(g(\theta))-g'(\theta)D\theta\in R$. The coefficients of $g$ themselves need not lie in $R$. [P.M27874 62–63](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L62-L63) ([reading 68–69](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L68-L69)) (`v121055`, reading `sub2`) states that $k[S]\subseteq O$ whenever $O$ is over $k$ and $S\subseteq O$.

**Unit factorization.** [P.M27874 52–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L52-L61) ([reading 58–67](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L58-L67)) (`v236714`, reading [`exists_unit_factorization`](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L58-L67)) assumes that $u$ is adapted at $i$ and $P\ne0$. Then $P(u)=u_i^aQ(u)$ for some $a\in\mathbb N$ and polynomial $Q$ with $v_O(Q(u))=1$. The proof takes the largest power $X_i^a$ dividing $P$ and splits the cofactor. One part contains no $X_i$ and is nonzero, so it has value one by adaptedness. The remaining part is a multiple of $u_i$, so it has value less than one.

**A finite set of generators.** [P.M27874 64–124](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L64-L124) ([reading 70–130](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L70-L130)) (`w050415`, reading [`exists_derivation_closed_set`](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L70-L130)) has the following hypotheses:

- $u$ is adapted at $i$ for $O$, and $O$ is over $k$;
- $(u,D)$ is a frame (w387038), so $K/k$ is finitely generated, $u$ is a transcendence basis and $D_au_b=\delta_{ab}$;
- $\theta$ is an étale generator for a polynomial $\chi$ with coefficients in $F=k(u)$, and $F(\theta)=K$;
- $T$ is a finite subset of $O$.

It concludes that there is a finite $A\supseteq T$ with $A\subseteq O$ and $D_j a\in k[A]$ for all $a\in A$ and all $j$. The lemma does not assume that $u_i$ is a uniformizer.

*Outline.* Call a finite set *good* if it lies in $O$ and each $D_j$ maps it into the algebra it generates. Let $B$ be the union of all good sets. A finite union of good sets is good, so it suffices to show $O\subseteq B$. The following observation gives a way to prove membership in $B$. Fix finite sets $T_0\subseteq B$ and $S\subseteq K$. Suppose that for every $k$-subalgebra $R$ containing $S$, $T_0$ and all $D_j(T_0)$ we have $S\subseteq O$ and $D_j(S)\subseteq R$. Choose a good set $A$ containing $T_0$ and apply this hypothesis to $R=k[A\cup S]$. Then $A\cup S$ is good, so $S\subseteq B$. This gives four useful facts.

1. $k[B]=B$, by `derivation_mem_of_mem_adjoin` and `sub2`.
2. If $x\in k[B]$ and $v_O(x)=1$, then $x^{-1}\in k[B]$, since $D(x^{-1})=-x^{-2}Dx$.
3. Each $u_j$ lies in $B$, since $`D_lu_j\in\{0,1\}`$.
4. Every element of $F$ in $O$ lies in $k[B]$. For a nonzero element write $P(u)/Q(u)$ with $Q(u)\ne0$ and factor both polynomials using `exists_unit_factorization`. The value bound forces the power of $u_i$ in the numerator to be at least the one in the denominator.

For $\theta$, take $`S=\{\theta,g'(\theta)^{-1}\}`$, where $g$ is $\chi$ mapped to $K$, and put the coefficients of $g$ in the finite part. Since $g(\theta)=0$, `derivation_eval_sub_mem` puts $-g'(\theta)D_j\theta$ in $R$. Multiplying by $-g'(\theta)^{-1}$ puts $D_j\theta$ in $R$ too. The power rule and the known derivatives of the coefficients now give $D_j(g'(\theta))\in R$, so the inverse rule handles the other generator. Now `mem_of_etale_chart` over the base field $F$ with $R=k[B]$ yields $O\subseteq k[B]=B$.

**Finiteness of adapted places.** [P.M27874 125–131](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L125-L131) ([reading 131–137](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L131-L137)) (`w001209`, reading [`finite_centered_places`](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L131-L138)) assumes that $K/k$ is finitely generated. It also assumes a separation property: every $O$ at which $u$ is adapted at $i$ has an $h$ with $v_O(h)=1$, and every other such $O'$ satisfies $O'=O$ or $v_{O'}(h)<1$. Under these hypotheses the set of valuation subrings at which $u$ is adapted at $i$ is finite. If that set is nonempty, $u$ is a transcendence basis and $K/k(u)$ is finite. The theorem `encard_adapted_places_le_finrank` of P.M81897 then bounds the set by $[K:k(u)]$.

[P.M27874 134–137](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L134-L137) ([reading 140–143](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L140-L143)) (`w416336`, reading [`exists_generator_in_valuation_ring`](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L140-L144)) works for any valuation subring $O$ and any $\theta$ with $k(u)(\theta)=K$. It produces $\eta\in O$ such that $k(S)=K$ for every set $S$ containing $\eta$ and all $u_j$. Take $\eta=\theta$ if $\theta\in O$ and $\eta=\theta^{-1}$ otherwise. The element $\eta$ need not generate $K$ over $k$ by itself. [P.M27874 139–140](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M27874.lean#L139-L140) ([reading 145–146](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L145-L146)) (`w823946`, reading [`update_eq_of_eq_off`](../../Edition/P/UniformPoints/P/PlacesAndDerivationClosure.lean#L145-L146)) states that two tuples agreeing away from $i$ coincide after the $i$-th entry of both is replaced by the same value.

## Why an adapted basis gives a discrete valuation and a residual basis

The adapted-basis input invoked at P.M87110 454 and 477 is the theorem [P.M80735 59–76](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80735.lean#L59-L76), original `w102785`. It uses the definition P.M32657 22–23 with a finite transcendence basis $u$ of the finitely generated extension $K/k$ and a distinguished coordinate $u_i$. The assumptions say $v(u_i)<1$ and that every nonzero polynomial not involving $i$ evaluates to a unit. They do not assert that the given valuation is discrete. The following dimension argument supplies that conclusion and the description of the residue field.

**Remove the distinguished variable from a relation.** In [P.M45332 9–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L9-L50), `split` decomposes any polynomial $P$ as

$$
P=X_i Q+\operatorname{rename}(R)
$$

with $R$ a polynomial indexed only by the coordinates other than $i$. The proof is by polynomial induction, distributing addition and splitting multiplication by a variable according to whether that variable equals $i$. The separate evaluation lemma puts every polynomial value in $O$ when the coordinates and base scalars belong to $O$.
Suppose $u_i\ne0$, $x_j\in O$ for a finite family, and

$$
\sum_j P_j(u)x_j=0,\qquad P_{j_0}\ne0.
$$

Apply the decomposition to every $P_j$. Then

$$
\sum_j R_j(u_{l\ne i})x_j=-u_i\sum_jQ_j(u)x_j.
$$

If some $R_j\ne0$, the right-hand sum after removing $u_i$ is integral. Therefore the valuation of the left-hand side is at most $v(u_i)$, as required by `v040221`.
If every $R_j=0$, cancel the nonzero $u_i$ in the relation to obtain $\sum_j Q_j(u)x_j=0$. The coefficient $Q_{j_0}$ is nonzero and is a proper divisor of $P_{j_0}$ by the nonunit $X_i$. The source applies well-founded induction on this divisibility relation for the fixed index $j_0$. This handles the possibility that arbitrarily many powers of the distinguished variable initially divide the coefficients, without choosing a bound on their degrees.
For a single element $x_0=1$, this lemma proves algebraic independence of $u$ whenever $u_i\ne0$, $v(u_i)<1$ and all nonzero polynomials in the other variables have valuation one (P.M45332 52–58). Indeed a nonzero polynomial relation would give a nonzero $R_0$ with $1=v(R_0(u_{l\ne i}))\le v(u_i)<1$.

**Replace the distinguished coordinate.** In [P.M80735 22–57](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M80735.lean#L22-L57) the injective variable inclusion of the complement of $i$ identifies its nonzero polynomial evaluations with unit evaluations from the adaptedness hypothesis. Constants and coordinate variables show that $k\subseteq O$ and all $u_j\in O$. Now replace $u_i$ by any $\pi\ne0$ of valuation less than one. The other coordinates are unchanged. The preceding independence criterion proves independence of the new tuple; it has the same size as the original transcendence basis and hence is also a basis. A polynomial avoiding $i$ has the same evaluation before and after the replacement, as the evaluation congruence on its variable set proves. This yields adaptedness for the new tuple, with the same distinguished index. No uniformizer hypothesis on $\pi$ is needed for this lemma.

**Use finite degree to obtain short valuation relations.** Let $d=[K:k(u)]$. The extension is finite because $K/k$ is finitely generated and $K/k(u)$ is algebraic. For $n=d+1$, any $n$ elements $x_j$ of $O$ are linearly dependent over $k(u)$. Linear independence over the coordinate algebra $k[u]$ would imply linear independence over its fraction field $k(u)$, so the same family is dependent over $k[u]$. This provides polynomial coefficients $P_j$, at least one nonzero, satisfying the relation above.
The lemma `dim` in [P.M45332 60–79](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L60-L79) applies `v040221` and obtains, for every such family, coefficients in the remaining variables satisfying

```math
\exists j\ (R_j\ne0),\qquad
v\!\left(\sum_jR_j(u_{l\ne i})x_j\right)\le v(u_i).
```

The constant $n$ depends on the field degree for the particular chosen basis. It need not be a single degree bound for every replacement of $u_i$.

**Finiteness of value intervals.** The value group of the valuation associated to the subring is equipped with a surjective valuation map. In [P.M45332 81–102](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L81-L102), suppose infinitely many values satisfy $v(u_i)<\gamma\le1$. Choose $n$ distinct such values and elements $x_j$ with precisely these values. The elements are integral, so the relation from `dim` applies. Among indices with $R_j\ne0$, choose an index $a$ with maximal $v(x_a)$. Each nonzero coefficient evaluation has valuation one, while every zero coefficient has valuation zero. Therefore $R_a(u_{l\ne i})x_a$ has strictly larger valuation than every other summand. The equality clause in the nonarchimedean sum lemma gives

```math
v\!\left(\sum_jR_j(u_{l\ne i})x_j\right)=v(x_a)>v(u_i).
```

This contradicts the relation bound. Thus the interval is finite.
Given an arbitrary $t\ne0$ with $v(t)<1$, first replace $u_i$ by $t$ using P.M80735 46–57 and repeat this argument for the replaced basis. This proves finiteness of $`\{\gamma:v(t)<\gamma\le1\}`$ for every such $t$; the use of replacement is essential to the quantifier in `w630540`.

**Principal ideals and a uniformizer.** Given a subset $T\subseteq O$ with a nonzero element $x$, [P.M45332 104–129](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L104-L129) chooses an element of maximal value in $T$. If $v(x)=1$, choose $x$. Otherwise restrict to elements with value at least $v(x)$: their values lie in a finite interval including its lower endpoint, so there is a maximum. For a nonzero ideal of $O$, apply this to its underlying set. An element of maximal value divides every element of the ideal inside $O$, by the valuation-ring divisibility criterion. Hence every nonzero ideal is principal, and the zero ideal is principal as well. Since the nonzero element $u_i$ is a nonunit, the ring is not a field. This proves the discrete-valuation-ring conclusion of `w630540`.
Apply the same maximum argument to the set of elements with valuation strictly less than one. The maximizing element is nonzero because its value is at least $v(u_i)>0$. It satisfies exactly the uniformizer predicate of P.M32657 24: nonzero, valuation less than one, and maximal value among all elements of value less than one. Replacement by this element preserves adaptedness. The proof of the additional Jacobian determinant bound (P.M32657 45 and P.M38759 95) in P.M80735 72–74 uses the earlier theorem P.M80735 9–17 and the one-dimensional valuation lemma there; the specialization argument uses neither that estimate nor a new derivation choice.

**A finite extension of the residual rational function field.** For a surjective local homomorphism $\varphi:O\to S$ over $k$, write $\bar u_j=\varphi(u_j)$ for $j\ne i$. Polynomial induction in [P.M45332 131–167](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M45332.lean#L131-L167) verifies that evaluating any polynomial in these residues is the image of its integral evaluation at the original tuple. Nonzero polynomials at the original remaining coordinates evaluate to units, which cannot map to zero. Hence the residues are algebraically independent over $k$.
Use the relation supplied by `dim` for $n=d+1$ integral elements. Its valuation is at most $v(u_i)<1$. If $S$ had an independent family of $n$ elements over $k(\bar u_{j\ne i})$, surjectivity would lift it to such integral elements $x_j$. Reduction of the relation gives

$$
\sum_j R_j(\bar u_{l\ne i})\varphi(x_j)=0.
$$

At least one coefficient is nonzero by the independence of the residues and the nonzero-polynomial condition on the relation. This contradicts the supposed independence. Thus $[S:k(\bar u_{j\ne i})]<n$, in particular this extension is finite.
The field generated by the residues is finitely generated over $k$, so $S/k$ is finitely generated as well, and algebraicity over that generated field upgrades the independent residue tuple to a transcendence basis. This proves the last clause of P.M32657 44–47 used in the specialization argument for both $O_F$ and $O$. See [reading relation, valuation and residue arguments](../../Edition/P/AdditionalResults/A/AdaptedBasesAndDiscreteValuations.lean) and [reading adapted-basis assembly](../../Edition/P/AdditionalResults/V/ValuationAdaptedBasisProperties.lean#L28-L82).

## Normalized places, residue maps and the ramification–inertia sum

The discrete-place machinery used in the tower valuation data has a separate normalization step.
An adapted basis, as above, can yield a discrete valuation ring without initially specifying a normalized valuation.
In [P.M73450 10–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M73450.lean#L10-L38) the places w877358, reading IndexSet, already have a surjective multiplicative valuation into $\mathbb Z^{\mathrm m0}$, the multiplicative integers with a zero adjoined.
Write $v(x)$ for the value and $o_v(x)$ for the integer order w877358.v121985.
For nonzero $x$ the relation is $v(x)=\exp(-o_v(x))$.
The order is assigned zero at the field element zero in the source, so the usual additive-valuation formulas at nonzero elements must not be applied indiscriminately to zero.
In particular the place ring $O_v$ consists of zero together with the nonzero elements of nonnegative order.
The value of every nonzero scalar from the base field $k$ is one.

The tower condition in [P.M34253 104–109](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M34253.lean#L104-L109) requests a finite selection of extensions with $2\le e\le e_0$, the ramification relation w070328 and a compatible residue map of prescribed degree. The degree identity below sums over *all* extensions of the place.
The valuation ring and reduction map used here appear in [P.M82773 717–729](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L717-L729).
The following lemmas explain why these are the correct quantities and give the sum over places in a finite separable extension.
They are not a further criterion for constructing adapted bases.
See [P.M82773 719–731](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L719-L731).

### Restricting a normalized place to a subfield

Let $\varphi:K\to L$ be a $k$-algebra embedding and let $w$ be a normalized place of $`L`$ over $k$.
The relation w070328 between $w$, a normalized place $v$ of $K$, and a natural number $e$ is

```math
e>0,\qquad
o_w(\varphi(a))=e\,o_v(a)\quad(a\in K).
```

It records the ramification index, so restriction is not in general equality of normalized orders.
Write $d(\varphi)=\dim_{\varphi(K)}L$, the source's growthRate with finrank convention.
The hypothesis $0<d(\varphi)$ implies finite dimensionality of $`L`$ over the field range of $\varphi$.
It is retained in the restriction existence theorem.

The first step w505952 in [P.M82773 733–766](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L733-L766) asserts that some element of the image of $K$ has nonzero order under $w$.
Suppose instead that all image elements have order zero.
Choose a uniformizer $\pi$ of $w$, with order one; it is nonzero.
It is integral over $\varphi(K)$ by finite dimensionality.
Its minimal polynomial over that field has nonzero constant coefficient, by integrality and $\pi\ne0$.
Every nonzero coefficient of the polynomial, mapped into $`L`$, has order zero by the assumed trivial restriction.
Here “order at least $n$” means $x=0$ or $o_w(x)\ge n$. This matters for vanishing terms since the assigned order of zero is zero.
All coefficients, including zero, satisfy the order bound at $n=0$.
In the relation obtained by evaluating the minimal polynomial at $\pi$, each positive-degree summand has order at least one.
The lower bound follows from multiplication of the order-bound predicates, and from $i+1\ge1$ for its positive powers.
Their finite sum also has order at least one by the valuation sum inequality.
The polynomial relation expresses the nonzero constant coefficient as the negative of that sum.
Negation retains the bound.
This would force the constant coefficient to have order at least one, contradicting its order zero.
Thus the restricted order is nontrivial.

Uniqueness w143867 in [P.M82773 768–793](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L768-L793) is proved before existence.
Suppose $(v,e)$ and $(v',e')$ both satisfy the ramification relation with $w$.
Evaluating their common equality on a uniformizer $\pi_v$ of $v$ gives

$$
e=e'o_{v'}(\pi_v).
$$

Evaluating on a uniformizer $\pi_{v'}$ of $v'$ similarly gives

```math
e'=e\,o_v(\pi_{v'}).
```

Since both indices are positive integers, the orders on the right are positive integers.
The first equation implies $e\ge e'$ and the second $e'\ge e$.
Hence $e=e'$.
Cancelling that nonzero integer in the relation for arbitrary $a$ gives $o_v(a)=o_{v'}(a)$.
For nonzero $a$ these orders determine the multiplicative values; at zero both valuations are zero.
Extensionality of normalized place objects yields $v=v'$.
This proof uses normalization of both orders, not only the fact that they give the same valuation ring.

The construction w286440 in [P.M82773 795–857](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L795-L857) assumes $e>0$ and a witness $b\in K$ with $o_w(\varphi(b))=e$, and that $e$ divides $o_w(\varphi(a))$ for every $a\in K$.
Define a new multiplicative valuation by

$$
V(a)=
\begin{cases}
0,&a=0,\\
\exp(-o_w(\varphi(a))/e),&a\ne0.
\end{cases}
$$

The quotient in this definition is exact integer division.
The witness $b$ is nonzero since zero has assigned order zero.
For nonzero products, the order-addition formula and divisibility by $e$ give $V(ab)=V(a)V(b)$.
Products with zero are handled directly by the first clause of the definition.
The image of one has order zero, so $V(1)=1$.
For the sum inequality first handle zero summands and zero sum separately.
For nonzero $a,c,a+c$, the order inequality in $`L`$ gives

```math
\min\{o_w(\varphi(a)),o_w(\varphi(c))\}
\le o_w(\varphi(a+c)).
```

Division by the positive $e$ preserves this inequality.
Taking the exponential of the negated quotient converts it to the required multiplicative valuation inequality.
The base scalar condition follows from commutation of $\varphi$ with the embeddings of $k$ and the base scalar condition for $w$.

Surjectivity is an essential further check.
The value zero is obtained at zero.
Given a nonzero target value $z$, the element $b^{-\log z}$ maps to $z$:
the order of its image under $\varphi$ is $-e\log z$ by the integer-power formula.
Thus the new valuation is surjective and defines a normalized place $v$.
Its order is $o_w(\varphi(a))/e$ for every nonzero $a$, with the designated zero convention for $a=0$.
This proves the required ramification relation.

For the existence theorem w171239 in [P.M82773 859–894](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L859-L894), choose the smallest positive natural number $e$ attained by $o_w(\varphi(b))$.
A positive order exists by w505952: if the nonzero order it supplies is negative, invert the corresponding element.
Minimality of $e$ proves the divisibility hypothesis of w286440.
For nonzero $a$, consider

$$
c=a b^{-\lfloor o_w(\varphi(a))/e\rfloor},
$$

where the quotient is the integer Euclidean quotient by positive $e$.
Its order after embedding is the remainder of $o_w(\varphi(a))$ modulo $e$.
That remainder is nonnegative and strictly less than $e$.
If positive, it would contradict the choice of $e$.
Thus it is zero; the zero field element also has order divisible by $e$.
Apply w286440 and then the uniqueness lemma to get the unique pair $(v,e)$.
The statement does not choose an arbitrary scaling of the restricted valuation.
See [reading restriction and uniqueness](../../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L735-L901).

### Integral elements and the induced map on residues

In [P.M82773 895–938](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L895-L938), w321903 expresses membership in the place ring using the zero-or-nonnegative-order condition.
For a ramification relation with $e>0$, injectivity of $\varphi$ and the order scaling show that

$$
\varphi(a)\in O_w\quad\Longleftrightarrow\quad a\in O_v.
$$

The same reasoning with strict positivity for nonzero elements shows that the maximal ideal of the smaller valuation ring is the contraction of the larger maximal ideal.
The source constructs the restricted ring map $O_v\to O_w$ using the forward membership implication.
To prove that it is a local homomorphism, let the image of $a\in O_v$ have a multiplicative inverse in $O_w$.
Then $a\ne0$.
The inverse in $`L`$ equals $\varphi(a^{-1})$ by the field homomorphism laws.
Reflection of membership in the valuation ring puts $a^{-1}$ in $O_v$.
Hence $a$ is a unit in $O_v$, proving the local-homomorphism condition.

The residue field $\kappa(v)$ is a $k$-algebra by the map of $k$ into $O_v$ and reduction.
The scalar images lie in the ring: zero does, and every nonzero scalar has value one.
The source's function v040221 on all of $K$ is reduction for elements of $O_v$ and zero for elements outside $O_v$.
It is not asserted to be a field homomorphism on all of $K$.
Denote it by $\operatorname{red}_v$.
The residue-field map of the local homomorphism is a $k$-algebra embedding $\psi:\kappa(v)\to\kappa(w)$.
Compatibility with the base field follows by computing on the residues of the scalar images.
For $a\in O_v$, compatibility of the residue maps gives

$$
\psi(\operatorname{red}_v(a))=\operatorname{red}_w(\varphi(a)).
$$

For $a\notin O_v$, membership reflection puts $\varphi(a)$ outside $O_w$ as well, and both sides are zero by the convention defining reduction.
This is exactly the all-elements compatibility in w802534; it is the property used in the subsequent inertia-degree condition.
See [reading residue map construction](../../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L902-L945).

### Recovering the normalized valuation from its valuation ring

The next passage, w748488 in [P.M82773 1099–1144](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1099-L1144), treats two surjective valuations into $\mathbb Z^{\mathrm m0}$ on the same field.
If their valuation subrings agree, valuation equivalence gives agreement of all comparisons of values.
The aim is equality of the actual functions, which does not follow from equivalence without normalization.

Choose $\pi_1,\pi_2$ whose values under the respective valuations are $\exp(1)$.
Both have value strictly greater than one under both valuations, by equivalence.
Any value greater than one in the multiplicative integer group is at least $\exp(1)$.
Thus $v_1(\pi_1)\le v_1(\pi_2)$.
Transfer this comparison by equivalence to get $v_2(\pi_1)\le v_2(\pi_2)=\exp(1)$.
The reverse bound follows since $v_2(\pi_1)>1$.
It follows that $v_2(\pi_1)=\exp(1)$.
For nonzero $x$, put $n=\log v_1(x)$.
The value under $v_1$ of $x(\pi_1^n)^{-1}$ equals one.
The two comparisons giving equality with the value of one transfer to $v_2$, so this element has value one under $v_2$ too.
Since the valuations agree on $\pi_1$, multiplication gives

$$
v_2(x)=\exp(n)=v_1(x).
$$

The zero element is a separate immediate case.
Notice the use of a value $\exp(1)$ in this comparison proof, in contrast to a uniformizer of order one which has value $\exp(-1)$.

In w820517, [P.M82773 1147–1168](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1147-L1168), a unit of $O_v$ has value one because both it and its inverse have values at most one and their product has value one.
Conversely, if an integral element has value one, it is nonzero and its field inverse also has value one.
The field inverse therefore lies in $O_v$ and gives a unit witness.
This proves the unit criterion without reference to a chosen generator of the maximal ideal.

Theorem w261507 in [P.M82773 1171–1229](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1171-L1229) then establishes that $O_v$ is a discrete valuation ring.
Surjectivity supplies a nonzero $\pi$ with value $\exp(-1)$, hence order one and membership in the place ring.
It is not a unit by the preceding criterion.
If $\pi=ab$ with $a,b\in O_v$, the two factors are nonzero.
Their integer orders are nonnegative and sum to one.
One of the orders must be zero, so one of the factors is a unit.
Thus $\pi$ is irreducible.
For any nonzero $x\in O_v$, let $n=o_v(x)$, a nonnegative integer.
The ratio $x/\pi^n$ is nonzero and has order zero, hence value one.
It belongs to $O_v$ and is a unit.
The resulting factorization $x=u\pi^n$ is exactly the unit-times-power condition of the DVR criterion invoked by the source.
No assumption of Noetherianity of the valuation ring is made before applying that criterion.
In particular the ring is not a field and its maximal ideal is nonzero, by w521298.

For a height-one prime $p$ of this ring, the associated normalized valuation equals $v$.
Indeed the prime-localized valuation ring contains $O_v$.
It is proper since the height-one valuation is nontrivial.
An overring of a rank-one valuation ring that is a proper valuation ring must equal it, by the valuation-subring equality lemma used in w926566.
The two valuations are surjective and their subrings agree.
Apply w748488 to obtain equality of the valuations themselves.
See [reading normalized equality and DVR construction](../../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L1106-L1257).

### Places above a given place and height-one primes

Fix an extension $L/K$ over $k$ and a place $v$ of $K$.
Let $S$ be a Dedekind domain realizing the integral closure of $O_v$ in $`L`$, with fraction field $`L`$ and the compatible algebra structures in the source.
For a place $w$ of $`L`$ lying above $v$ with ramification index $e$, w689151 in [P.M82773 1251–1274](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1251-L1274) gives both weak and strict comparison with one:

$$
v(a)\le1\Longleftrightarrow w(a)\le1,\qquad
v(a)<1\Longleftrightarrow w(a)<1.
$$

The element on the right is the image of $a$ in $`L`$.
The proof translates to the zero-or-order conditions and uses positivity of $e$ to preserve nonnegativity and strict positivity.
This is the valuation form of the two ring and maximal-ideal comparisons.

In w151543, [P.M82773 1276–1296](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1276-L1296), any height-one prime $P$ of $S$ supplies a normalized valuation $P.\mathrm{valuation}$ of $`L`$.
Its surjectivity is the height-one-prime valuation theorem.
To make it a place over $k$, check the base scalar condition.
For $c\ne0$ in $k$, both $c$ and $c^{-1}$ come from $O_v$ and therefore from $S$.
The height-one valuation of each is at most one.
Their product has value one, so each has value one.
Thus the height-one valuation defines a place over $k$ with exactly the prescribed normalized valuation.

The converse correspondence w447767 in [P.M82773 1298–1372](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1298-L1372) starts with $w$ and a ramification relation over $v$.
The inclusion $O_v\to O_w$ follows from the weak comparison.
Every element $s\in S$ is integral over $O_v$.
Map its integral relation into $O_w$ using that inclusion and the compatible field maps.
The image of $s$ in $`L`$ is integral over $O_w$.
Since a valuation subring is integrally closed, the image belongs to $O_w$.
Hence there is a restricted ring map $\sigma:S\to O_w$.

Take the inverse image $P$ of the maximal ideal of $O_w$ under $\sigma$.
It is prime and has the membership description

$$
s\in P\Longleftrightarrow w(s)<1.
$$

Here the equivalence with the maximal ideal uses equality of strict comparisons for a valuation and the associated valuation-subring valuation.
To see that $P$ is nonzero, take a uniformizer of $v$ in $O_v$.
Its image in $S$ has value strictly less than one in $`L`$ by the strict comparison.
It therefore belongs to $P$.
That image cannot be zero because its composite image in $`L`$ is the nonzero uniformizer embedded from $K$.
So $P$ defines a height-one prime of the Dedekind domain.
For every $a\in O_v$, its image belongs to $P$ precisely when its value under $w$ is strictly less than one.
The strict comparison says this is equivalent to membership in the maximal ideal of $O_v$.
This proves that $P$ lies over that maximal ideal.

The localized valuation ring $S_P$ is contained in $O_w$.
Represent an element of $S_P$ by $a/s$ with $a\in S$, $s\notin P$.
Both images have value at most one, and avoidance of $P$ makes $w(s)=1$.
Thus the ratio has value at most one and belongs to $O_w$.
The place ring $O_w$ is proper because the inverse of its uniformizer does not lie in it.
The same valuation-subring equality lemma as above now gives equality of $S_P$ and $O_w$.
Both corresponding normalized valuations are surjective.
Apply w748488 to identify $w$ with $P.\mathrm{valuation}$ as functions on $`L`$.
This proves the converse prime correspondence without assuming that a normalized valuation is determined by a field embedding alone.
See [reading the prime-over-place correspondence](../../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L1258-L1379).

### Identifying ramification and inertia with the indices of the integral closure

For a height-one prime $P$ above the maximal ideal $p$ of $O_v$, suppose that $w$ is its normalized valuation.
The theorem w688545 in [P.M82773 1374–1390](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1374-L1390) applies the Dedekind-domain valuation formula for a prime lying above $p$.
The base height-one valuation equals $v$ by w926566.
The ramification index of $P$ over $p$ is positive, by the nonzero-prime and lies-over hypotheses.
Taking integer orders in the multiplicative valuation formula gives

$$
o_w(a)=e(P/p)o_v(a)\qquad(a\in K).
$$

Thus the ramification relation holds with the actual ideal-theoretic index.

In w754989, [P.M82773 1392–1469](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1392-L1469), let $\psi:\kappa(v)\to\kappa(w)$ be any compatible $k$-algebra embedding as in the residue construction.
The desired equality is

$$
d(\psi)=f(P/p),
$$

where the right side is the inertia degree of the ideal extension.
First map $S$ to $O_w$ by inclusion and then reduce modulo the maximal ideal.
The resulting ring map vanishes on $P$, since elements of $P$ have value less than one under $P.\mathrm{valuation}=w$.
It induces a ring map

$$
j_0:S/P\longrightarrow\kappa(w).
$$

The domain is a field, since a height-one prime in the Dedekind domain is maximal, so the map is injective.
For surjectivity, choose an integral lift $y\in O_w$ of a given residue.
Membership in $O_w$ is the condition that the prime valuation of $y$ is at most one.
The localization theorem for the prime supplies $n,d\in S$ with $d\notin P$ and $n=yd$ after inclusion into $`L`$.
The reduction of $d$ is nonzero by the prime membership criterion.
Consequently the reduction of $y$ is the image under $j_0$ of $(n\bmod P)(d\bmod P)^{-1}$.
This proves surjectivity and gives a field isomorphism $j:S/P\simeq\kappa(w)$.

Similarly the injection $\psi$ gives an isomorphism $i:\kappa(v)\simeq\psi(\kappa(v))$ onto its field range.
These two field isomorphisms intertwine the maps from the base residue field into the two upper residue fields.
To check the compatibility, represent an element of $O_v/p$ by $a\in O_v$.
Its image under $\psi$ is the residue of its image in $O_w$ by the all-elements compatibility hypothesis.
The ideal lies-over quotient formula says that its image in $S/P$ is the class of the image of $a$ in $S$.
Applying $j$ gives the same residue in $\kappa(w)$.
This is the commutative square needed for invariance of finrank under the two field equivalences.
The definition of inertia degree in terms of the quotient-field extension and the definition of $d(\psi)$ now give the equality.
It is obtained for every compatible residue embedding; the theorem does not choose a degree that depends on a particular representation of the map.
See [reading ramification and residue degree](../../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L1381-L1476).

### Summing over the finite family of extensions

The final finite-extension theorem w160785 in [P.M82773 1471–1552](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1471-L1552) assumes $L/K$ finite-dimensional and separable.
Start with the DVR structure of $O_v$.
Its integral closure $S$ in $`L`$ is a Dedekind domain, with fraction field $`L`$ and finite torsion-free module structure over $O_v$, by the finite separable integral-closure theorems.
The base maximal ideal $p$ is nonzero by w521298.
The Dedekind-domain ramification–inertia theorem therefore applies:

$$
\sum_{P\mid p}e(P/p)f(P/p)=[L:K].
$$

The source takes the finite set of primes over $p$ supplied by primesOverFinset.
Each such prime is nonzero since its contraction is $p\ne0$.
It may thus be treated as a height-one prime of $S$.

Choose for every height-one prime $P$ the normalized place $W(P)$ supplied by w151543.
The map $W$ is injective, because distinct height-one primes have distinct normalized prime valuations.
The finite set $\mathcal S$ of places is the image of the finite primes-over set under this map.
To define indices on the entire type of places, the source assigns to $w$ the ideal of its unique preimage under $W$ if that preimage exists, and the zero ideal otherwise.
On $W(P)$ this assignment returns exactly $P$, by injectivity.
Define $e(w),f(w)$ using the ramification and inertia indices of this assigned ideal.
The values outside $\mathcal S$ play no role in the sum.

If a place $w$ satisfies the ramification relation with $v$ for some $e'$, the converse prime correspondence gives $P$ lying above $p$ with $w=W(P)$.
This implies $w\in\mathcal S$.
Both $e'$ and the ideal ramification index give the order of the embedded base uniformizer, whose order under $v$ is one.
Hence $e'=e(w)$.
Conversely, for $w\in\mathcal S$, the corresponding prime is above $p$, and w688545 verifies the ramification relation at $e(w)$.
This proves the equivalence characterizing all extensions and their indices.
The inertia lemma w754989 identifies $f(w)$ with $d(\psi)$ for any compatible residue map, and positivity of the ideal inertia index gives $f(w)>0$.
Finally the sum over the image $\mathcal S$ equals the sum over the primes above $p$ by injectivity of the prime-to-place map.
The Dedekind-domain equality proves

$$
\sum_{w\in\mathcal S}e(w)f(w)=[L:K].
$$

This is equality, not merely the fundamental inequality, under the specific finite-dimensional separable hypotheses.
The separate residue-map existence result ensures that these inertia degrees are realized by compatible residue embeddings.

The theorem w794760 in [P.M82773 1554–1584](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M82773.lean#L1554-L1584) rewrites the result for a general $k$-algebra embedding $\varphi:K\to L$ with $d(\varphi)>0$ and separability over $\varphi(K)$.
Equip $`L`$ with the $K$-algebra structure from $\varphi$.
The scalar tower over $k$ follows from the base-field commutation property of $\varphi$.
The field $K$ is isomorphic to $\varphi(K)$ by the embedding, restricted to its image.
This isomorphism intertwines the new structure map $K\to L$ with inclusion of the field range into $`L`$.
Invariance of finrank and separability under these field equivalences gives

$$
[L:K]=d(\varphi),\qquad L/K\text{ separable}.
$$

The positive finrank implies finite dimensionality.
Apply w160785 to this algebra structure and identify its structural algebra homomorphism with $\varphi$.
The same finite family, indices, and compatible-residue-degree condition now yield the sum $d(\varphi)$.
This is the form of the result usable for the inclusions of successive intermediate fields in the tower.
See [reading the finite ramification–inertia sum](../../Edition/P/AdditionalResults/P/PlacesValuationsAndZeroDensity.lean#L1478-L1591).

---

Previous · [Bounded charts and adapted places](BoundedCharts.md)

Next · [Lifting residue sections](ResidueSections.md)
