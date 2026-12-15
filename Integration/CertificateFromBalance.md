# From harmonic balance to a homogeneous certificate

Reading note for [issue #2](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/2). Original mathematics: Alpöge–Anonymous–Claude, project 11 ([MIT source and verification](https://math.mit.edu/~drew/alpoge-anon-claude/)). Reading edition: Cinna Davis and GPT Astra ([itsdavis.com](https://itsdavis.com/)). This note follows reading-edition revision [`ec548456`](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/commit/ec54845690a641605dbc5668ef9a70c28fd951f2). Original Lean passages were read from the [pinned public source mirror](https://github.com/Deicyde/alpoge-dec14/tree/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src). The SHA-256 and newline counts of 18 relevant mirror files agree with the reading edition’s archive-derived source inventory (see verification table). A subsequent [direct archive-content check](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/2#issuecomment-7718757337) compared every Lean file in the supplied uncompressed parts 10 and 11 against the inventory. The original gzip byte streams for both parts were subsequently downloaded from MIT and matched the published SHA-256 checksums in [fork CI](https://github.com/555tery/alpoge-lean-deobfuscated/actions/runs/49431195614/job/152156487063). The [archive lookup and verification instructions](../CONTRIBUTING.md#trace-the-mathematics) describe how to reproduce the check directly from MIT's archives.

## 1. The precise implication

The coefficient field is $K=\overline{\mathbb F_p}$ (Lean: `AlgebraicClosure (ZMod p)`). The prime field $\mathbb F_p$ has $p$ elements; $K$ is infinite. For fixed $r,m,D,N,\kappa\in\mathbb N$ and every prime $p>\max(r,\kappa)$, the certificate assertion asks for a nonzero homogeneous binary polynomial $h\in K[X,Y]$ of degree $\delta\le\kappa$ such that

$$\operatorname{lift}_m(h)\in C_{p,r,m,D,N}\cdot W_\delta.$$

Here $W_s$ is the submodule of polynomials of normalized total Witt weight at most $s$; $C$ is the certificate space defined in §3. A product of submodules means the linear span of products, not necessarily a single product of two elements. No evaluation of h at an integer point is required at this step.

The hypothesis of `CertificateFromBalance` is the harmonic inequality with $q=3$, $T>0$ and $m,i,N\ge1$:

$$3(D+i)+3m e^{-D/T}\left(-T\log(1-e^{-i/T})+\frac{T}{i}\right)\le N+TH_m-2,$$

where $H_m=\sum_{j=1}^m 1/j$. Its conclusion is the certificate assertion above with

$$\kappa=(2m+4)N(2m)!(N+1)^{2m}.$$

This is `certificateDegreeBound 2 m N`. In the general bound the first argument is the number of slots, so the 2 here is unrelated to r, the number of power factors used later in the abc argument.

Sources: P.M41697:48–53 ([Predicates.lean](Predicates.lean#L119-L129)); P.M18430:5 ([Size.lean](../RationalAbc/Size.lean#L17-L18)); P.M82031:11–13 ([Harmonic.lean](../RationalAbc/Harmonic.lean#L18-L22)).

## 2. Two different existence theorems

The original call is directly visible at [P.M51623:25–30](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51623.lean#L25-L30):

```lean
w403962.w233010.w854193.w473868 w286904.w199459 w846084.elim
```

The first argument is `w439130.w286904.w199459 : w506519` ([P.M29792:21–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M29792.lean#L21-L22)), the first projection of `v357201`. The second is `w439130.w846084.elim : w711835` ([P.M85002:32–40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M85002.lean#L32-L40)), the second projection of its own `v357201`. Both are imported through [P.M95433:8–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M95433.lean#L8-L9). The target `w265599` is defined in [P.M41697:110](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L110) and re-exported into the namespace of `w473868` in [P.M46214:3–9](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M46214.lean#L3-L9). In the reading edition this is `certificate_of_elimination Auxiliary.auxiliary_polynomial Elimination.eliminate` ([Integration/RationalAbc.lean](RationalAbc.lean#L53-L55)).

**Auxiliary polynomial (dimension).** The predicate `w439130.w286904.w506519` (P.M53904:56–59) supplies a nonzero polynomial $P$ on two slots of $m+1$ Witt coordinates, having exact normalized weight $N$, slot weights at most $N-D-i$, and the required vanishing conditions with threshold $(e-1)D$ for each $v\in\operatorname{Fin}(3)$ and $e$ not divisible by $p$. The harmonic inequality is a sufficient numerical hypothesis for this construction. The source uses a **weighted** kernel criterion, not an unweighted inequality between the numbers of equations and unknowns. Here are the details.

For $\alpha\in\mathbb N^m$, write

$$S(\alpha)=\sum_{j=1}^m p^j\alpha_j,\qquad L(\alpha)=\sum_{j=1}^m j p^j\alpha_j,\qquad y=\exp(-1/(Tp^m))\in(0,1).$$

The columns (candidate coefficients of exact weight $N$) are indexed by

$$A=\{(c,\alpha,\beta):c+S(\alpha)+S(\beta)\le Np^m\}.$$

The remaining level-zero exponent is $Np^m-c-S(\alpha)-S(\beta)$. There are two types of constraint rows:

$$B=\{(c,\alpha,\beta):c+S(\alpha)<(D+i)p^m\},$$

$$E=\{((k,c),\alpha,\beta):Dp^m+(k+2)(ip^m+c)<S(\alpha)\}.$$

There are $q$ copies, one for each change of coordinates. All free indices are nonnegative integers. Each column or row has weight $y^{L(\alpha)+L(\beta)}$. See [P.M82031:7–13](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M82031.lean#L7-L13) and [P.M82031:27–42](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M82031.lean#L27-L42). The constraints are coefficient extractions after the linear change of Witt variables or its composition with a power substitution ([P.M66244:125–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M66244.lean#L125-L143)).

The harmonic estimate enters the strict inequality

$$q\left(\sum_{b\in B} y^{L(\alpha_b)+L(\beta_b)}+\sum_{e\in E} y^{L(\alpha_e)+L(\beta_e)}\right)<\sum_{a\in A}y^{L(\alpha_a)+L(\beta_a)}.$$

This is `w430389` in [P.M82031:33–36](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M82031.lean#L33-L36), obtained by `w307041` in [P.M74503:162–189](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M74503.lean#L162-L189) from the weighted mean and tail bounds. The strict inequality is preserved when the rows are combined into their disjoint sum ([P.M66244:145–152](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M66244.lean#L145-L152)). The support-control theorem `w702281` guarantees that a nonzero matrix entry in row b and column a implies L(row)≤L(column), so the row's positive weight is at least the column's ([P.M66244:154–166](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M66244.lean#L154-L166)).

For completeness, the weighted kernel principle follows by a determinant argument. If this matrix with finitely many columns were injective, some finite selection of as many rows as columns would have a nonzero square minor (the rows span the full dual). A nonzero term in its determinant supplies a bijection matching every column to a distinct row with nonzero matrix entry. Each matched row has weight at least that of its column. Summing gives total row weight at least total column weight, contradicting the displayed strict inequality. Thus the coefficient map has a nonzero kernel, even though the indexing sets of rows can be infinite. This explains the use of `w548559.w701961` at [P.M66244:282–303](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M66244.lean#L282-L303). The proof reconstructs the nonzero polynomial from that kernel; support preservation establishes exact weight and the desired transformed support restrictions. The support-to-divisibility and derivative-loss steps then give the three families of vanishing conditions. The latter composition is explicit in [P.M53904:61–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M53904.lean#L61-L70). This determinant argument is a separate explanatory argument for the kernel criterion, not a translation of `w548559.w701961` or a replacement for the upstream analytic proof of the weighted inequality.

The first projection of the assembly in P.M29792:16–22 provides this auxiliary polynomial. The [standalone proof](../RationalAbc/Auxiliary.lean) derives it from the support, divisibility and derivative estimates. The second projection (24–25) has an additional elimination hypothesis and is not the first argument of the abc certificate construction. See [AuxiliaryPolynomial.lean](AuxiliaryPolynomial.lean#L42-L77), especially the inputs `w307041` (P.M74503:162, weighted dimension count) and `w154520` (P.M66244:282, existence with support conditions), assembled by `w278427` (P.M53904:65–70).

**Elimination (algebra).** The predicate `w439130.w846084.w711835` (P.M18430:34–39) takes a nonzero auxiliary polynomial of the prescribed exact weight. Its specialization to two slots gives a nonzero homogeneous binary form h with δ≤κ, together with a derivative-ideal membership statement for its lift. It eliminates the higher Witt coordinates; this is not part of the dimension estimate. More precisely, the output of `w142816` is membership in the derivative ideal `w652669 p (2*(s*m)+1+s) Q`, where s is the number of slots ([P.M18430:34–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M18430.lean#L34-L39)); `w652669` is the ideal generated by derivatives of index weight at most its bound ([P.M28689:14](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M28689.lean#L14)). Elimination first removes the higher coordinates with a determinant/ideal-power construction. In the algebraically closed case `w025775`, the factor `(s*m)! (N+1)^(s*m)` controls the size of an intermediate polynomial and the factor `(s*(m+1)+2) N` enters its normalized weight bound ([P.M04806:26–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M04806.lean#L26-L61)). It extracts a nonzero homogeneous component supported at level zero, then applies the level-zero derivative step to obtain an actual Frobenius lift, with the total derivative bound `2*(s*m)+1+s` ([P.M04806:62–101](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M04806.lean#L62-L101)). The general theorem descends by taking a K-linear functional on the algebraic closure which is nonzero on a chosen nonzero coefficient of h; homogeneity, the degree bound and derivative-ideal membership survive ([P.M63074:99–120](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M63074.lean#L99-L120)). The assembly in P.M85002:32–40 supplies elimination as its second projection. See [Elimination.lean](Elimination.lean#L57-L108): `w657301` (P.M78287:185), `w820782` (P.M21694:88), `w510258` (P.M26972:151), `w025775` (P.M04806:26), and `w966926` (P.M63074:99).

The formula defining κ and the derivative budget are fixed before elimination; the outputs are h, its degree δ≤κ, and derivative-ideal membership with that budget. Exact weight N and nonzeroness of P are inputs. The general theorem also requires N≥1, γ≤N and characteristic p; here γ=N. The condition κ<p is passed to elimination; r<p is used in the vanishing transfer below.

## 3. Why the derivatives remain admissible

Let $w(I)$ denote the normalized index weight of the Witt derivative $\partial_I$. At depth $m+1$ the coordinate at level $j$ has weight $p^{j-m}$. The lift of a monomial $X^uY^v$ substitutes the $p^m$-th powers of the two level-zero variables, so its total normalized weight is $u+v$. Hence a homogeneous $h$ of ordinary degree $\delta$ lifts to a polynomial of exact weight $\delta$. The Witt derivative is coefficient extraction from the Witt-addition pullback; it is not ordinary repeated differentiation divided by factorials ([WittCoordinates.lean](WittCoordinates.lean#L49-L69), [derivative definition](WittCoordinates.lean#L99-L109)).

For each $v\in\operatorname{Fin}(3)$ and $1\le e\le r$, the certificate space $C$ imposes the following three requirements:

- total weight at most $N$;
- each of the two slot weights at most $N-D$;
- vanishing threshold at least $(e-1)D-(e+m+1)(4m+3)$.

These are exactly the intersection conditions of [P.M41697:36–38](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L36-L38) ([Predicates.lean](Predicates.lean#L92-L101)). We claim that every ∂_I P with w(I)≤4m+3 belongs to C. The total and slot weights do not increase on differentiation, and N−D−i≤N−D. For the third condition, 1≤e≤r<p implies p∤e, so the auxiliary polynomial's vanishing hypothesis applies. The derivative estimate gives a threshold at least

$$(e-1)D-(e+m+1)w(I)\ge(e-1)D-(e+m+1)(4m+3).$$

The inequality follows from e+m+1≥0. Vanishing subspaces are antitone in the required threshold: if g'≤g then membership at threshold g implies membership at g'. Thus the derivative meets all three conditions. This is the helper pair `w294671` and `w322377` in [P.M58921:10–39](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M58921.lean#L10-L39) ([Construction.lean](../RationalAbc/Certificates/Construction.lean#L76-L116)). This argument works in characteristic $p$.

## 4. The span inclusion completing P.M58921:41–50

The elimination specialization has derivative budget $2(2m)+1+2=4m+3$. It initially yields **ideal** membership; the exact-weight property of P and lift(h) allows `w202732` to convert this into membership in a bounded derivative-product span. In [P.M58921:43–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M58921.lean#L43-L50), `w952297` supplies exact weight δ for the lift ([P.M58801:56–61](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M58801.lean#L56-L61)), and `w202732` supplies a span of terms (∂_I P)A with w(I)≤4m+3 and A∈W_δ. Thus the bounded multiplier condition is not an additional claim of the elimination theorem alone. Each first factor is in C by §3. Each second factor already meets the multiplier-weight requirement. The submodule C·W_δ contains each product and hence the whole span. Consequently it contains lift_m(h).

The [last step of Construction.lean](../RationalAbc/Certificates/Construction.lean#L118-L134) uses `Submodule.span_le` and `Submodule.mul_mem_mul` to prove `w403962.w233010.w854193.w265599`. Elimination gives the nonzero, homogeneous and degree conditions on $h$. Together with the span inclusion they prove `HasCertificate` and hence `CertificateFromBalance` given the two existence theorems.

## 5. Source map and boundaries

| Original module | Lines | Role |
| --- | --- | --- |
| P.M51623 | 27 | Call to w473868 (issue's anchor) |
| P.M58921 | 10–18, 20–39, 41–50 | Monotonicity, derivative transfer, final certificate |
| P.M41697 | 36–38, 48–53, 110 | Space, certificate, balance, assembly implication |
| P.M53904 | 56–59, 65–70 | Auxiliary polynomial predicate and assembly |
| P.M29792 | 16–25 | Supplies auxiliary polynomial |
| P.M74503 | 162 | Weighted dimension estimate |
| P.M66244 | 282 | Existence with support |
| P.M18430 | 5, 34–39 | Degree bound and elimination predicate |
| P.M85002 | 32–40 | Supplies elimination |

The exact call and the two argument declarations were checked directly in [P.M51623:27](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51623.lean#L27), [P.M29792:21–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M29792.lean#L21-L22), and [P.M85002:40](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M85002.lean#L40). The [import inventory](../data/rational-abc-imports.tsv) independently corroborates the module path. The finite prime field and its algebraic closure are explicit in [P.M13756:18–20](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M13756.lean#L18-L20). The bound is exactly `w858573` in [P.M18430:5](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M18430.lean#L5) and its binary specialization in [P.M41697:48–53](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean#L48-L53).

The [standalone construction](../RationalAbc/Certificates.lean#L24-L28) now supplies the auxiliary polynomial and fixes the certificate predicate to [`homogeneousCertificate`](../RationalAbc/Certificates/Construction.lean#L60-L67), corresponding to `w838412`. The [conditional theorem](../RationalAbc.lean#L33-L42) still assumes elimination, the radical bound and uniform prime selection. Its vanishing predicate remains a parameter. The full integration still depends on untranslated upstream lemmas and has not been compiled.

In the next stage, the certificate gives membership of the fixed polynomial `(Y(X+Y))^(2κ+1)`. The proof needs this polynomial to evaluate to a nonzero value at primes avoiding bc ([SecondStage.lean](SecondStage.lean#L78-L163), [issue #3](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/3)).

## Verification status

The following 18 mirror files were fetched as bytes; each SHA-256 digest and newline count matches the entry for `project-11` in the pinned [source-files.tsv.gz](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/ec54845690a641605dbc5668ef9a70c28fd951f2/data/source-files.tsv.gz) inventory. A subsequent direct check of the supplied uncompressed TAR files also matched all Lean-file inventory rows for both parts (7,394 in part 10 and 6,360 in part 11, including all 18 modules below). See the [verification report](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/2#issuecomment-7718757337) for the reproducible row digests and scope. The inventory comparison covers Lean files only. Separately, [archive CI](https://github.com/555tery/alpoge-lean-deobfuscated/actions/runs/49431195614/job/152156487063) downloaded both original gzip archives directly from MIT and ran `sha256sum -c` against their entries in `data/tarballs.sha256` at revision `5998578`: both returned `OK`.

| Module | Lines | SHA-256 |
| --- | ---: | --- |
| [P.M51623](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M51623.lean) | 42 | `602ecf310a7e6cc3caf6a8f92df317eba14d51baa7ed9985efcfe3abf702bec6` |
| [P.M58921](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M58921.lean) | 52 | `cdc4579050f1c00f9d86b10ad7bd4fe71ef595de3e6e8e3a0ab3ed9e70cad34c` |
| [P.M41697](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41697.lean) | 117 | `3d5af76f9d57ba37ed7ab87ff828be5458a8996d0226308ce559e8765bece6aa` |
| [P.M53904](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M53904.lean) | 72 | `92a03d086f987fbf868debcaffda35828c9d73cad6c594e45dad4e42475f08bf` |
| [P.M18430](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M18430.lean) | 47 | `8e308a60bf5fddef09c6e6ce28c7c0a7549a541387cf8db7e655dc579b02b467` |
| [P.M95433](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M95433.lean) | 34 | `7c99c663a5606dbc945bc673fbb5264ef466e688cecb34c7e1736f61e8a1cf86` |
| [P.M29792](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M29792.lean) | 27 | `edb9c963eba5df99dfaa72218748de6860939cc9edbbc5691f6ab3d5188a0102` |
| [P.M85002](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M85002.lean) | 42 | `76b090861b18a034a520426fa533f85b60099c95a68a7ebc54acb374aad6d733` |
| [P.M13756](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M13756.lean) | 334 | `68a9e2c50f76ccd3e6a5b9b7f245ed5b71e589019b6ee9da23acaca8412586fb` |
| [P.M46214](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M46214.lean) | 9 | `56e269dc232d42b491a0074434c120579a6dcd225be652b4da1e6bb7ac47219f` |
| [P.M74503](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M74503.lean) | 191 | `9a1262592c90546db29e195a624fc1eb4100a8ba404b15040611c3a921a3ecbd` |
| [P.M66244](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M66244.lean) | 305 | `eb8208afab32db22df1cb281657b22aa38e9777923f7fa59d180d276660462d9` |
| [P.M82031](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M82031.lean) | 44 | `d27104291382031e5532b33d6bea76fda168aa0b816ab672ec041d60d8391ad2` |
| [P.M58801](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M58801.lean) | 162 | `d8f81b10bd4a27eab035d84a0e89823bf6a5e4e9deeaa4fa2dcc7c1c7d6a2af0` |
| [P.M28689](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M28689.lean) | 66 | `0e3e36e48e45da70a8e8aa7544a0cf156cb69eb74607e7c88271f91188566b57` |
| [P.M04806](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M04806.lean) | 103 | `0d77c7c6b73426746928e63e7c12b7e541946f0341e8d87c0b6f60405f010794` |
| [P.M63074](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M63074.lean) | 122 | `fcfa3dd113c66403826fce72c90685b591b7388ae0e445133ae3254aaa42ed1a` |
| [P.M21694](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M21694.lean) | 103 | `55ed6a6ab8e752df4a6152fac0d7c03d671cadf21452abc9f1039806f8d85606` |

The scope of this note is issue #2: original call and both argument declarations, the analytic-to-algebraic transition, field, explicit degree bound, and separation of hypotheses and conclusions. This is a documentation-only contribution; no Lean declarations, axioms, or placeholders have changed. No Lean build is claimed for this documentation-only change. At revision `5998578`, [repository CI](https://github.com/555tery/alpoge-lean-deobfuscated/actions/runs/49431195614/job/152156486547) passed `python3 scripts/routes.py --update`, confirmed no change to `Edition/STATUS.md`, and passed `python3 scripts/edition.py --verify` and `python3 scripts/check.py`. The PR records the final revision and source-check outcome. The translated standalone proof remains conditional; the documentation does not claim a new proof of abc.
