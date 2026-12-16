# Uniform Mordell Count Sharp and the model threshold

The statement combines two different uses of “many points.” One conclusion rules out more than a specified number of rational points. The other says that **if** the number of points exceeds a threshold depending only on genus, then the function field has a model of bounded degree and coefficient height. The field degree enters these conclusions in different places.

The Alpöge–Anonymous–Claude projects 03 and 08 contain byte-identical copies of `Statements.UniformMordellCountSharp`. The final lines `Statements.UniformMordellCountSharp 107–114` pair `Count` and `Model`. This guide traces the two proofs in their respective projects without a new Lean build or an independent check of the mathematical inputs.

Let $F$ be a number field of degree $d$, let $L=\log|\operatorname{disc} F|$, and let $C/F$ be smooth, proper and geometrically integral of genus $g\ge2$. Points are sections over $F$. The genus is the dimension of the space of regular differentials (`Statements.UniformMordellCountSharp 55–70` and `Statements.UniformMordellCountSharp 82–91`). Write $A_m(b)$ for Lean's `ack m b`.

| Quantity | Published bound or hypothesis |
|---|---|
| Point count for every such curve | $\#C(F)\le A_{11}(g+d+5)$ |
| Hypothesis for the model conclusion | $\#C(F)>A_{18}(g+5)$ |
| Degree in each variable of the resulting model | At most $A_{18}(g+5)$ |
| Sum of coefficient heights of that model | At most $A_{18}(g+d+5)(1+L)$ |

These are explicit one-sided bounds. “Sharp” is part of the statement name. It does not assert matching lower bounds. For example, genus two over $\mathbb Q$ gives the point bound $A_{11}(8)$ and the model threshold $A_{18}(7)$. The point bound depends on $d$ and can grow as $d$ varies, while the threshold for that genus stays fixed. The statement asserts no existence of curves exceeding the threshold.

## Project 03 · Count

The [count entry point](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L52-L69) preserves genus and points. In `P.M64130 7–17` an equivalence identifies $C(F)$ with the valuation rings of $F(C)$ containing $F$ whose residues all come from $F$. The function-field genus uses the intersection of spaces of regular forms over valuation rings (`P.M52362 13–23`). The count is the `degree` projection in `P.M92690 42–46`. The nearby indices 7 and 12 belong to other conclusions in `P.M92690 16–23`.

### How a tower becomes index 11

Put $T_0(x)=x$ and $T_{h+1}(x)=2^{T_h(x)}$. The initial function is

$$
D(b)=T_5\bigl(10^8(b+1)^3\bigr).
$$

See `P.M26075 8–10` and `P.M51621 31–33`. The first projection of `P.M18308 46` supplies the input in `P.M54094 10–17`. At complexity $b$ and field degree at most $b$, the input gives a dichotomy for a point satisfying a polynomial system equipped with normalized tangent vectors.

* The free coordinates satisfy a nonzero integer polynomial of degree at most $D(b)$ and sum of absolute coefficients at most $2^{D(b)}$ (`P.M51105 19–20` and `P.M51105 25–26`).
* Otherwise, for all allowed choices of nonzero logarithmic derivative determinants at the places, a sum of local terms is bounded above by $\sum_i\mathrm{logHeight}_1(x_i)/(b+1)+L+D(b)$. A determinant is $\det(v_s(I_j)/x_{I_j})_{s,j}$ (`P.M82343 17–18`).

Define $J(f)(b)=f^{[f^{[99]}(b)]}(b)$, where the superscript counts iterates. For the first jump, `P.M02883 13–15` passes to a family with parameters held fixed. Provided the free coordinates of the candidate set escape every nonzero polynomial of degree at most $J(D)(b)$, one candidate satisfies the estimate in `P.M19707 32–42` with error $L/(b+1)+J(D)(b)$. This smaller coefficient on $L$ is what the counting argument needs.

The conversion in `P.M78596 30–31` uses an output dominating five additional jumps. It is applied in `P.M92690 33–39`. To follow why this part gives a count independent of $L$, read [Uniform Mordell Count](UniformMordellCount.md). The projects share the same proof in `P.M20793`. It groups points by intermediate field degree (`P.M20793 317–344`), controls the discriminant of each field by the generating heights (`P.M20793 244–261`), and counts the fibers of a parameter of degree at most $12g^3$ (`P.M25834 65` and `P.M20793 458–499`).

The changed growth estimate is explicit. The order comparison is pointwise.

1. `P.M03846 103–109` gives $D\le A_4^{[5]}$.
2. If $f\le A_m^{[5]}$ for $m\ge4$, then $J(f)\le A_{m+1}^{[5]}$. The proof first bounds $f^{[n]}(b)$ by $A_{m+1}(5n+b)$ and uses this even when $n=f^{[99]}(b)$ (`P.M03846 20–42`).
3. One jump to pass to fibers and five more for counting give $J^{[6]}(D)\le A_{10}^{[5]}$. Finally $A_m^{[n]}(b)\le A_{m+1}(n+b)$ (`P.M03846 7–12`). Thus $A_{11}(b+5)$ suffices. The specialization $k=5,i=1$ is visible in `P.M03846 111–116` and `P.M92690 42–44`.

The final input is $b=g+d$. The index stays fixed at eleven for every genus and degree.

## Project 08 · Model

The [model entry point](../EntryPoints/project-08/UniformMordellCountSharpM.lean#L73-L105) transfers a polynomial and two generators. The conclusion in `Statements.UniformMordellCountSharp 101–103`, with `strongBound` from `Statements.UniformMordellCountSharp 47`, is conditional on the **strict** inequality in the table. It asks for $P\in F[T][Y]$ and $t,y\in K=F(C)$ such that

$$
t\text{ is transcendental over }F,\quad F(t,y)=K,\quad
P(t,y)=0,\quad 0<\deg_Y P=[K:F(t)].
$$

The degree condition bounds $\deg_Y P$ and every $\deg_T P_i$ for $P=\sum P_i(T)Y^i$. It allows a monomial with total degree larger than the bound on a single variable. Write $h(z)=\mathrm{logHeight}_1(z)/d$. The height $h_P$ is the sum over scalar coefficients of $\mathrm{logHeight}_1(c)/d$ (`Statements.UniformMordellCountSharp 15` and `Statements.UniformMordellCountSharp 28–39`). This describes a function-field model. Smoothness is assumed for $C$ and is not a required property of this plane equation.

The transfer in `P.M25770 9` uses `P.M46015 21–24`. To find the actual height estimate, follow `P.M33361 35–41` to the first implication in `P.M78596 30–31`. That implication uses `w831048` at `P.M84528 189–191`. Its proof in `P.M69241` explains why the threshold need not depend on the field degree.

### Many points force a model of controlled height

The underlying arithmetic estimate here permits any field degree and uses error $G(r+d)(1+L)$ at complexity $r$ (`P.M19707 32–40`). The following calculation uses the intermediate function $G$ at the stage of `P.M69241 132–146`. Write $G'$ for the output at this stage, with $G^{[99]}\le G'$. Set

$$
n=12g^3,\qquad a=G(n),\qquad b=G(n+2a).
$$

Choose a model of degrees at most $n$ within one height unit of any other such model. The proof takes the least natural number bounding the height of some model (`P.M69241 19–39`). Write $h=h_P$, $e_1=G(a+d)(1+L)$ and $\Lambda=a(1+h+e_1)$.

1. **Find many small values of $t$.** At most $G(n+G(a))$ rational places have $h(t_O)+h(y_O)>\Lambda$, by the first estimate in `P.M25834 164–168`. Here $t_O,y_O$ are the evaluations at a place, with value zero at a pole (`P.M25834 17`). The proof checks
   $G(n+G(a))+G(n+2a+G(b))\le G'(g)$.
   Thus more than $G'(g)$ points force more than $G(n+2a+G(b))$ places with $h(t_O)\le\Lambda$ (`P.M69241 143–175`). The count thresholds here depend on $g$ alone. The *height cutoff* $\Lambda$ can depend on $F$.
2. **Construct a second model.** Use `P.M25834 170–176` with $H=\Lambda$, $k=2a$ and complexity $b$. The new model still has degrees at most $n$. Its height $h'$ satisfies
   $h'\le\Lambda/(2a+1)+aG(b+d)(1+L)+b$.
   See `P.M69241 179–186`. The arithmetic lemma supplies both a new model and a place of controlled height. Only the model is needed here.
3. **Eliminate the original height.** Since $h\le h'+1$ and $\Lambda/(2a+1)\le(1+h+e_1)/2$, rearrangement yields

$$
h'\le 2+G(a+d)(1+L)+2aG(b+d)(1+L)+2b.
$$

The comparison in `P.M69241 187–214` bounds this by $G'(g+d)(1+L)$ and the degrees by $G'(g)$. This separation explains the two arguments of the final growth function.

### Where index 18 comes from

Start with $A_4$. Seven jumps give the arithmetic input, one more fixes its parameters,
and five more control the model. A final estimate converts five iterates of $A_{17}$ to
one application of $A_{18}$. The point count uses a separate growth estimate.

The base function `w347205` is `importedBaseBound B importedBlockSize` (`P.M51912 92–93`). Its formula is

$$k\mapsto (k+2)^{k+2}+\sum_{j<k+1}(B(\mathrm{importedBlockSize}\ j)+1)(\mathrm{importedBlockSize}\ j+1).$$

Its seven-jump output is `importedVojtaBound B importedBlockSize` $=\mathrm{jump2}^{[7]}(\mathrm{importedBaseBound}\ B\ \mathrm{importedBlockSize})$ (`P.M51912 95`).

Why does a $6$ in `imported_base_tower_bound` turn into an $8$ on the next line?
Unfold `ImportedBelow` in `P.M26213 26`. It adds two outer powers of two.
For the chosen parameters the upper bound in `P.M12325 62–75` is

$$
2^{2^{\mathrm{expTower}\ 6\ (k+20+170)}}
= \mathrm{expTower}\ 8\ (k+190) \le A_4(k+198).
$$

The last inequality uses `tower_le_ack_four` (`P.M12325 51–60`).
To reach $A_4^{[5]}(k)$ it remains to show $k+198\le A_4^{[4]}(k)$.
The proof combines $k+5\le A_4(k)$ with $8\cdot 2^x\le A_4(x)+3$
(`P.M12325 14–18`, `P.M12325 77–89`).

**One jump.** Assume $G(x)\le A_m^{[5]}(x)$ for every $x$, with $m\ge4$.
By monotonicity, $G^{[n]}(b)\le A_m^{[5n]}(b)\le A_{m+1}(5n+b)$.
The second step is `iterate_ack_le_ack_succ` (`P.M12325 7–12`, `P.M12325 20–25`).
The key is to use this estimate twice, since `P.M51105 11` defines

$$
\mathrm{jump2}\ G\ b=G^{[G^{[99]}(b)]}(b).
$$

First take $n=99$. The bound $5\cdot99+b\le A_{m+1}^{[2]}(b)$ puts $G^{[99]}(b)$
below $M=A_{m+1}^{[3]}(b)$. Now take $n=G^{[99]}(b)$. Since $b\le M$,
$5n+b\le 6M\le A_{m+1}(M)$ by the exponential lower bound. The last application of
$A_{m+1}$ gives $\mathrm{jump2}\ G\ b\le A_{m+1}^{[5]}(b)$ (`P.M12325 26–42`).

Induction on the number of jumps gives $\mathrm{jump2}^{[i]}G\ b\le A_{4+i}^{[5]}(b)$ from a base bounded by $A_4^{[5]}$ (`P.M12325 44–49`).
At $i=7$ the arithmetic input is bounded by $A_{11}^{[5]}(g)$. The stand-alone arithmetic
estimate collapses these iterates to $A_{12}(g+5)$ (`P.M12325 91–93`). The model argument
keeps the iterates and continues counting jumps.

**The model comparison.** The step in `P.M69241` assumes $G^{[99]}(x)\le G'(x)$ for every
$x$ (`P.M51105 13`). The two estimates below use that same assumption. They each need
far fewer than 99 iterates, so they can share one bound.

`twelve_mul_cube_le_growth` gives $12g^3\le G(g)$ for $g\ge2$ (`P.M69241 81–86`).
For $n\le G(b)$, `nested_growth_sum_le_iterate` bounds

$$G(n+G(G(n)))+G(n+2G(n)+G(G(n+2G(n)))) \le G^{[99]}(b).$$

The two summands fit under iterates $5$ and $8$. Adding them takes the bound to iterate $9$,
then the proof relaxes it to $99$ (`P.M69241 62–67`, `P.M69241 88–102`).
With $d\le b$ and $2\le b$, `nested_growth_bound_le_iterate` gives

$$2+G(G(n)+d)+2\,G(n)G(G(n+2G(n))+d)+2G(n+2G(n))\le G^{[99]}(b).$$

The doubled product fits under iterate $9$. Two additions take the estimate to iterate $11$
before the final relaxation (`P.M69241 104–127`).

Domination by $G'$ turns these into bounds by $G'(g)$ and $G'(g+d)$ (`P.M69241 147–148`, `P.M69241 190–193`).

The height comparison has the same shape. With $a=G(n)$, $b=G(n+2a)$, $e_1=G(a+d)(1+L)$ and $\Lambda=a(1+h+e_1)$,
`exists_model_height_near_inf` supplies $h\le h'+1$ for a second model (`P.M69241 19–39`, `P.M69241 185–186`), and
$\Lambda/(2a+1)\le(1+h+e_1)/2$ (`P.M69241 202–205`).
Rearrangement gives the displayed bound for $h'$ (`P.M69241 206–210`).
The last comparison gives $G'(g+d)(1+L)$ for the height and $G'(g)$ for the degrees
(`P.M69241 211–214`, `P.M69241 187–189`).

**Putting the jumps together.** The seven arithmetic jumps and one jump to fixed parameters
give eight (`P.M83583 8–28`, `P.M51103 39–43`). The model comparison takes five more
(`P.M51103 31–37`, `P.M51103 47–49`, `P.M33361 35–41`).
That gives $4+8+5=17$. Applying `iterate_ack_le_ack_succ` once to the five remaining iterates
gives $A_{17}^{[5]}(b)\le A_{18}(b+5)$. This last step accounts for both the index $18$
and the shift by $5$.

## Proof chain 1 · Project-03 count: public points to the `degree` projection at index 11

Line convention for the three insertions below. A bare `P.Mxxxxx a–b` is an archive range in the project named in the sentence (project-03 in this section). Clickable ranges are reading-edition ranges in `Edition/` for library modules and `EntryPoints/` for adapters, with archive ranges stated beside the main `P.M` traces. The two numbering systems differ because reading files add a four-line header and sometimes wrap long lines. For `Statements.UniformMordellCountSharp` they happen to coincide: the restored archive text and [the reading statement file](../Edition/Statements/UniformMordellCountSharp.lean#L1-L116) are identical, 116 lines each.

### 1.1 The public side, and the entry-point adapter

The public genus and point type are scheme-theoretic. `SmoothCurve` packages a scheme `X`, `hom : X ⟶ Spec F`, and relative-dimension-one smoothness, properness and geometric integrality ([reading/archive `Statements` lines 65–70](../Edition/Statements/UniformMordellCountSharp.lean#L65-L70)). Its function field is `C.field := C.X.functionField`, with `F`-algebra structure from the constants map ([lines 58–60 and 78–80](../Edition/Statements/UniformMordellCountSharp.lean#L78-L80)). Public regular forms are the intersection over scheme points `x : C.X` of `formsOn F (localRing x)`, and `genus` is its `F`-finrank ([lines 62–63 for `localRing`, lines 82–84 for `forms`/`genus`](../Edition/Statements/UniformMordellCountSharp.lean#L82-L84)). A point is a section `x : Spec F ⟶ C.X` with `x ≫ C.hom = 𝟙 _` (line 86), and `UniformPoints G` bounds `ENat.card C.Point` by `G (C.genus + finrank ℚ F)` under `2 ≤ C.genus` ([lines 90–91](../Edition/Statements/UniformMordellCountSharp.lean#L90-L91)). `Count` is `UniformPoints (fun b => ack 11 (b + 5))` ([lines 107–108](../Edition/Statements/UniformMordellCountSharp.lean#L107-L108)).

The project-03 adapter does not prove that bound; it transports it between two definitions of smooth curve. In [the count entry point](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L35-L39), `curveDefinitions_eq` proves `formsOn`, `constants` and `localRing` agree by `⟨rfl, rfl, rfl⟩`. The conversions `toImportedCurve`/`fromImportedCurve` reuse exactly `C.X C.hom C.smooth C.proper C.integral` ([lines 43–48](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L43-L48)), `inverse` proves both round trips are `rfl` and forward genus preservation `(toImportedCurve C).genus2 = C.genus` ([lines 52–55](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L52-L55)), and `points` extends this to an iff `UniformPoints G ↔ ImportedUniformPoints G` for every `G` by applying a bound to the converted curve ([lines 57–61](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L57-L61)). Specialising to `ack 11 (b + 5)` gives `count_iff_imported`, and `sharpUniformMordellCount` is `count_iff_imported.mpr importedSharpUniformMordellCount` ([lines 63–69](../EntryPoints/project-03/UniformMordellCountSharpC.lean#L63-L69)). So the whole mathematical content is delegated to `importedSharpUniformMordellCount`, the last theorem of archive project-03 `P.M64130`, line 17.

### 1.2 `P.M64130`: scheme points and genus become valuation rings

Archive project-03 `P.M64130` lines 7–10 is `w131481`, and lines 12–15 are its transport lemma `w616194`; line 17 applies it. The reading names are `curve_model_data`, `uniform_points_of_count` and `importedSharpUniformMordellCount` in [UniformPointsFromCurveModels](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L12-L15), [lines 17–20](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L17-L20) and [line 22](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L22-L22). The proof is only extraction:

```lean
obtain ⟨h, hSpanEq, -, e, -⟩ := curveFieldComparison F C
exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) hSpanEq, ENat.card_congr e⟩
```

[reading lines 14–15](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L14-L15) (archive lines 9–10 with `w382262` for `hSpanEq`). The five-component comparison package is consumed as follows: the first component `h` is returned as the function-field hypothesis; the second, an equality of submodules of regular differentials, is pushed through `finrank F` to give the genus equality `C.genus2 = genus2 F C.field`; the fourth component `e`, an equivalence of points, is pushed through `ENat.card_congr` to give `ENat.card C.RationalPoint2 = (points2 F C.field).encard`. The third component and the pointwise local-ring clause for `e` are discarded with `-`. In archive terms the package is the constant `w395860 F C` applied at line 9; in the reading edition it is the theorem [curveFieldComparison](../Edition/P/Curves/S/ShafarevichBaseInputProjections.lean#L187-L189), itself the projection `effective_height_results.curveFieldComparison` of a larger assembled structure (line 187). Nothing about curves is proved in `P.M64130`; it is a projection of that wired comparison package.

The comparison package states, for `[PerfectField F]`, the conjunction `IsFunctionField2 F C.field ∧ C.forms2 = regularFormsAtAllValuationRings F C.field ∧ HasRiemannRochGenus … ∧ ∃ e : C.RationalPoint2 ≃ rationalValuationRings …, ∀ x, (e x).1.toSubring = localRing2 x.centre2` ([CurveFunctionFieldDictionary lines 32–34](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L32-L34)). Two reading names for the same-formula function-field predicate occur across files: `IsFunctionField2` ([line 20](../Edition/P/Curves/C/CurveFunctionFieldDictionary.lean#L20-L20)) and `IsCurveFunctionField` in `P.M52362`, both saying `(∃ t, Transcendental k t ∧ FiniteDimensional k⟮t⟯ K) ∧ ∀ x, IsAlgebraic k x → ∃ c, algebraMap k K c = x` ([CurvePointCountingCorollaries lines 19–20](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L19-L20), archive project-03 `P.M52362` lines 13–14). The second conjunct says the elements of `K` algebraic over `k` are exactly `k` itself; the first says `K` is finite over a rational subfield `k⟮t⟯`.

The function-field genus replaces the scheme intersection by a valuation-ring intersection. Archive `P.M52362` lines 16–20, reading [lines 22–26](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L22-L26): `regularDifferentials k K` is `⨅ (O : ValuationSubring K) (_ : ∀ c : k, algebraMap k K c ∈ O), Submodule.span k {s | ∃ c ∈ O, ∃ u ∈ O, s = c • D k K u}`, and `genus2 k K := finrank k (regularDifferentials k K)`. The infimum ranges over valuation subrings containing `k`, with no scheme points left. The target point set is archive `P.M52362` lines 22–23, reading [`points2` lines 28–29](../Edition/P/Consequences/C/CurvePointCountingCorollaries.lean#L28-L29): `{O | (∀ c, algebraMap k K c ∈ O) ∧ ∀ y ∈ O, ∃ c : k, O.valuation (y − algebraMap k K c) < 1}`. The second clause is the residue condition: every element of `O` differs from some element of `k` by an element of valuation `< 1`, i.e. all residues come from `k`. The count predicate it feeds is `UniformPointCountBound G` (archive `P.M78596` lines 11–12), reading [lines 17–18](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L17-L18): `IsCurveFunctionField F K → 2 ≤ genus2 F K → (points2 F K).encard ≤ G (genus2 F K + finrank ℚ F)`.

`P.M64130` then transports any such bound back to curves (archive lines 12–15, reading [lines 17–20](../Edition/P/Curves/U/UniformPointsFromCurveModels.lean#L17-L20)): obtain the triple, `rw [gen] at two ⊢`, and `exact card ▸ h F _ hBase two`. The rewrite changes the hypothesis `2 ≤ C.genus2` and the bound argument `G (C.genus2 + finrank ℚ F)` simultaneously to their function-field forms; `card ▸` rewrites the goal cardinal from `ENat.card C.RationalPoint2` to `(points2 F C.field).encard`. Note what is proved here: only this transport. The genus equality and point bijection are components of `curveFieldComparison`, a wired assembly from `slope_one_ingredients.top field_arithmetic_inputs` ([line 187](../Edition/P/Curves/S/ShafarevichBaseInputProjections.lean#L187-L187)), not results of `P.M64130`.

### 1.3 `P.M02883`: the first jump, and what “bounded degree” means

Definitions first. Reading [EffectiveGrowthAndPolynomialPredicates lines 15–21](../Edition/P/Vojta/E/EffectiveGrowthAndPolynomialPredicates.lean#L15-L21): `Good G := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b`; `jump2 G b := G^[G^[99] b] b` (the `J` of the summary above); `Lift G G' := Good G ∧ ∀ b, G^[99] b ≤ G' b`; `IteratedLift i G G' := Good G ∧ ∀ b, jump2^[i] G b ≤ G' b`, where `jump2^[i]` is the `i`-fold iterate of the function `jump2` on growth functions. Archive project-03 `P.M02883` lines 13–15, reading [`height_bound_implications_of_lift` lines 18–20](../Edition/P/Consequences/H/HeightBoundLiftImplications.lean#L18-L20), is the pair

```lean
((TangentMinorHeightBound G fun g d => G (g + d)) → UnrestrictedDenseHeightBound G') ∧
  (DegreeBoundStatement G G → BoundedDegreeDenseHeightBound G')
```

under the single hypothesis `IteratedLift 1 G G'`. It is proved by one term, `derive_dense_height_bound growth_closure_properties_hold regular_system_step_of_exceptional exists_nonexceptional_tuple_of_dense combine_regular_system_blocks G G' h` (reading line 20; archive line 15 is the same single application `w623995 … G G' h`). So `P.M02883` itself is a thin wrapper: all content is in the named inputs, whose reading imports are the five public imports at the top of its file ([lines 7–11](../Edition/P/Consequences/H/HeightBoundLiftImplications.lean#L7-L11)).

The two output predicates differ in exactly the side condition and error term that matter later. Reading [DenseRelativeHeightReductions line 46](../Edition/P/Consequences/D/DenseRelativeHeightReductions.lean#L46-L48) (line 48 is the second) defines `UnrestrictedDenseHeightBound G := DenseRelativeHeightBound G (fun _ _ => True) (fun g d L => G (g + d) * (1 + L))` and `BoundedDegreeDenseHeightBound G := DenseRelativeHeightBound G (fun g d => d ≤ g) (fun g _ L => L / (g + 1) + G g)`. The bounded-degree version is only required when the field degree `d` is at most the complexity `g`, and its error has the small coefficient `L / (g + 1)` on `L = log |discr F|`. Its input `DegreeBoundStatement G G` is the tangent-determinant estimate with error `(1 / (g + 1)) * ∑ heights + L + G g` under `finrank ℚ F ≤ g` ([ThreeExceptionalHeightInequalities lines 16–23](../Edition/P/Vojta/T/ThreeExceptionalHeightInequalities.lean#L16-L23)). In `P.M92690` only the second component `.2` is used, applied to one fixed `frames : DegreeBoundStatement G G`; the first component `.1` (unrestricted, see §2) is used in project-08, not here.

### 1.4 `P.M92690`: packaging `A` at 7, `B := degree` at 11, `C` at 12

Archive project-03 `P.M92690` lines 16–23 define the seven-field structure `w624524 A B C`; reading [`CountingAndHeightBounds` lines 21–28](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L21-L28) names the fields `integral_point_bound`, `degree`, `importedPlaneHeightTheorem`, `thue_bound`, `line`, `importedLogarithmicGeneralBound`, `final_bound2`. The theorem `bounds_of_step_estimates` (archive lines 25–40, reading [lines 30–45](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L30-L45)) assumes `Good G`, `frames : DegreeBoundStatement G G`, and three lift hypotheses at three different heights above the first jump: `hA : IteratedLift 1 (jump2^[1] G) A`, `hB : IteratedLift 5 (jump2^[1] G) B`, `hC : IteratedLift (0 + 1) (jump2^[6] G) C` ([reading lines 30–31](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L30-L31); archive line 26). Two internal monotonicity facts are proved inline: `up`, that `jump2^[i] G` lifts to `jump2^[n] G` whenever `k + i ≤ n` ([lines 34–37](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L34-L37)), and `first`, that every `jump2^[n] G` with `n ≥ 1` satisfies `BoundedDegreeDenseHeightBound`, by `(height_bound_implications_of_lift (up 0 1 n)).2 frames` ([lines 38–39](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L38-L39); archive lines 33–34). This is the sole use of `P.M02883` in the count proof, at `n = 1` and `n = 6`.

Two different pipeline implications are then consumed, and keeping them apart prevents most misreadings. The curves pipeline is the specification `QuantitativeIntegralAndThueBounds` (archive `P.M78596` lines 30–31 defining `w602133`), reading [lines 37–39](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L37-L39): `IteratedLift 5 G G' → (UnrestrictedDenseHeightBound G → BoundedModelOfManyPoints G') ∧ (BoundedDegreeDenseHeightBound G → UniformPointCountBound G' ∧ UniformAffineZeroCountBound G')`. Its proof is archive project-03/08 `P.M84528` (treated in §2); `P.M78596` is definition-only. The integral pipeline is a different, one-fold-lift specification in namespace `Integral`, reading [QuantitativeIntegralAndThueStatements lines 37–40](../Edition/P/Consequences/Q/QuantitativeIntegralAndThueStatements.lean#L37-L40), whose `.2.1` turns `BoundedDegreeDenseHeightBound G` into `integralPointBoundWith G'` and whose `.2.2` turns `UniformAffineZeroCountBound G` into `numberFieldThueBoundWith G'`. In the wrapper it is instantiated as a `have` from named inputs — discriminant/Northcott facts and two integral-basis constructions — at [lines 32–33](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L32-L33) (archive `Integral.w194246 …` at lines 27–28), a wired theorem, not proved in `P.M92690`.

The assembly is four terms ([reading lines 40–45](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L40-L45); archive lines 35–40):

- `c₆`: the curves pipeline at `up 1 5 6`, applied to `first 1`, giving `UniformPointCountBound (jump2^[6] G) ∧ UniformAffineZeroCountBound (jump2^[6] G)`. This is the “six jumps” intermediate: five lift-steps above the first jump `jump2^[1] G`.
- `c`: the same pipeline at `hB`, applied to `first 1`, giving the pair at the target `B`. The tuple below takes `c.1` as `degree : UniformPointCountBound B` and `c.2` as `importedPlaneHeightTheorem : UniformAffineZeroCountBound B` — same function `B`, different conclusions.
- `f₆ := first 6`, consumed with `c₆.1`, `c₆.2` and `hC` to produce the three `C`-level components (`d.1`, `d.2`, sharp concentration at `C 0`).
- `(integral _ _ hA).2.1 (first 1)` for `integral_point_bound` at `A`, and `(integral _ _ hC).2.2 c₆.2` for `thue_bound` at `C`.

Specialisation is archive `P.M92690` lines 42–44, reading [`closing_condition` lines 47–49](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L47-L49): `CountingAndHeightBounds (ack 7 (·+5)) (ack 11 (·+5)) (ack 12 (·+5))`, from the tower `Good` fact, the frames fact `.1`, and lift-to-Ackermann facts at parameters `(1, 1)`, `(5, 1)` and `((0 + 1), 6)` matching `hA`, `hB`, `hC`. The projections are then mechanical ([lines 51–57](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L51-L57); archive lines 46–52):

- `uniform_count_ack` (archive `w540378`, line 46) is `closing_condition.degree : UniformPointCountBound (fun g => ack 11 (g + 5))`. This, and only this, is fed to `P.M64130` line 17.
- `plane_height_bound_ack` (line 53) is the other `B`-level field: `UniformAffineZeroCountBound B` means an affine plane-zero bound `encard {p | P.evalEval p.1 p.2 = 0} ≤ B (n + finrank ℚ F)` for primitive models of degree `≤ n` ([UniformCurvePointCountSpecifications lines 25–28](../Edition/P/Consequences/U/UniformCurvePointCountSpecifications.lean#L25-L28); archive `P.M78596` lines 19–21). It is not a curve point count, despite sharing the index 11.
- Index 7 is `integral_bound_ack_seven`, `integralPointBoundWith (ack 7 (·+5))` (line 55); index 12 is `integral_bound_ack_twelve`, `numberFieldThueBoundWith (ack 12 (·+5))` (line 57), plus the three `C 0 = ack 12 5` fields at [lines 59–72](../Edition/P/Arithmetic/A/AckermannBoundsForCountingAndHeights.lean#L59-L72) (archive lines 54–67).

So the count at index 11 is `hB`’s five-fold lift from `jump2^[1] G`, packaged as `degree`; the neighbouring indices come from the independent `hA`/`hC` lift hypotheses and the fields that consume them. Proved in `P.M92690` itself: only `up`, `first`, the tuple assembly, and the projections. Wired inputs, in order of appearance: the tower `Good` fact, `frames`, the integral pipeline, the curves pipeline `P.M84528` (next section), and the three lift-to-Ackermann facts. None of these is an assumption of the final theorem — each is a named theorem applied — but none is proved in `P.M92690` either.

The [source inventory](../CONTRIBUTING.md#trace-the-mathematics) locates the growth calculation in [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4 and the model argument in part 9 for the projects used here.

```sh
python3 scripts/inventory.py --copies project-03 P.M03846
python3 scripts/inventory.py --copies project-08 P.M69241
python3 scripts/inventory.py --read . project-08 P.M69241 | cat -n | sed -n '181,214p'
```
