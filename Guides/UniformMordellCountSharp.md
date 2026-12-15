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

The [source inventory](../CONTRIBUTING.md#trace-the-mathematics) locates the growth calculation in [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 4 and the model argument in part 9 for the projects used here.

```sh
python3 scripts/inventory.py --copies project-03 P.M03846
python3 scripts/inventory.py --copies project-08 P.M69241
python3 scripts/inventory.py --read . project-08 P.M69241 | cat -n | sed -n '181,214p'
```
