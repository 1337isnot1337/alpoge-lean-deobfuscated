# Effective Faltings cosets

Which point gets the height bound? In `CosetsUniform` it is the point you started with, unless that point lies on an infinite coset. In `CosetListWith` you get a representative of a coset containing your point, possibly over a larger number field. In `CutOutInWeight` the new information concerns the degrees of equations for the exceptional subgroup and its translate.

This guide traces the Alpöge–Anonymous–Claude `project-05` source and its [reading edition](../EntryPoints/project-05/EffectiveFaltingsCosets.lean#L239-L315). References use original line numbers. The argument below comes from reading the source, without a new Lean build or an independent check of the imported results.

## Read the quantifiers first

`Statements.EffectiveFaltingsCosets 412–429` joins three assertions. The first, `ExplicitWith`, supplies computable functions, existence of equations and laws for closed sets in the abelian setting, and three bounds. Let $V$ be `vojtaConst`, $J$ the operator `jump`, and $A_j=J^{\circ j}(V)$. Each bound uses $A_j(g)$ and $A_j(g+d)$ where $d=[F:\mathbb Q]$.

| Predicate | $j$ | Inputs and conclusion |
| --- | --- | --- |
| `CosetsUniform` | 4 | A group with logarithmic forms. Either $P+H$ satisfies the equations for an infinite subgroup $H$, or the input coordinates have bounded height. |
| `OffCosetsWith` | 5 | Abelian variety charts and difference laws. Either $PH\subseteq X$ for an infinite subgroup $H$, or the input coordinates have bounded height. |
| `CosetListWith` | 6 | A bounded presentation with a generic point. For each $P$, find $Q,H$ with $P\in Q+H$ and control the complexity of $H$, the field of definition and the height of $Q$. |

The second assertion, `AckermannBounds`, gives the last two rows with $\operatorname{ack}(17,b+5)$ and $\operatorname{ack}(18,b+5)$ respectively, for $b=g,g+d$. The third, `CutOutInWeight`, strengthens the exceptional alternative of the abelian row at index 17. The [Effective Faltings guide](EffectiveFaltings.md) follows the abelian height argument and its separate existence theorem. Here we focus on the extra conclusions.

Use parts 6 and 7 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) with the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to inspect the two principal constructions.

```sh
python3 scripts/inventory.py --read . project-05 P.M45019 | cat -n | sed -n '39,63p'
python3 scripts/inventory.py --read . project-05 P.M89341 | cat -n | sed -n '108,156p'
```

## Why a boundary term appears

In `Statements.EffectiveFaltingsCosets 107–172` the ambient equations $\rho$ are homogeneous. An interior projective point has some nonzero coordinate $x_o$ with $\Lambda_o=\varnothing$. On the chart $x_b\ne0$, the form indexed by $a$ evaluates on a tangent vector $y$ as

$$
\frac{1}{x_b^{M+1}}\sum_l c_{abl}(x)y_l
\begin{cases}
x_b/x_l & l\in\Lambda_b,\\
1 & l\notin\Lambda_b.
\end{cases}
$$

The hypotheses make the denominators nonzero, kill the radial direction and identify the formulas on overlaps. Normalize $x_o=1$ on an interior chart. `Spanning` says that if all values on a derivation $D$ vanish, then all $D(x_l)$ vanish. `Closed` requires $D(\omega(D'))-D'(\omega(D))=\omega([D,D'])$ for each form. `GroupLaw` supplies additive commutative groups over field extensions, polynomial tuples representing subtraction wherever nonzero, coverage of every pair, and compatibility of form values with subtraction.

For a representative $z$ over $F$, `boundaryCount` sums $\log N\mathfrak p$ over finite places at which **no** coordinate with $\Lambda_o=\varnothing$ attains the largest multiplicative valuation among the coordinates. If every $\Lambda_o$ is empty, a maximum always occurs at an allowed index and this sum vanishes.

Let $C(f)$ be the sum of `logHeight₁` over the coefficients in the support of $f$. For extra homogeneous equations $\sigma$, the size condition in lines 270–283 is
$\#\rho+\#\sigma+r+M+\omega.g\le g$, with all equation degrees at most $g$. For an interior point on $\sigma$ over an algebraic closure $E$ of $F$, the height alternative is

$$
\operatorname{logHeight}(z)\le A_4(g)
\left(\operatorname{boundaryCount}(z)+\sum_i C(\rho_i)+\sum_i C(\sigma_i)+\sum_{a,b,l} C(c_{abl})\right)
+A_4(g+d)(1+\log|\operatorname{disc}F|).
$$

`P.M60515 27–43, 46–65` combines the equations with `Sum.elim`, takes the given coefficients $c$ and an identity matrix for the form representation, and applies the assumed estimate `hG`. `P.M74759 22` supplies `w290243` as that estimate. Restricting to the right summand gives the coset conclusion for $\sigma$. Splitting the coefficient sum gives the displayed formula. The group laws contribute no separate coefficient cost here. In the abelian version at lines 293–316 of the statement the cost is instead the sum for $\sigma$ and the law entries.

## One controlled representative for each point

Read `Statements.EffectiveFaltingsCosets 248–260` closely. The quantifier over $P$ precedes the witnesses. There is no finite list in the conclusion, no bound on its length and no requirement that $H$ be infinite.

* Work over a number field $k=\mathbb Q(\theta)$. A bounded integer polynomial has total degree at most $g$ and sum of absolute coefficients at most $2^g$. There must be a nonzero such relation for $\theta$. The ambient equations, form coefficients, law entries and extra equations arise by specializing bounded integer polynomials at $\theta$ (lines 67–74, 94–96, 181–188, 243–246). The four quantities $\#\rho,r+1,M,\omega.g$ are individually bounded by $g$. The extra equations have no finite index type requirement here.
* The input includes a generic tuple $\zeta$ in a normalized chart, generating its field over $k$. Every homogeneous $k$-relation at $\zeta$ holds at every point (lines 202–205).
* For a number field $F$ over $k$, algebraic closure $E$ of $F$, and $P$ on $\sigma$ represented by $z$ over $F$, there exist $F\subseteq F'\subseteq E$, a point $Q$ represented by $y$ over $F'$, and a subgroup $H$ over $E$ satisfying

$$
P-Q\in H,\qquad Q+H\subseteq\{\sigma=0\},\qquad [F':F]\le A_6(g),
$$

$$
\operatorname{logHeight}(y)\le A_6(g)\operatorname{boundaryCount}(z)
+A_6(g+d)(1+\log|\operatorname{disc}F|).
$$

The discriminant is that of the **input** field. The boundary term uses the **input** coordinates.

`SizedSubgroup` at lines 235–241 measures description complexity. There is a point $\delta$ over a larger field with normalized coordinates $b$. Some subtuple $b_T$ is algebraically independent over $E$, and each $b_l$ satisfies a nonzero integer polynomial relation together with $b_T$ of size at most $A_6(g)$. Membership in $H$ means satisfying every homogeneous $E$-equation holding at $\delta$ (`Specialises`, lines 222–223).

### Why the representative lies on the right coset

`P.M77211 529–535` sets up the field tower and calls `w711891`. Follow three steps in that proof.

1. **Lift the specific input.** Lines 99–113 normalize $x=z/z_o$ and lift it to $\xi$ over $\Omega$. This tuple differs in role from the supplied generic point $\zeta$. In `P.M69894 33–42` the lift still satisfies $\sigma$, a subtuple is a transcendence basis over $E$, and bounded integer polynomials nonzero at $(\theta,\xi)$ remain nonzero at $(\theta,x)$. With $G=A_4$ the construction chooses $m\ge g$ with $G^{\circ50}(m)\le A_5(g)$, with the left side serving as the size threshold for this nonvanishing test.
2. **Specialize a pair together.** Write $\widetilde P$ for the lifted point. `P.M77211 116–123` uses the conclusion at `P.M48503 88–97` to obtain an auxiliary point $U$ with coordinates $\eta$. The specializations of $\delta=\widetilde P-U$ form $H$, which stabilizes the specialization locus of $\widetilde P$. A single subalgebra map $\varphi$ into $E$ specializes both tuples (`P.M77211 281–298, 377–421`). This is essential in `P.M45019 39–48`. The compatible pairs form a subgroup, so subtracting $(U,Q)$ from $(\widetilde P,P)$ shows $P-Q$ specializes $\delta$. Lines 50–63 place $Q$ in the specialization locus of $\widetilde P$. Stability now puts every $Q+b$ for $b\in H$ on $\sigma$.
3. **Control the field and height.** The nonvanishing test keeps leading coefficients nonzero in polynomial relations for the specialized coordinates. Adjoining these coordinates gives $[F':F]\le (G(G(m)))^{r+1}\le G^{\circ3}(m)\le A_6(g)$ (`P.M77211 456–465`). The finite set of bad places in `P.M52624 56–60` costs at most $\operatorname{boundaryCount}(z)+d\log R$ for an auxiliary positive integer $R$. `P.M77211 329–336, 431–455, 481–524` uses the good places, root height estimates and finally the sum of absolute coordinate heights multiplied by $[F':F]d$ to bound the projective height of $y$.

## How to get equations for an exceptional coset

`Statements.EffectiveFaltingsCosets 392–408, 424–426` requires homogeneous equations over $\overline{\mathbb Q}$ testing membership on all nonzero vectors. Both the infinite subgroup and its translate get degree bound $e(g)=(g+2)^{2(g+2)^2}$. There is no bound here on coefficient heights or the number of equations.

`P.M74223 43–56, 60–97` changes only the exceptional alternative via `.imp_left`. The proof recovers commutativity from an additive equivalence and specializes either input of the difference laws. Write $V_X$ for the geometric points on $X$. Starting with $PH\subseteq V_X$, `P.M89341 108–129, 148–156` **allows the subgroup to grow**. Put

$$
W=\{w:wH\subseteq V_X\},\qquad
H'=\{b:\forall w\in W,\ wb\in V_X\ \text{and}\ wb^{-1}\in V_X\}.
$$

For $w\in W$ and $h\in H$ we have $wh\in W$, so $(wb)h=(wh)b\in V_X$ whenever $b\in H'$. Thus $wb\in W$, giving closure under products. Inverses are built into the definition. Also $H\le H'$ and $P\in W$, so $H'$ remains infinite and $PH'\subseteq V_X$.

Lines 130–147 separate any outside vector from $H'$ by separating it from one image of $V_X$ under $Q\mapsto Qw^{-1}$ or $Q\mapsto wQ^{-1}$. For a candidate vector $a$ and input $y$, `P.M89341 61–106` uses equations

$$
a_b\sigma_i(y)=0,\qquad
a_bu_{j,b'}(y)-a_{b'}u_{j,b}(y)=0
$$

where $u_j$ are the specialized laws. A nonzero input solving these equations would map to $a$ projectively. For an image point the equations hold at every nonzero rescaling of the input, even though the law polynomials need not be homogeneous. This lets the proof separate out the homogeneous pieces. The equations remain linear in $a$.

`P.M61362 130–195, 197–222` brings homogeneous pieces to degree $m=g+1$ using coordinate powers. With $n=r+1$ and $D=n(nm+1)^n$, the proof uses a matrix indexed by degree-$D$ monomials. Its rows express these monomials as polynomial combinations of the equations at the chosen outside vector, so there the matrix is the identity. At an image point the monomial values on a nonzero solution give a nonzero kernel vector. Its determinant separates the two cases with degree at most $(D+1)^n$ (line 76). Homogeneous components give equations on the cone (`P.M61362 61–75` and `P.M89341 18–28`). For the translate, test $Q\in V_X$ and $QP^{-1}\in H'$, costing a factor $g$ in degree. `P.M61362 224–242` bounds even $(D+1)^n(g+2)$ by $e(g)$.

## Where the numerical bounds enter

`Statements.EffectiveFaltingsCosets 65, 320–369, 373–384` specifies $J(G)(b)=G^{\circ(G^{\circ99}(b))}(b)$ and $V=J^{\circ7}(B_0)$. With $s$ denoting `blockSize` and $c$ denoting `constantZero`,

$$
B_0(k)=(k+2)^{k+2}+\sum_{j=0}^k(c(s(j))+1)(s(j)+1).
$$

`P.M74759 16–35` assembles the four- and five-iteration bounds and the existence theorem. `P.M77791 43–55` supplies the six-iteration bound and computability. `P.M86270 9–19` gives $A_j(b)\le\operatorname{ack}(12+j,b+5)$. For the explicit Ackermann versions, `P.M88574 8–10, 18–23` invokes the abstract arguments again using comparisons `w540511 4 17` and `w540511 5 18`.

Finally, `Statements.EffectiveFaltingsCosetsProved 13–108` checks basic equalities and converts the abelian varieties, charts, forms and group law records in both directions. Lines 110–168 identify the public $V$ with `w048771`. Lines 170–215 transfer the remaining assertions and apply the reverse implications of the three equivalences. The `type_of%` expressions refer to the types of internal proofs. The geometric and arithmetic work is in the imported modules above.
