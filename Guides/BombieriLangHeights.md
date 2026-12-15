# Bombieri–Lang heights, from logarithmic forms to a search procedure

There are three kinds of output here. A point can have bounded height or satisfy a small polynomial relation. A large point can force the existence of a positive-dimensional model failing a general-type condition. Under a hyperbolicity hypothesis, a search procedure can return a numerical height bound.

`Statements.BombieriLangHeights 412–424` joins the following parts in this order. The three original statement files are byte-identical.

| Part and reading edition | Public predicate | Original theorem |
| --- | --- | --- |
| [C, project-05](../EntryPoints/project-05/BombieriLangHeightsC.lean#L62-L75) | `WithForms` | `w193599.w765667` |
| [A, project-04](../EntryPoints/project-04/BombieriLangHeightsA.lean#L169-L185) | `FromEquations` | `w623813.w765667` |
| [D, project-09](../EntryPoints/project-09/BombieriLangHeightsD.lean#L59-L69) | `ExplicitlyComputed` | `w349047.w765667` |

This guide traces the Alpöge–Anonymous–Claude originals. It is a source reading with inventory checks. No new compilation, independent verification of the underlying geometric estimates or execution of the search is claimed.

## With forms in project-05

Write $d=[F:\mathbb Q]$, $L_F=1+\log|\operatorname{disc}F|$ and use $h_F(y)$ for `logHeight y`. At size $g$, an integer polynomial is `Bounded` if its total degree is at most $g$ and its sum of absolute coefficients is at most $2^g$. A tuple is `Exceptional` if a nonzero such polynomial vanishes there. `Specialises x y` means that every integer polynomial relation at $x$ holds at $y$ (`Statements.BombieriLangHeights 13–26`).

The `Pair` at lines 68–83 has a characteristic-zero field $K$ generated over $\mathbb Q$ by nonzero coordinates $x_i$, with $x_0=1$, a basis $D_j$ of derivations, and homogeneous integer boundary polynomials $B_j$ of degrees $e_j$ with some $B_j(x)\ne0$. For multiplicative valuations set

$$
N_B(y)=\sum_{v:\,\forall j\,\exists b,\;v(B_j(y))<v(y_b)^{e_j}}\log Nv.
$$

Each qualifying place counts once. Here $Nv$ denotes the absolute norm of the prime ideal. The pair’s `truncCount` is $N_B/d$ (lines 107–110).

### The exact bound

`Statements.BombieriLangHeights 122–144, 156–164` selects $n$ algebraically independent coordinates $x_T$, with $n$ the size of the derivation basis. Each $x_i$ satisfies a bounded algebraic relation with $x_T$. The $r$ boundary polynomials are bounded and $M+r\le g$. For a tuple $u$ put $J(u)=\det(D_j(u_i)/u_i)$. Supply $n+1$ divisorial forms $f_i$ of level $m$ and twist zero with $m+n+1\le g$. The ratios $f_{i+1}/f_0$ are algebraically independent, and each $f_i/J(x_T)^m$ is a quotient of bounded polynomials in $x$ with nonzero denominator.

For every specialization $y$ in a number field, with $G(u)=\operatorname{ack}(17,u+5)$, either $y_T$ is exceptional at size $G(g)$ or

$$
\frac{h_F(y)}{d}\le G(g)\frac{N_B(y)}d+G(g+d)L_F.
$$

The application to [non-density](BombieriLangConjecture.md) uses a boundary with zero count.

### What makes a logarithmic form divisorial?

The second clause applies to any twist $k$. In `Statements.BombieriLangHeights 91–105`, `IsLogForm` writes $f/x_b^k$ locally on each chart as a sum of regular coefficients times products of $m$ logarithmic Jacobians. Each argument $u$ is nonzero. For every boundary equation, multiplying $u$ and $u^{-1}$ by a suitable power of that equation makes both regular locally.

The divisorial test asks for a **single** tuple $u$ with $J(u)\ne0$ and $f/(x_b^kJ(u)^m)\in O$ at the given valuation ring $O$ and chart with all $x_i/x_b\in O$. When a boundary equation is a unit there, all entries of $u$ must be units.

1. `P.M98187 13–43` puts the arguments of a finite family of local expressions into one list, adding $x_i/x_b$ and $1+x_i/x_b$. `P.M06974 11–41` uses these extra choices to ensure at least one admissible tuple.
2. Among admissible tuples choose one maximizing the multiplicative valuation of its determinant $J$. Every determinant occurring in the local expression, divided by $J$, belongs to $O$. A zero determinant gives zero. For a nonzero one the unit condition ensures it participated in the comparison.
3. Divide each of the $m$ factors by $J$. The local coefficients and the resulting products lie in $O$ (`P.M06974 43–79`). `P.M67226 10–11` and `P.M25194 26–34` apply the construction to a family of one form.

### Why the maximum determinant works

The extra entries are not decorative. In `P.M98187 19–24` the catalogue
$u$ enumerates, first, every argument $\mathcal C.u\,p\,a\,l\,i$ occurring in a
local expression, over all charts $p$, summands $a$, factors $l$ and argument
indices $i$, and, second, every ratio $x_i/x_b$ together with $1+x_i/x_b$.
The proof at `P.M98187 25–27` then applies `w674203` with exactly these two
coverage statements: every local argument occurs in $u$, and both kinds of
ratio occur in $u$.

Fix a chart $b$ and a valuation ring $O$. A candidate tuple $I$ is admissible
when $J(u\circ I)\ne0$ and, if some boundary equation $g_j$ is a unit at $O$,
every entry $u(I\,l)$ is a unit (`P.M06974 20–22`). An initial admissible
tuple already exists: the input at `P.M06974 23` supplies indices $S$ and
switches $e$ with nonzero determinant and the required unit property, and
$I_0$ selects $x_{S\,l}/x_b$ or $1+x_{S\,l}/x_b$ according to $e\,l$
(`P.M06974 24–38`). The two ratio shapes are both catalogued because the
initial tuple may need either one, entry by entry, to meet the unit condition.

Now choose an admissible $I$ maximising the valuation of $J(u\circ I)$
(`P.M06974 39–43`). For every determinant $J(\mathcal C.u\,p\,a\,l)$ in the
local expansions, the quotient by this maximal $J$ lies in $O$
(`P.M06974 49–63`). If that determinant is zero there is nothing to prove.
Otherwise coverage writes it as $J(u\circ I')$ for some $I'$, and $I'$ is
admissible: the unit condition is transported by `w584784`, using that the
scalar $s\,p$ is nonzero because its valuation is $1$ (`P.M06974 44–47`).
Maximality then gives $\mathrm{valuation}(J(u\circ I'))\le\mathrm{valuation}(J)$,
which is exactly membership of the quotient in $O$.

The expansion `𝒞.expand` writes $f_i/x_b^k$ as $(s\,p)^{-1}$ times a sum of
coefficients times products of these determinants (`P.M06974 64–68`).
Dividing by $J^m$ replaces each product by a product of quotients in $O$
(`P.M06974 69–75`). The remaining factors are in $O$ as well: $(s\,p)^{-1}$
because $s\,p$ has valuation $1$, and the coefficients by `w492101`
(`P.M06974 76–79`). Thus the single tuple $u\circ I$ passes the divisorial
test at $O$ and $b$. Packaging is at `P.M67226 10–11`; `P.M25194 26–34`
specialises the family statement to one form, applying it with $N=1$ and
extracting component $0$.

### Why the point height can be isolated

`P.M54371 33–57` chooses integer polynomials $p_i$ representing the $f_i$ up to a common multiplier. Write $X=h_F(y)/d$, $Y=h_F((p_i(y))_i)/d$, $t=N_B(y)/d$ and $A=G_0(2g)$ for the intermediate bound function. Outside an exceptional relation the comparison gives $X\le A(1+Y)$.

`P.M93061 14–38` chooses $g'+1=2A$ for the next estimate. Outside a second exceptional relation it gives $Y\le mt+X/(2A)+R$, where $R$ is the error term. Substitution leaves only $X/2$ on the right. Thus

$$
X\le 2Am\,t+2A(1+R).
$$

The arithmetic is isolated at `P.M54371 13–20`. `P.M15044 51–57` enlarges the exceptional size and both coefficients using `P.M25194 24`. `Statements.BombieriLangHeightsProvedC 21–35` converts the pair records and combines the bound with the implication about forms.

## From equations in project-04

The seven clauses below use **unnormalized** `logHeight` and boundary counts. For the stated function $G$ their numerical bound has the form
$h_F(y)\le G(g)N_B(y)+G(g+d)L_F$, with the first term omitted in the indicated rows.

| Namespace and clause | $G(u)$ | Boundary term | Alternative to the height bound |
| --- | --- | --- | --- |
| Projective `Level` | $\operatorname{ack}(19,u+5)$ | yes | bounded relation |
| Projective `General` | $\operatorname{ack}(19,u+5)$ | omitted | bounded relation |
| Projective `Special` | $\operatorname{ack}(21,u+5)$ | omitted | a model failing general type |
| Projective `Hyperbolic` | $\operatorname{ack}(21,u+6)$ | omitted | none |
| Logarithmic `General` | $\operatorname{ack}(19,u+5)$ | yes | bounded relation |
| Logarithmic `Special` | $\operatorname{ack}(21,u+5)$ | yes | a model failing log general type |
| Logarithmic `Hyperbolic` | $\operatorname{ack}(21,u+5)$ | yes | none |

`Statements.BombieriLangHeights 176–209, 311–337, 349–376` gives the precise hypotheses. A `Site` consists of generating coordinates $x$ with $x_0=1$, a selected transcendence basis $x_T$ and its dual derivations. Other coordinates may be zero. `Size g` supplies bounded algebraic relations for all coordinates over $x_T$. For the level and logarithmic general clauses, boundary data have $M+r\le g$ and bounded homogeneous equations with at least one nonzero at $x$.

### Level, general type and the exceptional model

`Level` takes a positive $m\le g$ and $n+1$ sections of twist zero with independent ratios. `General` replaces explicit sections with a general-type hypothesis. The logarithmic version uses boundary equations of one degree and the logarithmic forms of lines 257–267. In each case the conclusion is for specializations $y$ and the exceptional size for $y_T$ is $G(g)$.

`P.M03969 28–46` and `P.M97239 19–27` assemble the two families. For positive dimension the supplied level estimates use $n\operatorname{ack}(9,n+1)$ in the projective argument and $n\,2^{2^{n+12}}$ in the logarithmic one (`P.M28944 6–12`, `P.M71396 6–13`, `P.M72515 53–82` and `P.M59138 8–32`). The level conditions are spelled out in `P.M92743 16–20` and `P.M06414 31–34`. These are imported geometric inputs.

`P.M35194 59–81` supplies the constant boundary equation 1 of degree zero, whose count is zero, to derive the projective estimate. `P.M28670 26–46` keeps the boundary in the logarithmic case. In dimension zero both arguments use level one and an empty family of ratios.

`Special` starts with a point $y_0=1$, without a given site. In the log case require some $B_j(y)\ne0$. `P.M35194 83–99` and `P.M28670 48–66` obtain an auxiliary site specializing to $y$ such that a sufficiently small nonzero relation on the selected coordinates of $y$ is impossible. If the general estimate applies, this removes its exceptional branch. Otherwise the proof returns a site of positive dimension and size at most $G(g)$ failing the corresponding general-type condition. In addition to specialization, **every size-$g$ relation at $y$ holds at the generic tuple**. The last lines prove this reverse implication by turning any failure into a forbidden small relation.

### How hyperbolicity excludes that model

`Statements.BombieriLangHeights 223–224, 236–243` defines two analytic tests. `NoEntireCurve` requires projective constancy of every entire map into the set. `HyperbolicModulo` uses chains of holomorphic disks. Nonzero rescaling costs zero, and a disk step from 0 to $a$ costs $\log((1+|a|)/(1-|a|))$. Points connected at arbitrarily small cost must be proportional or both belong to the exceptional set.

Both versions use integer polynomials with a parameter $\theta$ of weight zero and projective coordinates of weight one. The parameter satisfies a nonzero size-$g$ integer relation. See lines 281–294, 306–308, 325–329 and 365–370.

* **Projective.** Use the nonzero solutions of the size-$g$ equations. Assume $M\le g$. Require either `NoEntireCurve` or hyperbolicity modulo an additional form $h$ with $h(y)\ne0$, after embedding the coefficient field in $\mathbb C$. `P.M89375 81–107` normalizes a nonzero coordinate and adds $\theta$ at size $g+1$. This explains the shift $+6$. In `P.M06151 9–33` the putative exceptional model lies in the original cone. Its homogeneous relations specialize to the point, so $h$ cannot vanish identically on it. The corresponding geometric input contradicts failure of general type.
* **Logarithmic.** Here $\theta$ is an algebraic integer, $M+r\le g$, and both the defining equations and the boundary equations have size at most $g$. The cone requires the given equations to vanish and some boundary equation to be nonzero. Require hyperbolicity modulo $h=0$ and $h(y)\ne0$. `P.M08862 339–366, 384–397` lifts the point and replaces $r$ boundary equations of degree $e$ by $r(M+1)$ of degree $e+1$. Hyperbolicity excludes the exceptional site. `P.M28292 235–260` states the crucial comparison that the lifted count is at most the original boundary count. The original height is at most the lifted height.

The auxiliary form $h$ has its own size parameter in both clauses. `Statements.BombieriLangHeightsProvedA 39–58, 94–106` converts `Site` records, translates disk chains by induction in both directions and assembles the seven results.

## Explicit computation in project-09

`Statements.BombieriLangHeights 384–408` encodes a polynomial as a list of signed monomials. A monomial lists indices into $(t,y_0,\ldots,y_{N-1})$ with missing indices read as zero. For the special polynomial $w$ all indices are instead evaluated at the same argument.

The claim is existence of a **partial recursive** function on $((N,w,G,H),d)$. Assume the univariate $w$ is irreducible over $\mathbb Q$ with complex root $\theta$. The zero sets of the two lists $G,H$ at $\theta$ must be closed under complex scaling, and $Z_G(\theta)\setminus\{0\}$ must be hyperbolic modulo $Z_H(\theta)$. For each $d$ the function then returns a natural $C$ such that for every degree-$d$ number field, every root $t$ there and every $y\in Z_G(t)\setminus Z_H(t)$,

$$
h_F(y)\le C L_F.
$$

The procedure takes neither $\theta$ nor a proof of hyperbolicity as input. The theorem guarantees termination under the hypotheses. It gives no general decision procedure for hyperbolicity.

1. `P.M70967 11–25, 120–133` encodes each chart by $w(x_0)=0$, the equations in $G$, nonvanishing of some member of $H$ and $x_{b+1}=1$. Irreducibility lets the proof transfer the field condition between conjugate roots.
2. `P.M55803 10–25` specifies a recursively enumerable predicate on chart data and a witness $s$, with a computable bound $c(s,d)$. A witness gives a height estimate. A witness exists if each field generated by the chart coordinates satisfies `w206673`. This condition asks, for each positive-size basis of derivations, for functions with independent ratios lying in the valuation-ring spans of products of Jacobian determinants. `P.M80750 15–27` supplies this search result and the geometric comparison.
3. `P.M13578 27–65` searches for a list of witnesses, one for each $b<N$, and a common upper bound on all $c(s_b,d)$. Their sum proves existence. The partial function projects out the bound from a successful search.
4. Lines 66–121 handle $y=0$ directly. Otherwise choose $y_b\ne0$, embed the number field so $t$ maps to $\theta$, and apply the chart bound to $(t,y/y_b)$. Scalar closure preserves membership in the first cone and exclusion from the second. The height of $(1,t,y/y_b)$ dominates that of $y$.

`Statements.BombieriLangHeightsProvedD 13–38` transfers the chain condition and retains the same function and partial recursiveness proof. For the next step from a height alternative to one polynomial, see [the hypersurface guide](BombieriLangHypersurface.md).

## Reading the originals

Use parts 5, 6, 7, 9 and 10 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to inspect the height comparison, the construction of a special model and the search.

```sh
python3 scripts/inventory.py --read . project-05 P.M54371 | cat -n | sed -n '13,51p'
python3 scripts/inventory.py --read . project-04 P.M35194 | cat -n | sed -n '83,99p'
python3 scripts/inventory.py --read . project-09 P.M13578 | cat -n | sed -n '27,65p'
```
