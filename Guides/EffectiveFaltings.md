# Effective Faltings and the points outside infinite cosets

Why can a point of very large height be exceptional? The proof constructs a second point over an auxiliary field and examines how derivations act on the values of invariant differential forms there. One branch produces a nonzero determinant and a height bound. The other produces an infinite translation stabilizer. **Specialization brings the stabilizer back to the original point.**

This guide traces the Alpöge–Anonymous–Claude `project-02` source. The [reading edition](../EntryPoints/project-02/EffectiveFaltings.lean#L16-L68) names the inputs to the final theorem. The numbered references below are to the original modules. This is source inspection, without a new Lean build or independent verification of the imported height and geometry results.

## What is effective here?

Read `Statements.EffectiveFaltings 14–20, 33–56`. The base field $F$ is a number field inside the chosen $\overline{\mathbb Q}$. An abelian variety $A$ is represented by a group object over $\operatorname{Spec}F$ with a proper, geometrically integral structure morphism. The input includes $r+1$ affine charts. A coordinate vector $y$ for $P$ must have a unit coordinate $y_j$ on a chart containing $P$, and $y_i/y_j$ must equal the specified ratio function evaluated at $P$.

The height estimate at lines 89–105 takes a presentation of a set $X$.

* The $m$ homogeneous equations $\sigma_i$ over $F$ characterize exactly the nonzero algebraic coordinate vectors representing points in $X$. Different equations may have different degrees.
* There are $n$ tuples of polynomials in two blocks of $r+1$ variables. On any pair of points of $X$, at least one output coordinate must be nonzero. **Every** tuple with a nonzero entry must represent $P Q^{-1}$. The source calls these addition laws and uses the difference operation. The law hypothesis tests the given coordinate representatives without imposing a separate homogeneity assumption on the law polynomials.
* The size parameter $g$ bounds $m+n+r$ and every equation and law degree. Its role here is a bound on the presentation. It need not equal the dimension of $A$.

For $P$ in $X$ with coordinates $z$ defined over $F$, write $d=[F:\mathbb Q]$ and put

$$
S=\sum_i c(\sigma_i)+\sum_{j,l}c(\operatorname{law}_{jl}),
\qquad
c(f)=\sum_{\alpha\in\operatorname{supp} f}
   \operatorname{logHeight}_1(f_\alpha).
$$

The definition of $c$ is at lines 78–79. The theorem gives at least one of two conclusions.

1. Some infinite subgroup $H$ of $A(\overline{\mathbb Q})$ has $PH\subseteq X$.
2. The supplied vector satisfies
   $$
   \operatorname{logHeight}(z)
   \le a(g)S+a(g+d)\big(1+\log|\operatorname{disc}F|\big).
   $$

The public formula has no division by $d$. The subgroup consists of geometric points and need not consist of $F$-rational points. For a set containing no such infinite coset, every input point satisfies the bound. The theorem does not output a count of points or a list of subgroups.

Lines 107–120 add two important quantifiers. A single computable function $a$ works for all these inputs and satisfies $a(b)\le\operatorname{ack}(17,b+5)$. Separately, for each closed $X$ and given charts, equations and laws exist. The existence clause supplies no numerical cap on their degrees or coefficient heights. To use the displayed inequality one must still know the presentation.

The [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and [inventory command](../CONTRIBUTING.md#trace-the-mathematics) let you read the original arguments alongside the adapters. For example, with parts 2, 3 and 4 of the archive series in the current directory, run

```sh
python3 scripts/inventory.py --read . project-02 P.M37256 | cat -n | sed -n '85,129p'
python3 scripts/inventory.py --read . project-02 P.M69583 | cat -n | sed -n '249,302p'
```

## Crossing the wrapper

`Statements.EffectiveFaltingsDefinitions 12–19` checks six elementary definitions by `rfl`. The public and internal variety and chart records have separate names. Lines 21–35 rebuild the records in both directions, retaining the group object, structure proofs, domains, ratios and chart axioms. Lines 37–50 prove two logical equivalences by applying the input theorem to the converted records.

`Statements.EffectiveFaltingsProved 13–27` identifies the two-variable coefficient with $(g,d)\mapsto a(g+d)$, then takes the reverse directions of those equivalences with `.mpr`. The two mathematical proofs are `w000626` and `w284056` in `P.M74759 30–35`. The first obtains the disjunction, and the second produces the presentation for a closed set.

## From laws to a differential criterion

1. **Change the model of points.** `P.M26622 126–138` translates chart coordinates into a projective presentation by dividing by a nonzero coordinate. `P.M47112 10–28` constructs the system of forms, taking every boundary set $\Lambda_b$ empty. The proof at `P.M37256 85–109` uses an additive equivalence $f$ to send $PQ^{-1}$ to $f(P)-f(Q)$. A subtle step at lines 90–97 turns the existential description of the zero locus into a test for a *specified* point. Two points represented by the same vector agree after applying $f$, hence agree by injectivity.
2. **Control the form coefficients using the given laws.** `P.M66864 106–150` splits the laws by degree in each block, indexing the pieces by $n(g+1)^2$ choices. It constructs a family of degree $2g$ forms with no common nonzero zero and places its size within $(g+2)^4$. The input specified at `P.M29544 75–80` yields identities $\sum_i a_i f_i=X_b^N$ with controlled degrees and coefficient heights. On the chart $X_b=1$, this gives a way to combine local formulas without choosing a single denominator that works everywhere.
3. **Express the differential forms.** See `P.M66864 151–184` and the target at `P.M29544 15–22`. On a normalized point $x_o=1$, the form values are linear combinations, with a fixed matrix $\mu$, of
   $$
   \sum_l c_{iol}(x)\,D(x_l).
   $$
   This is why the bound can use the supplied laws even though the intermediate theorem refers to coefficients of differential forms.

## The split that produces the exceptional coset

The four-iteration estimate `w290243` in `P.M74759 16–19` invokes `w539312`. Its target is `P.M29544 66–73`. The long argument in `P.M69583` is easiest to read from its case split at lines 252–253.

First choose $z_o\ne0$, normalize $x_l=z_l/z_o$, and collect the coefficients of the equations and the $c_{ibl}$ into one tuple (`P.M69583 184–205`). An auxiliary construction supplies two fields $K,K_0$, a tuple $W$ over $K$, and a point $P_0$ over $K_0$ (`P.M29544 26–40` and `P.M69583 229–251`). The construction controls which bounded polynomials remain nonzero under specialization. The distinction between the two fields matters for the determinant below.

Let $E=\overline{\mathbb Q}$ and let $w(u)$ be the tuple of form values at $P_0$ on an $E$-derivation $u$ of $K_0$. The test in `P.M54019 14–15` asks whether there is a nonzero derivation $D$ with

$$
\forall u\ \exists s,\qquad (D(w(u)_a))_a=w(s).
$$

**If such a derivation exists**, let $Z$ be the set of $E$-points specializing $P_0$, and $H$ its translation stabilizer (`P.M10593 61–63`). The key theorem in `P.M39556 155–221` constructs an auxiliary point $\delta$ with nonzero differential. It obtains infinitely many specializations of $\delta$, fixes one $c_0$, and injects them into $H$ by $c\mapsto c-c_0$. The nontrivial inclusion of these differences in the stabilizer uses the input at lines 218–219. Back in `P.M69583 254–263` the original $P$ belongs to $Z$. Therefore $P+H\subseteq Z$, and the equations $\sigma_i$ vanish throughout that translate.

**Otherwise**, the spanning condition and the absence of such a $D$ give the two linear conditions at `P.M69583 282–302`. The proof selects rows $J$ and forms determinants $f_s$ of matrices of differential values, indexed by an optional extra index (`P.M69583 383–385`). At line 412 it proves

$$
\det\left(D_t\!\left(\frac{f_{\mathrm{some}(s)}}{f_{\mathrm{none}}}\right)\right)_{s,t\in T}\ne0.
$$

The height input at `P.M29544 42–60` uses this determinant to produce an auxiliary polynomial nonzero at $W$ and a bound for suitable specializations avoiding its zero locus. `P.M69583 498–519` verifies nonvanishing for the original coefficient and point tuple using the earlier size control. Lines 520–544 recover the original projective height by invariance under scaling and sum the coefficient contributions.

Finally `P.M37256 111–129` pulls an infinite subgroup back through $f$, or uses the height estimate with zero boundary contribution. For $G$ the four-iteration function, the intermediate size is $G(g)+3g+1$ and the sum of the $(r+1)^3$ auxiliary coefficient heights is bounded by $(r+1)^3G(g)(S+d)$. See `P.M29544 89–91` for the individual coefficient estimate. Lines 32–57 of `P.M37256` explain how the next iteration absorbs these factors.

## Why the Ackermann index is 17

The proof starts at index $4$ and ends at $4+7+5+1=17$. The seven and
the five count applications of the same operator $J$. The final one
converts a bound with five iterates of an Ackermann function to a bound
with a single Ackermann value.

For a function $G:\mathbb N\to\mathbb N$, write $G^{\circ n}$ for its
$n$-fold iterate. The rule in `P.M51105 11` is

$$
J(G)(b)=G^{\circ (G^{\circ 99}(b))}(b).
$$

To evaluate it, first compute $r=G^{\circ 99}(b)$. Start again at $b$ and
apply $G$ exactly $r$ times. To form $J^{\circ 2}(G)$, repeat that whole
construction with $J(G)$ as the new function.

Write $A_m(b)=\operatorname{ack}(m,b)$. The [growth lemmas](../Edition/P/Vojta/A/AckermannBoundsForEffectiveGrowth.lean)
keep the number of iterates fixed while the index changes.

* **Base.** The chosen $B_0$ satisfies $B_0(b)\le A_4^{\circ 5}(b)$ for every natural $b$ (`P.M12325 77–89`).
* **One step.** If $m\ge4$ and $G(b)\le A_m^{\circ 5}(b)$ for every $b$, then $J(G)(b)\le A_{m+1}^{\circ 5}(b)$ for every $b$ (`P.M12325 20–42`).
* **Induction.** For every $i,b\in\mathbb N$, this gives $J^{\circ i}(B_0)(b)\le A_{4+i}^{\circ 5}(b)$ (`P.M12325 44–49`).

The starting function $V=J^{\circ7}(B_0)$ already contains seven steps
(`P.M51912 92–95` and `P.M32890 153`). The final witness is
$a=J^{\circ5}(V)$ (`P.M74759 30–32`). Thus the induction alone gives
$a(b)\le A_{16}^{\circ 5}(b)$.

The last step also explains the shift in the argument. Induction on $n$
gives $A_m^{\circ n}(b)\le A_{m+1}(n+b)$ for all $m,n,b\in\mathbb N$
(`P.M12325 7–12`). Apply this once with $n=5$ to obtain
$a(b)\le A_{17}(b+5)$. More generally, the [bound after $j$ additional steps](../Edition/P/Arithmetic/A/AckermannBoundsForVojtaJumpTowers.lean)
is $J^{\circ j}(V)(b)\le A_{12+j}(b+5)$ (`P.M86270 9–14`). The case
$j=0$ recovers the estimate for $V$ in `P.M12325 91–93`.

The [public proof](../Edition/Statements/EffectiveFaltingsProved.lean)
uses the bound at $j=5$. For computability it takes the first projection
of a separate [pair of computability results](../Edition/P/Arithmetic/J/JumpIterateStepBounds.lean)
(`P.M77791 51–55` and `Statements.EffectiveFaltingsProved 22–24`).

## How a closed set acquires equations and laws

`P.M91153 25–44` takes a finite set of generators of the vanishing ideal on each affine chart. At lines 61–104 each local polynomial $q$ is homogenized and multiplied by the chart coordinate $X_j$. Where $y_j=0$ this equation vanishes automatically. On the chart it evaluates to $y_j^{1+\deg q}$ times the local value, so vanishing tests the desired condition.

The law construction in `P.M49421 68–123` uses factors from both input charts and combines the formulas into a family indexed by triples of chart indices. `P.M37256 131–162` appends the equations for the ambient variety to the equations cutting out $X$ on it, then transfers completeness and correctness of the difference laws. This proves the second conjunct independently of the height estimate.

### Gluing the difference laws chart by chart

The source constructs the laws without listing their coefficients. A [general construction](../Edition/P/Consequences/C/ChartwiseSubtractionLaw.lean#L18-L113) produces them for any projective model whose chart conditions are open. `P.M47112 14` takes its output, and lines 39–43 install it as the subtraction law of the realized group ([reading](../Edition/P/Consequences/P/ProjectiveModelGroupAssembly.lean#L19-L48)). `P.M37256 142` then passes the law on.

Fix two chart indices $b,b'$ in use (`P.M49421 13–17`). Let $A$ be the quotient of $k[X_0,\dots,X_r,Y_0,\dots,Y_r]$ by $X_b-1$, $Y_{b'}-1$ and the chart equations in each block (`P.M55056 13–16`). Over $A$ there is a [universal pair](../Edition/P/Consequences/U/UniversalPairsOfChartPoints.lean#L18-L60). It consists of a point $P_0$ with chart-$b$ coordinates $X$ and a point $Q_0$ with chart-$b'$ coordinates $Y$ (lines 22–42). Let $P,Q$ be points over a field $L$ with representatives $x,y$ such that $x_by_{b'}\ne0$. Evaluation at $(x/x_b,\,y/y_{b'})$ is then an algebra map $\varphi:A\to L$ (lines 44–55). It sends $P_0-Q_0$ to $P-Q$ (`P.M49421 79–82`).

Passing through $A$ makes the argument uniform. Every normalized pair over every field factors through $A$, so one finite computation over $A$ gives formulas that hold over all fields at once. However, $A$ is only a ring. Over $A$ the difference $P_0-Q_0$ need not lie on any single chart. The cover axiom says only that each point over a *field* lies on some chart. The next three steps deal with this.

1. **A partition of unity.** For each chart $j$, the openness axiom supplies an ideal $J_j\subseteq A$ with the following property (`P.M49421 26`). After any base change, the image of $P_0-Q_0$ lies on chart $j$ exactly when $J_j$ generates the unit ideal. Together these ideals generate $A$. If they did not, they would lie in a maximal ideal $\mathfrak m$. Over the field $A/\mathfrak m$ the image of $P_0-Q_0$ lies on some chart $j$, yet $J_j$ maps to zero (lines 27–38). Hence
   $$
   \sum_j g_j=1,\qquad g_j\in J_j
   $$
   (lines 39–41).
2. **Local formulas.** After $g_j$ is inverted, the difference lies on chart $j$. Clearing denominators in its coordinates gives $N_j$ and $z_{j0},\dots,z_{jr}\in A$ (lines 42–61). Whenever $\varphi(g_j)\ne0$, the chart-$j$ coordinates of $\varphi(P_0-Q_0)$ are $\varphi(z_{jl})/\varphi(g_j)^{N_j}$.
3. **Back to two blocks of variables.** Choose polynomial lifts of each $g_j$ and each $z_{jl}$. Their product $p_{jl}$ lifts $g_jz_{jl}$. Let $p$ be any polynomial. For every sufficiently large $D$, the [clearing lemma](../Edition/P/Consequences/C/ClearingTwoChartDenominators.lean#L17-L21) at `P.M69356 12–16` gives $H$ with
   $$
   H(x,y)=(x_by_{b'})^D\,p\!\left(\frac{x}{x_b},\frac{y}{y_{b'}}\right)
   \qquad\text{whenever } x_by_{b'}\ne0.
   $$
   Apply this to each $p_{jl}$. One $D$ serves every pair $(j,l)$, and the law is $\operatorname{law}_{jl}=X_bY_{b'}H_{jl}$ (`P.M49421 63–68`). On representatives (lines 69–85),
   $$
   \operatorname{law}_{jl}(x,y)=x_by_{b'}(x_by_{b'})^D\,\varphi(g_j)\,\varphi(z_{jl}).
   $$

The extra factor $X_bY_{b'}$ replaces a chart hypothesis. A nonzero output forces $x_b\ne0$ and $y_{b'}\ne0$ (lines 96–97), so $\varphi$ exists without any assumption about which charts contain $P$ and $Q$. Then $\varphi(g_j)\ne0$. The output equals the chart-$j$ coordinate vector of $P-Q$ times the nonzero scalar $x_by_{b'}(x_by_{b'})^D\varphi(g_j)^{N_j+1}$ (lines 98–108). By `P.M55056 66–72`, a nonzero multiple of chart coordinates represents the same point. This gives correctness.

For completeness, suppose that $P$ lies on chart $b$ and $Q$ on chart $b'$. Applying $\varphi$ to the partition of unity gives $\sum_j\varphi(g_j)=1$, so some $\varphi(g_j)$ is nonzero. The $j$-th chart coordinate of $P-Q$ equals $1$. Hence $\varphi(z_{jj})=\varphi(g_j)^{N_j}\ne0$, and the entry $\operatorname{law}_{jj}$ is nonzero (lines 87–95).

If chart $b$ or $b'$ is not one of the charts in use, the family is zero (lines 18–21). [Finally](../Edition/P/Consequences/C/ChartwiseSubtractionLaw.lean#L117-L128), `P.M49421 112–123` concatenates the families over all pairs $(b,b')$. The result consists of $(r+1)^3$ laws indexed by triples $(b,b',j)$, each with $r+1$ output coordinates:

$$
\operatorname{law}_{(b,b',j),\,l}=X_bY_{b'}H^{(b,b')}_{jl},\qquad 0\le b,b',j,l\le r.
$$

To prove completeness, take $b$ and $b'$ to be the charts representing $P$ and $Q$. For any triple with at least one nonzero output coordinate, the entire output vector represents $P-Q$.

No step tracks a degree or a coefficient height. The elements $g_j$ come from a maximal-ideal argument, and the exponents $N_j$ come from a localization. This is one reason why the existence clause supplies no numerical cap.

For the stronger demand that the exceptional subgroup and its translate themselves admit bounded-degree equations, see [Effective Faltings cosets](EffectiveFaltingsCosets.md).
