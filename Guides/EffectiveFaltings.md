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

Define $J(G)(b)=G^{\circ (G^{\circ99}(b))}(b)$, where the superscript denotes
repeated composition (`P.M51105 11`). The number of applications of $G$ is
not fixed. It grows at the input, since $G^{\circ99}(b)$ counts them. The
operator therefore acts on functions, and iterating it means composing $J$
with itself. It does not mean applying the resulting function to $b$ five
times. Each application of $J$ will cost one increment of the Ackermann
index, and a single final collapse will cost one more.

The base function already has the fivefold form needed for that cost
accounting. For the instantiated $B_0$ used in the source,
$B_0(k)\le(\operatorname{ack}4)^{\circ5}(k)$ (`P.M12325 77–89`).

One step of $J$ preserves this form. If $m\ge4$ and
$G(b)\le(\operatorname{ack}m)^{\circ5}(b)$ for every $b$, then
$J(G)(b)\le(\operatorname{ack}(m+1))^{\circ5}(b)$ (`P.M12325 20–21`).
Induction on the number of steps of $J$ gives
$J^{\circ i}(G)(b)\le(\operatorname{ack}(4+i))^{\circ5}(b)$ whenever the
hypothesis holds at $m=4$ (`P.M12325 44–49`). Nothing in the induction
changes the number five. Only the Ackermann index moves.

The fivefold iterate collapses to one Ackermann value by a separate lemma.
For every $m$, $n$ and $b$,
$(\operatorname{ack}m)^{\circ n}(b)\le\operatorname{ack}(m+1)(n+b)$,
by induction on $n$ (`P.M12325 7–12`). Applied once, at the end, with
$n=5$, this raises the index by one and adds five to the argument. It is
applied once, not after every step of $J$.

Now count the steps of $J$. The starting function is
$V=J^{\circ7}(B_0)$, in source notation $w235124$ applied to the same
instantiated base and size functions (`P.M51912 92–95` and
`P.M32890 153`). The final witness is $a=J^{\circ5}(V)$
(`P.M74759 30–32`). Combining the iterates gives $J^{\circ12}(B_0)$, and
the general bound in the source records the count in exactly this form:
$J^{\circ j}(V)(b)\le\operatorname{ack}(12+j)(b+5)$ for every $j$
(`P.M86270 9–14`). The $12$ is $4+7+1$: the base index $4$, the seven
steps already inside $V$, and the one final collapse of the fivefold
iterate. The argument shift $5$ is that same collapse, with $n=5$ in
`P.M12325 7–12`.

At $j=5$ this is $a(b)\le\operatorname{ack}17(b+5)$, which is the bound in
the public statement. The intermediate value
$V(g)\le\operatorname{ack}12(g+5)$, obtained from the same two lemmas at
$i=7$, is `P.M12325 91–93`. Computability is separate from the size bound:
`P.M77791 51–55` supplies computability of the unary iterate and of its
two-variable version, and the public theorem uses the first projection.

## How a closed set acquires equations and laws

`P.M91153 25–44` takes a finite set of generators of the vanishing ideal on each affine chart. At lines 61–104 each local polynomial $q$ is homogenized and multiplied by the chart coordinate $X_j$. Where $y_j=0$ this equation vanishes automatically. On the chart it evaluates to $y_j^{1+\deg q}$ times the local value, so vanishing tests the desired condition.

The law construction in `P.M49421 68–123` uses factors from both input charts and combines the formulas into a family indexed by triples of chart indices. `P.M37256 131–162` appends the equations for the ambient variety to the equations cutting out $X$ on it, then transfers completeness and correctness of the difference laws. This proves the second conjunct independently of the height estimate.

For the stronger demand that the exceptional subgroup and its translate themselves admit bounded-degree equations, see [Effective Faltings cosets](EffectiveFaltingsCosets.md).
