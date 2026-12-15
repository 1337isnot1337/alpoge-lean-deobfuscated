# Uniform Mordell count and the role of the field discriminant

A height bound involving the discriminant of a number field does not immediately give a count uniform in the field degree. Fields of a fixed degree can have arbitrarily large discriminant. The key step here is to **group points by the fields generated as their heights increase**. Each group then supplies its own bound on the discriminant of the field needed to count it.

This guide follows project 08 of the Alpöge–Anonymous–Claude source. It describes the proof structure and the inputs it uses, without a new Lean build or independent verification.

## The bound as stated

Let $F$ be a number field of degree $d$ and $C/F$ a smooth proper geometrically integral curve of genus $g\ge2$. The genus is the dimension of the space of everywhere regular differentials. A rational point is a section of the structure map to $\operatorname{Spec}F$ (`Statements.UniformMordellCount 27–42` and `Statements.UniformMordellCount 54–58`).

Write $A(m,n)$ for Lean's `ack m n` and $f^{[r]}$ for $r$-fold iteration. Define

$$
G_0(b)=A(4b+21,b+5),\qquad
J(f)(b)=f^{[f^{[99]}(b)]}(b),\qquad
G_i=J^{[i]}(G_0).
$$

Then the theorem asserts

$$
\# C(F)\le G_{16}(g+d).
$$

The inner 99 iterations determine **how many times** to iterate $f$ starting again at $b$. The outer 16 iterations act on functions. For genus two over $\mathbb Q$, the input is $3$ and the starting value is $G_0(3)=A(33,8)$. The final bound uses $G_{16}(3)$. These are upper bounds, with no claim of asymptotic optimality. Finiteness is part of the conclusion because `ENat.card` allows infinity (`Statements.UniformMordellCount 12–19`, `Statements.UniformMordellCount 62–63` and `Statements.UniformMordellCount 70–71`).

The [reading edition](../EntryPoints/project-08/UniformMordellCount.lean#L32-L44) uses `Statements.UniformMordellCountDefinitions 20–33` to transport the point count. In `P.M25770 7–9` the count and a separate conditional model theorem are adjacent. The model theorem belongs to [Uniform Mordell Count Sharp](UniformMordellCountSharp.md).

## Pass to a function field

Put $K=F(C)$. The function-field formulation counts valuation rings $O\subset K$ containing $F$ for which every residue is represented by an element of $F$. It computes the genus using differentials regular in all valuation rings containing $F$ (`P.M52362 13–23`). The equivalence with points and agreement of the two spaces of forms are inputs in `P.M78056 26–28`. They give equality of genera and cardinalities in `P.M46015 11–19`.

The proof uses a model $P(T,Y)$ with $K=F(t,y)$, $t$ transcendental, $P(t,y)=0$ and $0<\deg_Y P=[K:F(t)]$. Both the $Y$-degree and every coefficient's $T$-degree are at most $n=12g^3$. Write $h(z)=\mathrm{logHeight}_1(z)/d$ over $F$, with the corresponding degree normalization over subfields, and $h_P$ for the **sum** of the absolute logarithmic heights of its scalar coefficients (`P.M52362 27–38` and `P.M25834 65`).

Why does genus at least two help? Two independent regular differentials written as $s_1\,dt_0,s_2\,dt_0$ yield the parameter $s_2/s_1$. If it were algebraic over $F$ it would belong to $F$ by the constant-field condition, contradicting independence. See `P.M52603 14–37` and the model construction at `P.M52603 54–62`, used at `P.M84528 247`. Among models of these degrees, `P.M94224 65–77` chooses one with height within one of the infimum. This will allow comparison with a second model.

For a rational place $O$ write $t_O,y_O$ for the values of the generators. The source assigns value **zero at a pole** (`P.M25834 17`). This matters when counting fibers. The evaluation lemma `P.M09629 10–14` bounds the number with any prescribed value of $t_O$ by $2[K:F(t)]\le2n$.

## The arithmetic input

The proof of the counting step `w107846` in `P.M20793 458–499` takes several inputs. Denote their common bounding function by $G$, and write $L_E=\log|\operatorname{disc}E|$. Two important estimates are `P.M25834 164–176`. In the counting application the error parameter is

$$
m=\max\{0,L_E/(r+1)+G(r)\}
$$

for a sufficiently large integer $r\ge[E:\mathbb Q]$. The source uses `P.M19707 32–42` with its second choice of error.

* **Large values.** With $a=G(n)$, at most $G(n+G(r))$ places have $h(t_O)+h(y_O)>a(1+h_P+m)$. In its proof, `P.M50494 49–55` uses a ratio of independent functions with nonzero derivative.
* **A second model.** Suppose $H\ge h_P$, a set $T$ satisfies $h(t_O)\le H$ throughout, $r\ge G(n+q)$ and $\#T>G(n+q+G(r))$. Then there is a model of the original degree bound with height at most
  $E_1=H/(q+1)+a m+G(n+q)$.
  There is also a place in $T$ with $h(t_O)+h(y_O)\le a h_P+E_1$. The proof returns both witnesses together at `P.M51829 451–475`.

The estimates use a determinant inequality for points satisfying polynomial relations. The tangent vectors are normalized to the identity on the free coordinates. A selected minor is $\det(v_s(I_j)/x_{I_j})_{s,j}$ (`P.M19707 14–21` and `P.M82343 17–18`). Starting from `P.M54094 10–17`, the proof needs an estimate on a fiber with parameters held fixed. It selects $3(r+1)$ samples at complexity $r$, combines them to avoid an exceptional polynomial relation, and applies the determinant estimate once to the combined tuple (`P.M73923 162–185`). Splitting the heights and the discriminant term across the samples gives the error $L_E/(r+1)+G(r)$ (`P.M73923 236–251`). This small coefficient on $L_E$ is essential below.

## Count values in order of increasing height

First fix an arbitrary finite set $S$ of rational places. Put $s(O)=h(t_O)+h(y_O)$ and let

$$
E_O=\mathbb Q\bigl(\text{coefficients of }P,\,
t_{O'},y_{O'}\ \text{for }O'\in S\text{ with }s(O')\le s(O)\bigr).
$$

The fields are nested. Two of the same degree are equal because one contains the other. For each nonempty degree group $k$ choose a place of minimal $s$ and call the minimum $\sigma$. The common field $E$ of that group is generated by elements of height at most $h_P+\sigma$. Every place in the group has both coordinates in $E$, even if its own height is much larger (`P.M20793 317–362`).

For example, if $F$ is quadratic and the model has rational coefficients, the fields start at $\mathbb Q$ if the lowest group has rational evaluations. As soon as a nonrational coordinate appears, all subsequent fields are $F$. The proof pays for the discriminant of $F$ using the height at this first transition.

The descent statement `P.M09629 16–24` preserves genus and lets models over $E$ be lifted back to $F$. Apart from at most $G(n)$ exceptional places, the coordinate pairs in the group occur on the descended model. Its height remains $h_P$, and the near-minimality comparison survives. The discriminant bound for generators in `P.M78596 23–26` now gives

$$
L_E\le G(k)(1+h_P+\sigma).
$$

See `P.M20793 244–266`. This explains why the proof takes the *smallest* height in each group.

### Eliminating the remaining height dependence

Set $q=4(a+2)^2$, $r=G(n+q+k)+4(a+2)aG(k)$ and $\Lambda=a(1+h_P+m)$. The group splits into the exceptional places, those above $\Lambda$, and the interval $\sigma\le s(O)\le\Lambda$ (`P.M20793 272–305`). The first two counts are controlled already.

For the interval, a small set is counted directly. If there are more than $G(n+q+G(r))$ such places, apply the second-model estimate with $H=\Lambda+h_P$. Near-minimality of $P$ and the lower endpoint of the interval give

$$
h_P\le E_1+1,\qquad \sigma\le a h_P+E_1.
$$

The point of choosing $r$ and $q$ so large is that two contributions proportional to $1+h_P+\sigma$ can each be kept to a quarter. Writing $e=G(r)$ and $c=G(n+q)$, the elementary estimate `P.M20793 74–105` gives

$$
h_P+\sigma\le 1+2\bigl(ae+(a+2)(ae+c)+a+1\bigr).
$$

The substitutions are in `P.M20793 158–210`. Now $\Lambda$ is bounded in terms of $g,k,G$ alone. The bounded-height count from `P.M78596 23–26` bounds the number of possible $t_O$ in $E$ (`P.M20793 211–227`).

## Recover the point count and its growth rate

The group bounds are summed for $0\le k\le d$. Since any excess of distinct values would be witnessed by a finite subset, the estimate holds for the whole image (`P.M20793 13–25`). Multiplying by $2n$ bounds the number of places. The resulting expression is bounded by $G^{[99]}(g+d)$, as stated at `P.M20793 428–429` and applied at `P.M20793 465–499`.

There are several different iterations in the source. The following route recovers the published one.

1. The starting determinant estimate uses $G_9$ (`P.M83104 7`, `P.M56113 6–7` and `P.M12374 20`).
2. The passage to fixed parameters uses one jump, giving $G_{10}$ (`P.M02883 13–15`). The general conversion to point counts requires an output dominating five further jumps (`P.M78596 30–31` and `P.M51105 9–15`).
3. The proof groups several conclusions together. It supplies $G_{16}$ for the count, which meets that comparison with room to spare. See `P.M33361 51–70`, especially `up 1 5 7`, with the indexing from `P.M33361 29–33`. The count uses the `degree` field of the result.

To inspect the field grouping, locate [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 8 with the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-08 P.M20793
python3 scripts/inventory.py --read . project-08 P.M20793 | cat -n | sed -n '317,362p'
```
