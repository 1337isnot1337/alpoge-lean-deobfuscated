# Number-field abc through a relative bound and a binary cubic

The three estimates in `AbcInequalityFields` have two quite different sources. For the first two, **set the base field equal to $\mathbb Q$** in a relative inequality. For the third, **apply an estimate for squarefree binary forms to $XY(X-Y)$**. The second move explains both the radical in the statement and the shift of one in the exponent parameter.

This is a walkthrough of the Alpöge–Anonymous–Claude release. All module references are to `project-13` unless marked otherwise. The [reading edition](../EntryPoints/project-13/AbcInequalityFields.lean#L18-L59) renames the imported results. No new project build or independent verification of the underlying estimates is claimed here.

## What the three bounds say

For a number field $F$, let $d=[F:\mathbb Q]$, $D=\log|\operatorname{disc}F|/d$, and $L=1+\log d$. With $x\in F\setminus\{0,1\}$ put

$$
h=\frac{\operatorname{logHeight}_1(x)}d,\qquad
R=\frac1d\sum_{\substack{v\text{ finite}\\v(x)\ne1\ \text{or}\ v(x-1)\ne1}}\log N\mathfrak p_v.
$$

The valuations are multiplicative. The sum uses the absolute norm of each prime ideal, with each selected place counted once. These are `Statements.AbcInequalityFields 15–21`. Write $T_0(z)=z$ and $T_{j+1}(z)=2^{T_j(z)}$ as at lines 31–33. Let $\varepsilon_n=1/(n+1)$, with $n$ a natural number.

| Public definition | Lines | Bound |
| --- | --- | --- |
| `SharpInequalityAllDegrees` | 45–47, 57–58 | $h\le(1+\varepsilon_n)(R+D)+T_3(((d+3)!)^{80(d+1)}(n+2)^{d+1})$ |
| `SharpInequalityFixedDegree` | 68 | $h\le(1+\varepsilon_n)(R+D)+T_2(((d+3)!)^{160}(n+2)^2)$ |
| `InequalityFixedDegree` | 76–78 | $h\le(1+\varepsilon_t)R+C_t(D+L^{B_t})$, with $C_t=T_2(2^{16}(t+2))$ and $B_t=2^{2^{13}(t+2)}$ |

Both sharp bounds quantify over **every** $d,n$ and then every field whose degree is $d$. The name “fixed degree” does not restrict the second result to one chosen number field. In the third result $t$ and $F$ are quantified directly, and the coefficient of $D$ grows with $t$. The logarithmic dependence on the degree sits inside the error term.

The public conjunction at lines 82–85 is right-associated. In `Statements.AbcInequalityFieldsProved 7–22`, seven comparisons are by `rfl`. The `type_of%` expression identifies the statement with the conjunction of the three proof types. Lines 24–27 actually build the nested pair of proofs. The first term applies a theorem to an input. The second and third are direct references.

For project 13 use parts 11 and 12 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-13 P.M79240 | cat -n
python3 scripts/inventory.py --read . project-13 P.M11723 | cat -n | sed -n '37,69p'
```

## Why the first two constants survive specialization

In `P.M29007 6–12`, the relative bound over $F/k$ takes the form

$$
h\le(1+\varepsilon_n)(R+D)+C\left(
\frac{\log|\operatorname{disc} k|}{[k:\mathbb Q]}+
(1+\log[k:\mathbb Q])^E\right).
$$

For $k=\mathbb Q$ the bracket is $0+1^E=1$. The extension degree becomes the absolute degree of $F$. The hypothesis `hF` rewrites the denominator $[F:\mathbb Q]$ in $D$ to the explicit $d$ required by `P.M24050 9–11`. The radical and height remain those of $x$ in $F$. This operation specializes the base field while leaving the top field arbitrary. It does not invoke the [rational abc theorem](../RATIONAL_ABC.md).

* **First conjunct.** `P.M26645 22–35` supplies `w290036`, the second projection of a pair containing two relative estimates. `P.M79240 7–11` applies this input at $\mathbb Q$, rewrites the degree, and simplifies the discriminant and tower. With $Z=((d+3)!)^{80(d+1)}(n+2)^{d+1}$ the relative constants were $C=T_3(Z)$ and $E=T_2(Z)$. Only $C$ remains.
* **Second conjunct.** `P.M23062 54–56` supplies `w343941` to `w981245` in `P.M01979 7–15`. This time the relative constants are $T_2(U)$ and $2^U$, with $U=((d+3)!)^{160}(n+2)^2$. This is the relative theorem featured in [the companion guide](AbcInequalityRelative.md). The first conjunct uses a separate descent with different numerical estimates.

### Where the triple power of two comes from

Follow `P.M63413 134–145`. Its `main` first proves an estimate with recursively defined constants. The last line enlarges both constants by monotonicity. To see the source of the growth, write $a$ for the $d$ nonleading coefficients of the characteristic polynomial of multiplication by $x$ over $k$ (`P.M04379 164–166`).

1. A counterexample gives $h-R-D\ge h/(n+2)$ (`P.M65039 92–112`). The induction at lines 113–167 considers polynomial constraints through $a$ with $s$ free coordinates and a size bound $T_2(\ell)$. At $s=0$ a strict upper bound for the sum of coefficient heights plus $d$ contradicts the lower bound $h$ (`P.M04379 342–344, 365–368`).
2. At positive $s$, the relation obtained in `P.M46469 406–474` has the degree and coefficient-height bounds specified in `P.M04379 379–381`. With $W(\ell)$ denoting `w476793 d n ℓ`, its degree is at most $T_2(W(\ell))$ and its coefficient heights are at most $h/(Q+1)$. The proof chooses $Q$ using the next recursive coefficient (`P.M65039 145–156`). This lets it impose another equation, decrease $s$ by one, and update $\ell$ to $f(\ell)=W(\ell)+d+3$.
3. Start with all $d$ coordinates free and $\ell_0=d+n+2$ (`P.M65039 168–180`). Set $X=f^{\circ d}(\ell_0)$. In `P.M04379 383–389` the exponent is $T_2(X)$ and the coefficient is twice the recursive value `v075329 d n d (d+n+2)`. The induction estimates in `P.M65039 225–232, 263–269` bound that value by $T_3(X+d+13)$ and give
   $X\le(((d+3)!)^{76}(n+2))^d(d+n+2)$.
4. Lines 308–334 of `P.M65039` establish $X+d+13<Z$. The strict inequality leaves room for the factor of two in front of the recursive value. This yields the announced $T_3(Z)$ and $T_2(Z)$.

## Third conjunct · how the cubic sees the radical

`P.M30189 22–33` constructs an input `w282740`, applies `w205976` and rearranges the error term. To understand the mathematics, read the intervening implications backwards from `P.M11723 120–137`.

**Start with a general binary form.** For $G$ homogeneous of degree $q\ge3$ over $\mathcal O_F$, squarefree over $F$, define

$$
N_G(a,b)=\frac1d\sum_{v(G(a,b))<\max(v(a),v(b))^q}\log N\mathfrak p_v.
$$

The definition uses the integral valuations (`P.M57941 14–19`). The power of the maximum removes the effect of rescaling both coordinates. The estimate `w074723` in `P.M55066 28–40` takes $H\ge0$ with each coefficient's house at most $e^H$. For $b\ne0$, $G(a,b)\ne0$, and $x=a/b$, it says

$$
C(H+L^E+D)\le h\quad\Longrightarrow\quad(q-2-\delta)h\le N_G(a,b).
$$

**Choose the cubic.** In `P.M11723 37–60`, fraction-field surjectivity writes $x=a/b$ with $a,b\in\mathcal O_F$ and $b\ne0$. The exclusions on $x$ give $a\ne0$ and $a\ne b$. No coprimality assumption is needed. Take $G=XY(X-Y)$. Its nonzero coefficients are $1,-1$, so $H=0$ works (lines 16–35). Its three factors are squarefree and pairwise relatively prime over the field (`P.M42151 144–156`).

**Compare the supports.** If $v(x)=v(x-1)=1$, then $v(a)=v(b)=v(a-b)$. Thus $v(G(a,b))=\max(v(a),v(b))^3$, excluding that place from the strict test. Hence $N_G(a,b)\le R$. The proof also puts the support of $R$ inside the prime divisors of the nonzero product $ab(a-b)$, so both finite sums can be compared by inclusion (`P.M42151 69–121`).

**Recover the slope.** Below $C(L^E+D)$ the additive error alone covers $h$. At or above it, use $q=3$ and $\delta=1/(t+2)$. The parameter in `P.M11723 136–137` is deliberately $t+1$, because

$$
\left(1+\frac1{t+1}\right)\left(3-2-\frac1{t+2}\right)=1.
$$

Thus $(1-\delta)h\le N_G(a,b)\le R$ gives $h\le(1+\varepsilon_t)R$ in the large case (lines 60–69). The preliminary constants at `P.M55066 16–21` are enlarged in `P.M11723 217–219, 274–278, 288–293`. For $\ell=1488(t+2)$ the exponent is at most $2^{3\ell+83}\le B_t$, while the coefficient is bounded by $C_t$. This enlargement uses $D\ge0$ and $L\ge1$.

## Inside the binary-form estimate

The difficult implication is `w024765` at `P.M84219 72–249`. The proof assumes the large-height hypothesis and negates the lower bound for $N_G$. Here is where those assumptions enter.

* **Construct the data.** Lines 79–143 use the height threshold to control auxiliary sizes and replace $G$ by $G'(X,Y)=G(X-jY,Y)$ (`P.M09725 20–22`). Lines 151–165 use the small value of $N_G$ when establishing one of two numerical constraints on selected coordinates.
* **Keep one coordinate invertible.** Lines 172–237 check the hypotheses of a reduction result for auxiliary equations. Its content is in `P.M47063 26–44`. For a prescribed nonzero product of controlled size, it supplies a prime $p>k$ and a ring map $\sigma:\mathcal O_F\to W(\overline{\mathbb F}_p)$ under which that product is a unit. Here $k$ is a numerical cutoff. The Witt-vector type and residue field are given in `P.M47063 10` and `P.M13756 20`. In particular, the factor $\sigma(z_{\mathrm{inl}\,0})$ is a unit.
* **Force a contradiction.** At lines 238–249 the certificate supplies a transformed coordinate power belonging to the collection of polynomials guaranteed to evaluate to zero. The equality `hρ` transports that membership to the actual mapped equations. But evaluation of this transformed power at a unit is nonzero by `P.M47644 24–27` and `P.M70271 95–99`. This is where the choice of product matters.

The reduction theorem and certificate are substantial inputs. One route into the former goes from `P.M30189 22–29` through `P.M23577 7–10` to `P.M74154 36–47`, where two **distinct** primes occur. The auxiliary prime there is bounded by $2J^{10}$. It has a different role from the final prime $p$ and from the degree $q$ of a binary form.

Part 4 of the same archive series offers a useful comparison with `project-02 P.M83202 77–83`. Its slope-one estimate implies the third bound simply by enlarging the coefficient of $D$ from $B_t$ to $C_t$. The public Fields wrapper uses the direct `project-13` proof described above.
