# Relative abc and the two all-degree slopes

Why does one statement have proofs in two projects? The two wrappers supply **different conjuncts**. One controls the cost of passing from a base field to an extension. The other gives two estimates over arbitrary number fields, with a tradeoff between the coefficients of the radical and the discriminant.

This guide follows the original Alpöge–Anonymous–Claude sources. The line references below point into the original modules. The linked reading editions rename the entry points. This is a source walkthrough without a fresh Lean build or an independent check of the imported estimates.

## Read the statement before combining the results

The copies of `Statements.AbcInequalityRelative` in `project-13` and `project-02` have the same SHA-256 digest. Lines 14–18 define the height and radical. For a number field $F$ write

$$
d_F=[F:\mathbb Q],\qquad
D_F=\frac{\log|\operatorname{disc}F|}{d_F},\qquad
L_F=1+\log d_F.
$$

For $x\in F$ with $x\ne0,1$, put $h=\operatorname{logHeight}_1(x)/d_F$ and

$$
R=\frac1{d_F}\sum_{\substack{v\text{ finite}\\v(x)\ne1\ \text{or}\ v(x-1)\ne1}}\log N\mathfrak p_v.
$$

Here $v$ is multiplicative, so $1$ is the unit value. A place satisfying both tests contributes once. In the [rational abc statement](../RATIONAL_ABC.md), the variables are positive coprime integers satisfying an addition relation. Here the input is one field element. The degree and discriminant in $D_F$ are absolute, even in a relative extension.

Write $\varepsilon_j=1/(j+1)$, $T_1(z)=2^z$, $T_2(z)=2^{2^z}$ and $U(r,n)=((r+3)!)^{160}(n+2)^2$. All indices are natural numbers. The public statement at lines 61–68 has the form $A\land(B_2\land B_1)$.

| Part | Public lines | Inequality |
| --- | --- | --- |
| $A$ | 25–36 | For $[F:k]=r$, $h\le(1+\varepsilon_n)(R+D_F)+T_2(U(r,n))(D_k+L_k^{T_1(U(r,n))})$. |
| $B_2$ | 43–46, 54 | $h\le(2+\varepsilon_t)(R+D_F)+2^{(4096(t+1))^{864}}L_F^{2^{60}}$. |
| $B_1$ | 43–48, 56–57 | $h\le(1+\varepsilon_t)R+B_tD_F+C_tL_F^{B_t}$, where $B_t=2^{2^{13}(t+2)}$ and $C_t=T_2(2^{16}(t+2))$. |

The smaller slope on $R$ in $B_1$ comes with a much larger coefficient on $D_F$. The exponents in Lean associate to the right.

* [Relative adapter](../EntryPoints/project-13/AbcInequalityRelativeA.lean#L22-L29) · `project-13 Statements.AbcInequalityRelativeProvedA 10–17` identifies $A$ with `w439130.w078010.w968224` by `rfl`. The proof travels back along that equality by `Eq.mpr`.
* [All-degrees adapter](../EntryPoints/project-02/AbcInequalityRelativeB.lean#L22-L32) · `project-02 Statements.AbcInequalityRelativeProvedB 10–20` first pairs `w371920` and `w166037`, then uses `Eq.mpr` to obtain $B_2\land B_1$. Each wrapper concludes just its named part. Even identical source text in the two projects does not put both imported proofs in a single Lean environment.

The [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and [inventory instructions](../CONTRIBUTING.md#trace-the-mathematics) let you read any cited range. The modules below span parts 11 and 12 for `project-13` and parts 3 and 4 for `project-02`. With those archives in the current directory, try

```sh
python3 scripts/inventory.py --read . project-13 P.M12149 | cat -n | sed -n '91,106p'
python3 scripts/inventory.py --read . project-02 P.M33494 | cat -n | sed -n '122,177p'
```

## Project 13 · why the relative degree counts descent steps

`P.M23062 25–54` assembles a record of inputs and applies `w179407`. Follow `P.M71211 70–82` to its last field `w691511`, supplied by `w113920` in `P.M12149 133–154`. The zero-degree case contradicts positivity of the rank. In positive degree the argument first proves the bound with recursive constants, then enlarges them to the displayed powers of two.

### The point being constrained

Let $a_i$ be the coefficient of $X^i$ in the characteristic polynomial of multiplication by $x$ on $F$ as a $k$-vector space, $0\le i<r$. This gives a point $a\in k^r$ even if $x$ generates a proper subfield of $F$. Using its minimal polynomial instead would change the number of coordinates. See `P.M04379 164–166, 365–368`. One input is

$$
h\le \sum_{i<r}h_k(a_i)+r.
$$

The proof builds polynomial equations through $a$, allowing $s$ of its coordinates to be free. In `P.M25510 13–27` the map `𝓛.e` selects the free indices. A tuple $c$ supplies parameters for the equations, with cost $H(c)=1+\sum_i h_k(c_i)$ (`P.M04379 34`). The condition `w960950` at `P.M04379 315–320` specializes the equations using $c$. Read its underlying test in `P.M83604 33–37`. Every equation indexed outside the free set vanishes, and a tangent vector satisfying the linearized equations and zero on the free coordinates must be zero.

### How a large height removes one free coordinate

Write $Y_E(k)=D_k+L_k^E\ge1$ (`P.M35784 17–18, 52–54`). The internal estimate starts with $s=r$, $L=r+n+2$ and constants $2D_{s,L}$ and $E_{s,L}$ from `P.M83655 242–249`. Suppose this estimate fails. Then `P.M44300 401–414` gives

$$
h-R-D_F\ge \frac{h}{n+2},\qquad
2D_{r,L}Y_{E_{r,L}}(k)<h.
$$

The first inequality follows by inverting $1+1/(n+1)=(n+2)/(n+1)$. The second pays for the initial system with no constrained coordinates and $H(c)=1$, since $1+Y\le2Y$. This is exactly the initialization in `P.M12149 91–106` using `P.M79257 474`.

The induction at `P.M12149 32–89` rules out a system of size at most $2^{2^L}$ through $a$ with $s$ free coordinates and

$$
D_{s,L}\big(H(c)+Y_{E_{s,L}}(k)\big)\le h.
$$

1. **Produce a relation.** At positive $s$, `P.M70845 466–475` obtains a nonzero polynomial over $k$ vanishing on the free coordinates. Its degree is at most $g$ and each coefficient has height at most $gH(c)$, with $g$ defined by `w903182` in `P.M83655 237`. See `P.M47699 20–21` for the exact meaning of this relation.
2. **Use the relation.** The input `w634614` in `P.M04379 333–338` reduces $s$ by one, preserving the point and tangent condition. The new size is bounded by $(g+2)^{r+3}$, and the increase in $H(c)$ is at most $(g+1)^r gH(c)$. Hence $H(c')\le(g+1)^{r+1}H(c)$.
3. **Pay for the next step.** Increase $L$ by $8(r+3)+1460(r+11)$. In `P.M83655 235–249, 262–280` the coefficient recurrence multiplies the next coefficient by $(g+1)^{r+1}$ and a separate double power of two needed to obtain the relation. The exponent recurrence takes a maximum. Thus both the current relation and the remaining induction fit the original inequality.
4. **Stop at zero.** With no free coordinates, `P.M04379 342–344` gives a strict upper bound on $\sum_i h_k(a_i)+r$ by the base coefficient times $H(c)$. This contradicts the displayed induction hypothesis and the lower bound from the characteristic polynomial.

Where does the relation in step 1 come from? In `P.M44300 260–288` a zero free coordinate gives one immediately. Otherwise a dichotomy gives either the desired relation or a family of formal curves (`P.M04379 182–186, 346–351`). In the latter branch the proof obtains a nonzero vector $u$ and combines tangent rows with coefficients $u_j$ (`P.M44300 329–353`). The resulting row is nonzero because its entries on the selected coordinates recover $u$. The imported estimate at lines 357–365 yields, with $\Delta=h-R-D_F$,

$$
\Delta-S\le\frac{h}{2(n+2)}+1.
$$

Compare this with $\Delta\ge h/(n+2)$. Together they force $h\le2(n+2)(S+1)$. Lines 305–315 and 366–367 instead give $h\ge M+1$ and $M\ge2(n+2)(S+1)$. The final contradiction is isolated at lines 246–255. Obtaining the estimate for that tangent row is a substantial input.

Finally `P.M12149 113–128, 141–154` proves $2D_{r,L}\le T_2(U(r,n))$ and $E_{r,L}\le T_1(U(r,n))$ and uses $L_k\ge1$. [The number-field guide](AbcInequalityFields.md) explains the specialization $k=\mathbb Q$.

See the line-anchored passage translation below for the combined row, the imported estimate, and the closing arithmetic.

## Line-anchored passage translation: the tangent row and its estimate

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-13, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-13 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

The branch is the second alternative of the dichotomy above: no free coordinate
vanishes, a family of formal curves is available, and the proof must manufacture
one nonzero tangent row whose height can be bounded. Three pieces do the work.
A combined row is built from a nonzero coefficient vector and shown nonzero.
An imported single-row estimate bounds its height quantity. Pure arithmetic
then contradicts the two size bounds `M + 1 ≤ ht x₀` and
`2 * (n + 2) * (S + 1) ≤ M` already established in the proof.

### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w465302` | `P.M44300:246–258` | `theorem w465302 {H E : ℝ} {n S M : ℕ} (hE : H / (n + 2) ≤ E) (hg : ((1 : ℕ) : ℝ) * E − S ≤ H / ((2 * (n + 2) : ℕ) : ℝ) + 1) (hM : 2 * (n + 2) * (S + 1) ≤ M) (hH : (M : ℝ) + 1 ≤ H) : False` | the isolated closing arithmetic: reading name `contradiction_of_height_gap` |
| `w152924` | `P.M44300:108–112` | `theorem w152924 {F ι : Type} [Field F] [NumberField F] (x : ι → F) (V : Matrix (Fin 1) ι F) {G X : ℝ} (hX : 0 ≤ X) (hG : w360535 x V G) (hfin : ∀ w, w868657 w x (V 0)) (hinf : ∀ (w : InfinitePlace F) l, w (V 0 l / x l) ≤ Real.exp X) : G ≤ X + 1` | the imported estimate for one row: reading name `tangent_height_le_of_single_row` |
| `w939350` | `P.M44300:329–330` | `obtain ⟨u, hu0, w942800, w573938⟩ := w939350 k (S ^ 3) (2 * (n + 2)) (L + 8 * (d + 3)) 𝓛.s r w172253 c' x V A (ht x₀) ...` | supplies the nonzero coefficient vector `u` and the two transport packages |
| `w360535` | `P.M44300:108–112` | `hG : w360535 x V G` with `obtain ⟨S, o, o', -, hsum, hC⟩ := hG` in the proof | the finite-place height package for the row, with quantity `G` |

### The combined row (`P.M44300:329–356`)

Line 329 obtains `u` from `w939350`, applied to the formal-curve data
`c', x, V, A`, the size `ht x₀`, and the bounds already proved
(`w529567`, `hsum`, and the size conditions). The components are: `u` itself,
`hu0 : u ≠ 0`, the finite-place transport `w942800`, and the infinite-place
transport `w573938`. The combined row is the single row

```lean
v₁ : Matrix (Fin 1) (Fin d) k := Matrix.of fun _ l => ∑ j, u j * v j l
```

(`P.M44300:331`), where `v` is the family of tangent rows from the dichotomy.
So `v₁ 0 l` is the `u`-combination of the `l`th entries of those rows.

Nonvanishing is `hli` (`P.M44300:332–341`). The row `v₁.row` is linearly
independent as a map from `Fin 1`, which for a single row means the row is
nonzero. The proof picks `j₀` with `u j₀ ≠ 0` (possible by `hu0`), evaluates a
vanishing combination at the selected coordinate `𝓛.e j₀`, and simplifies with
`w573381.1`, the statement that the selected coordinates of the rows `v j`
recover the basis vectors. The result is `u j₀ = 0`, a contradiction. In the
guide's words: the entries on the selected coordinates recover `u`.

Membership in the tangent data is `w646888` (`P.M44300:342–347`). For any
coefficient row `c₀`, the vector `fun j => c₀ 0 * u j` is fed to the dichotomy
alternative `w833760`, which returns a formal-curve witness whose derivative
identity, after `Finset.mul_sum` and `mul_assoc`, is the same identity for the
combined row. The key computational identity is `w908846`
(`P.M44300:348–353`):

```lean
∀ i, Matrix.vecMul u V (f i) = ∑ l, aeval (w913974 k d x₀) (pderiv l (ξ i)) * v₁ 0 l
```

Both sides are expanded by `simp only` against `(hf i).2` (the derivative
identity for `f i` in the formal-curve data) and the definition of `v₁`. Then
`Finset.sum_comm` swaps the two finite sums, and `ring` closes each summand.
This identity is the transport mechanism: statements about `vecMul u V (f i)`
become statements about the combined row `v₁`, weighted by the derivatives of
the formal curve `ξ i` at the point.

### The imported estimate at the call site (`P.M44300:357–365`)

Set `X = ht x₀ / ((2 * (n + 2) : ℕ) : ℝ)`. Nonnegativity `hX` is
`P.M44300:355–356`. The estimate `w152924` is then applied with three inputs:

1. **The finite-place package.** `w169087 k F x₀ 1 v₁ hd hx0 hx1 hli w646888`
   supplies `w360535 x₀ v₁ G` for the height quantity `G` of the combined row.
   Its hypotheses are exactly the point conditions `hd, hx0, hx1`, the
   nonvanishing `hli`, and the tangent membership `w646888`.
2. **Finiteness at finite places.** Given any finite place `w`, apply the
   transport `w942800` to `f i`. Its conclusion is rewritten by `(hf i).1` and
   by `w908846 i`, turning it into the required finiteness statement for `v₁`.
3. **The infinite-place bound.** Given any infinite place `w` and index `i`,
   apply `w573938` to `f i`. The same two rewrites turn it into
   `w (v₁ 0 l / x₀ l) ≤ Real.exp X` form required by `w152924`.

The conclusion `w510611` is `G ≤ X + 1` for the `G` supplied in item 1. At this
call site `G` is the quantity `E − S` in the normalization of `w465302`: with
`H = ht x₀` and `E` the normalized height from `w647923`, the conclusion is
`E − S ≤ H / (2 * (n + 2)) + 1`, the hypothesis `hg` of `w465302`. The statement
of `w152924` itself (`P.M44300:108–112`) is a one-row product formula estimate:
the finite places contribute at most `0` (`w539228` in its proof), each infinite
place contributes at most `log N` for `N = ⌈exp X⌉`, and summing with the
multiplicities gives `G ≤ log N ≤ X + 1`. Only the statement is used here. Its
proof internals are listed as a black box below.

### Closing the branch (`P.M44300:246–258, 366–367`)

The two remaining hypotheses of `w465302` are already in context. The bound
`(M : ℝ) + 1 ≤ ht x₀` is `w513829` (`P.M44300:305–315`), proved from
`M + 1 ≤ 2 ^ 2 ^ M` and the size hypothesis `w619423`. The bound
`2 * (n + 2) * (S + 1) ≤ M` is `w433931` at line 366, by `hM` and the scale
comparison `w376118`. Line 367 applies `w465302` to `w647923` (the hypothesis
`H / (n + 2) ≤ E`), `w510611`, `w433931` and `w513829`.

The arithmetic inside `w465302` is short and is verified here in full. From
`hg`, after `push_cast`, and from `H / (n + 2) = 2 * (H / (2 * (n + 2)))`, linear
arithmetic gives `H / (2 * (n + 2)) ≤ S + 1`, hence
`H ≤ 2 * (n + 2) * (S + 1)`. But `2 * (n + 2) * (S + 1) ≤ M` and `M + 1 ≤ H`
give `H ≥ M + 1 > 2 * (n + 2) * (S + 1) ≥ H`, a contradiction, closed by
`nlinarith`. In the guide's notation with `Δ = h − R − D_F`, this is the step
`Δ − S ≤ h / (2(n + 2)) + 1` against `Δ ≥ h / (n + 2)`, forcing
`h ≤ 2(n + 2)(S + 1)`, against `h ≥ M + 1`. The reading edition is
`contradiction_of_height_gap` at
`Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean:251`.

### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The supply of `u`: `w939350` at `P.M44300:329–330`, including the transport
  packages `w942800` and `w573938` and the hypotheses they consume
  (`w529567`, `hsum`, `w552858`).
- The dichotomy alternative `w833760` and the selected-coordinate recovery
  `w573381.1`, used at `P.M44300:332–347`.
- The formal-curve data components `(hf i).1` and `(hf i).2`, used in the
  rewrites at `P.M44300:348–365`.
- The finite-place package `w169087` producing `w360535 x₀ v₁ G`.
- The proof of the imported estimate `w152924` beyond its statement at
  `P.M44300:108–112`. The reading-edition statement is
  `tangent_height_le_of_single_row` at
  `Edition/P/Arithmetic/L/LocalHeightBoundsAndIteration.lean:113`.
<!-- passage-translation:end -->

## Project 02 · two routes from small radical to contradiction

Both arguments use the family of estimates `w482458` assembled in `P.M21881 9–10`. They use different integral coordinates and draw different conclusions from reduction at a prime.

### Slope near two

Follow `P.M21881 15` through `P.M97438 17–21` and `P.M75159 47–55`. The field `slope` is filled in `P.M41233 38` by `w560253` in `P.M33494 122–177`.

Take $u=30(t+1)$ and $\theta=h+320(L_F^2+D_F)$. A counterexample to the preliminary estimate forces

$$
40u^2\le h,\qquad \theta\le500h,\qquad
R+(1+2/u)D_F\le(1/2-4/u)h.
$$

These are precisely the numerical hypotheses for the construction at `P.M34108 67–73`, extracted in `P.M33494 60–63, 139–144`. Here $x=a/(a+b)$ with $a,b\in\mathcal O_F$ and $ab(a+b)\ne0$. For each finite place over this product, the construction compares the orders of $a,b,a+b$. The excess multiplicity $m_v$ enters the radical estimate through $\min(m_v,1)$. Multiplicities of the different ideal are charged separately to $D_F$ (`P.M34108 12–18, 52–63`).

The estimate `w516178` (`P.M85510 63–68`) supplies a prime $p$, a ring map $\sigma$ into Witt vectors over $\overline{\mathbb F}_p$, and a unit $u_0$. The image of $ab(a+b)$ is a unit, and every polynomial meeting the constructed condition evaluates to zero after scaling. See `P.M47063 11` and `P.M13756 20` for the target ring.

Why is that impossible? The first two scaled coordinates are $u_0\sigma(a),u_0\sigma(b)$. Their product times their sum is $u_0^3\sigma(ab(a+b))$, still a unit. Since $p\ne2$, the proof selects a polynomial with nonzero evaluation on this pair. The construction forces its $10^5u$-th power to evaluate to zero (`P.M33494 156–177`, `P.M34108 65–73`). This contradicts nonvanishing. The last step `P.M59490 9–48` uses $\lfloor\log_2(t+1)\rfloor$ to bound the preliminary coefficient and enlarges the degree exponent to $2^{60}$.

### Slope near one

`P.M25374 6–7` calls `P.M41463 39–43`, which combines the construction at `P.M41414 22–38` with explicit estimates. The contradiction is particularly short in `P.M76768 91–125`.

Write $m=\texttt{order}(t+1)$ and $D=40m^3\,\texttt{v455516}(t+1)$ as in `P.M21367 57–71`. With preliminary constants $K\ge0$ and $E\ge2$, failure of

$$
h\le(1+\varepsilon_t)R+D D_F+(K+D)L_F^E
$$

gives $R\le(1-1/(t+2))h$ and $D(L_F^2+D_F)\le h$. These are the two hypotheses needed for the construction in `P.M21367 64–70`. Its coordinates satisfy $2xb=b-a$, with the three forms $b,b-a,b+a$ (`P.M21367 13–16, 26–32`). It supplies a parameter $\theta\ge h$ and, for every sufficiently large prime, a nonzero homogeneous binary form of bounded degree satisfying a specified polynomial membership condition.

That last condition is the hypothesis of `w953520` in `P.M72587 13–19`. It forces $\theta<KL_F^E$, contradicting $h>KL_F^E$. The explicit comparison `P.M83202 11–16, 64–75` increases $D$ and $E$ to $B_t$ and $K+D$ to $C_t$. Line 77 starts a separate consequence that weakens the discriminant coefficient to $C_t$. The public relative wrapper retains the stronger coefficient $B_t$.
