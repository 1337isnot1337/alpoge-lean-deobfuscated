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

* [Relative adapter](../EntryPoints/project-13/AbcInequalityRelativeA.lean#L25-L32) · `project-13 Statements.AbcInequalityRelativeProvedA 10–17` identifies $A$ with `w439130.w078010.w968224` by `rfl`. The proof travels back along that equality by `Eq.mpr`.
* [All-degrees adapter](../EntryPoints/project-02/AbcInequalityRelativeB.lean#L28-L38) · `project-02 Statements.AbcInequalityRelativeProvedB 10–20` first pairs `w371920` and `w166037`, then uses `Eq.mpr` to obtain $B_2\land B_1$. Each wrapper concludes just its named part. Even identical source text in the two projects does not put both imported proofs in a single Lean environment.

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
