# Effective Subspace and the height of a hyperplane

The conclusion asks for a short equation through a given point $x$. The first step is to see whether one of the supplied forms already vanishes. If all selected values are nonzero, the proof uses their sizes to construct successive minima. A gap between consecutive minima determines a space containing $x$. Its minors then provide a short equation.

The [entry point](../EntryPoints/project-11/EffectiveSubspace.lean#L25-L42) identifies nine definitions and the final theorem by `rfl`. This guide follows the original Alpöge–Anonymous–Claude project 11 sources. The estimates below are statements and arguments from the text, without a new Lean build or independent verification of the imported results.

## Read the height definitions first

In `Statements.EffectiveSubspace 18–40, 61–68` take $d=[K:\mathbb Q]$, $r\ge2$ variables and a list of $R$ linear forms with coefficients in $K$. At every infinite place and every finite place in $T$, select $r$ linearly independent forms from the list. Call them $L_{v,i}$. Put $m_v=$ `w.mult` at an infinite place and $m_v=1$ at a finite place. For $x\ne0$, write

$$
\|x\|_v=\max_i |x_i|_v,\qquad
H_K(x)=\prod_v\|x\|_v^{m_v},\qquad h(x)=d^{-1}\log H_K(x).
$$

The Lean name `relativeLogHeight` denotes the **product** $H_K$. The logarithm and division occur in `affineHeight`. All finite places enter that product, even those outside $T$. Only the selected places enter the approximation inequality. The list height is $h_L=\max_j h(1,L_j)$, so the extra coordinate $1$ is present for forms.

Write $\ell(a)=\lfloor\log_2 a\rfloor$, $D=|\mathrm{discr}(K)|$ and $N_v$ for the absolute ideal norm at $v$. The explicit threshold is

$$
A=2^{[16(r+R+1)]^{3r+70}(d+1)^7(n+1)^6[\ell((d+1)(n+1))+1]^7}.
$$

`Statements.EffectiveSubspace 50–68` requires both

$$
\prod_{v\mid\infty\ \text{or}\ v\in T}\prod_{i=1}^r
\left(\frac{|L_{v,i}(x)|_v}{\|x\|_v}\right)^{m_v}
\le H_K(x)^{-r-1/(n+1)}
$$

and $h(x)>A(1+h_L+\log D+\sum_{v\in T}\log N_v)$. The conclusion is a nonzero $y\in K^r$ with

$$
y\cdot x=0,\qquad h(y)\le4^r(r+1)^2(1+h_L).
$$

The witness may depend on $x$. The height bound for $y$ involves only $r$ and $h_L$. The degree, discriminant, exceptional places and approximation exponent affect how large $x$ must be.

`P.M50883 16–35` rewrites the exponential in the published hypothesis as the power above and the logarithm of a product of norms as a finite sum. `P.M55144 5–8` and `P.M21481 84–86` give the comparison of the internal bound with $A$. In the internal argument, $n$ often denotes dimension and $t$ indexes the exponent. We retain the public notation here.

## Why a gap has to occur

**Normalize.** `P.M49589 16–46` handles a zero among the selected values by taking that form itself. Linear independence makes the row nonzero. Otherwise multiply each form by a positive integer to obtain integral coefficients, and rescale $x$ by $\mu\in K^\times$ to get an integral point $x'$. The proof tracks the cost of clearing denominators. Rescaling the point preserves its height and the normalized product (`P.M49589 65–105`).

**Use the point as a measuring stick.** For each infinite place take $b_{w,i}=\log|L'_{w,i}(x')|_w$. At the finite places in $T$ choose integer exponents $a_{v,i}$ from the values at $x'$. Consider integral $z$ satisfying the finite constraints $|L'_{v,i}(z)|_v\le N_v^{-a_{v,i}}$, and measure their size by

$$
B(z)=\max_{w\mid\infty,\,i} e^{-b_{w,i}} |L'_{w,i}(z)|_w.
$$

`P.M49589 106–115` shows that $x'$ is admissible with $B(x')=1$. In `P.M77914 29–46` the independent vectors $z_0,\ldots,z_{r-1}$ attain successive minima $\lambda_j=B(z_j)$ outside the span of the preceding vectors. Let $k_0$ be the least number of initial vectors spanning $x'$. Then $1\le k_0\le r$ and $\lambda_{k_0-1}\le1$, since $x'$ itself was eligible at that step (`P.M49589 158–177`).

**Suppose every later gap were small.** Put $\eta=h(x)/(n+1)$ and $\delta=\eta/r^2$. If $\log(\lambda_k/\lambda_{k-1})<\delta$ for every $k_0\le k<r$, summing from a minimum at most one gives

$$
\sum_j\log\lambda_j\le\frac{r(r-1)}{2}\delta\le\eta/2.
$$

This is the estimate in `P.M49589 288–315`. The comparison in `P.M30141 23–30` bounds the absolute value of

$$
d\sum_j\log\lambda_j+
\sum_{w\mid\infty}m_w\sum_i b_{w,i}-
\sum_{v\in T}\sum_i a_{v,i}\log N_v
$$

by a controlled error. The approximation inequality contributes $-rdh(x)-d\eta$ on taking logs. After restoring the local denominators, the $rdh(x)$ terms cancel. The upper bound on the sum of log minima leaves at least $d\eta/2$ to be absorbed by the errors. `P.M49589 316–391` shows that this would bound $h(x)$ by the very threshold it strictly exceeds.

## From a large gap to a short equation

Take a gap at $k\ge k_0$ and let $U$ be the span of the first $k$ vectors. It contains $x$ since $x'=\mu x$. Let $\omega$ be the vector of all $k$-row minors of a basis matrix of $U$, its Plücker coordinates. For a $k$-tuple $J$ of forms from the list, let $L_J$ denote their corresponding vector of minors.

The key condition `w833705` in `P.M77914 63–88` says that $U$ is nonzero and proper, and

$$
\{v:\ \forall J,\ L_J\cdot\omega=0\Rightarrow L_J\cdot v=0\}=K\omega.
$$

Thus the equations from the list that vanish on $\omega$ determine its line. To get this condition, the large-gap estimate in `P.M30141 79–91` is used at parameters giving $R^r h(\omega)\le\delta/2$. A separate error is strictly below $\delta/2$. `P.M49589 250–287` combines these with the gap and transfers the equations back from the scaled forms.

Two lemmas now remove the remaining dependence on $x$.

* `w070808` (`P.M25325 224–246` and `P.M25325 355–377`) bounds the height of the Plücker line by $4^r r(h_L+r)$. The coordinate count $\binom rk\le2^r$ enters near the start.
* `w919296` (`P.M63654 186–212`) obtains a nonzero normal vector $y$ to $U$. Each entry is zero or a signed minor. The resulting local suprema give $h(y)\le h(\omega)$.

`P.M16428 43–60` finishes with $r(h_L+r)\le(r+1)^2(1+h_L)$.

## Where the Witt polynomials enter

The step bounding $h(\omega)$ **relative to the gap** uses substantial arithmetic. A useful point of entry is `P.M51821 20–35`. Under local bounds on $N-1$ independent integral vectors and a strict quantitative saving in their total log sizes, this intermediate theorem bounds the height of an annihilating vector by $J/(u+1)$. `P.M21481 30–62` builds the input using the following two results assembled in `P.M50883 12–14`.

1. **Produce a nonzero polynomial by counting.** For an exponent block $\alpha$, put $w(\alpha)=\sum_{j=0}^m p^j\alpha_j$. `P.M17711 44–77` factors the sum of $\exp(-cw(\alpha)/(\theta p^m))$ into geometric series. `P.M56745 334–464` uses the estimate to find a total weight $S$ for which the number of arrays of weight $S$ exceeds $q$ times the sum of the counts with an undersized block (`P.M42929 10–36`). Each of $q$ substitutions imposes linear conditions killing those unwanted coefficients. The strict count gives a nonzero kernel vector in `P.M44981 143–166`. Its polynomial is nonzero and satisfies the weight restrictions (`P.M44981 177–204`).
2. **Extract a common factor.** For a Witt vector $u$, write $a=[u_0]$ for its Teichmüller representative. The difference $u-a$ has zeroth coordinate zero, so $(u-a)^{m+1}$ vanishes after truncation to length $m+1$. In the binomial expansion of $u^s$, $s\ge m$, each surviving term has a factor $a^{s-m}$ (`P.M23324 30–48`). `P.M51462 224–282` uses this in a polynomial substitution. The conclusion in `P.M42929 38–49` extracts a common product of powers while keeping the remaining polynomial's weight at most $(s+1)\gamma$.

There is a concrete overlap with [Effective Roth](EffectiveRoth.md). `P.M21481 56–62` and `P.M00090 101–107` invoke the same uniform prime-selection theorem from `P.M51623 32–33`. The [uniform selection translation](../Integration/UniformSelection.lean#L44-L51) displays the two inputs. The two applications use different index sets and lead to different height inequalities.

To inspect the gap argument in part 10 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html), follow the [inventory instructions](../CONTRIBUTING.md#trace-the-mathematics) and run

```sh
python3 scripts/inventory.py --read . project-11 P.M49589 | cat -n | sed -n '250,315p'
```
