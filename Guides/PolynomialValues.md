# Polynomial values on a lattice and packing a sector

How often can a polynomial take small values? Can it number all the points in a
wedge consecutively? A single device, a polynomial section of the value map,
helps answer both questions. Its role depends on which points belong to the domain.

`Statements.PolynomialValues 47–54` groups three claims as `FewValues ∧ Sectors`,
where the second component is itself a conjunction.
The [first adapter](../EntryPoints/project-07/PolynomialValuesA.lean#L21-L28)
follows `Statements.PolynomialValuesProvedA 10–17`. The
[second adapter](../EntryPoints/project-07/PolynomialValuesB.lean#L19-L25)
follows `Statements.PolynomialValuesProvedB 10–16`.

## Counting distinct outputs on the whole lattice

Fix $f\in\mathbb Q[x,y]$ whose values on **all** of $\mathbb Z^2$ are bounded below.
There exists $C\in\mathbb R$ such that for every real $N\ge2$ and every finite
$T\subseteq f(\mathbb Z^2)\cap[-N,N]$,

$$
|T|\le C\,N/\sqrt{\log N}.
$$

`integerEvaluation` takes integer inputs and returns a rational number
(`Statements.PolynomialValues 13–22`). There is no input box.
For $f(x,y)=x^2/2$ the number of values in the window is
$1+\lfloor\sqrt{2N}\rfloor$. Each of these values comes from infinitely many
pairs. Dropping the lower bound would allow $f(x,y)=x$, which fills every
integer in the window.

`P.M03983 8` selects the second result of a larger argument
(`P.M88718 400–421`). Its two inputs from `P.M05948 8–10` are a Jacobian
estimate outside a polynomial zero set and a bound for integral points on a curve
that lie on no nonconstant polynomial parametrization of that curve
(`P.M88718 32–37`). These are substantive imported estimates.

The classification in `P.M88718 39–57` and `P.M88718 266–268` leads to the
case split in `P.M45988 164–175`. Follow the sparse case first.

1. Away from some curve $H=0$ with $H\ne0$ as a polynomial, the **number of
   pairs** with $|f|\le N$ is $O(N^{1-\delta})$ for some $\delta>0$.
2. On the curve, `P.M88718 277–280` provides a finite list of sections
   $(p,q)\in\mathbb Q[t]^2$ with $f(p(t),q(t))=t$. Only $O(\sqrt N)$
   distinct values can have a witness on the curve missed by the entire list.
3. A section taking an integral pair at one rational parameter $r$ would take
   integral pairs along a progression of parameters tending to $-\infty$.
   Clear denominators in $p(r+t)-p(r)$ and $q(r+t)-q(r)$ and take $t$
   to be negative multiples of a common denominator. The section identity
   would violate the lower bound. See `P.M45988 58–87`.
4. The two power bounds fit inside the stated bound after changing the constant
   (`P.M45988 89–159`).

Other branches include a univariate composition of outer degree at least two
and an affine transform of $u^2-\Delta v^2$ for nonsquare integral $\Delta$.
For a nonzero integral norm $a^2-\Delta b^2$, a character singles out primes
that must occur to even order. `P.M88718 293–309` connects the resulting
count to the square-root logarithm. The [Fueter–Pólya guide](FueterPolyaConjecture.md#the-counting-argument-behind-the-integer-results)
tracks the consequence for surjectivity onto the natural numbers.

## Two different sector statements

Both assume a **real** polynomial giving a bijection from the specified lattice
points onto the natural numbers, including zero, embedded in $\mathbb R$.

* **Any angular sector.** For any real $s<t$, take every integer pair
  $(r\cos\theta,r\sin\theta)$ with $r\ge0$ and $s\le\theta\le t$.
  The conclusion is total degree two. There is no upper bound on $t-s$
  (`Statements.PolynomialValues 38–43`).
* **A wedge with horizontal lower edge.** For any real $\alpha>0$ take
  $(x,y)\in\mathbb N^2$ with $y\le\alpha x$. The conclusion is total degree
  two **and** $\neg\mathrm{Irrational}(\alpha)$ (`Statements.PolynomialValues 29–31`).

For $\alpha=1$ the wedge is the angular sector $[0,\pi/4]$.
Write $T_x=x(x+1)/2$. Then $T_x+y$ takes the consecutive values
$T_x,\ldots,T_{x+1}-1$ on row $x$. These intervals partition the naturals.
The theorem gives necessary conditions and makes no existence claim for other slopes.

## Why a packing cannot have degree three or higher

`P.M06320 9–28` assembles the angular result. The rational points of a sector
form a finite nonempty union of wedges in integer coordinates changed by
matrices of determinant $\pm1$ (`P.M60960 15–28` and `P.M54497 216–219`).
There is a rational polynomial agreeing with the real one. Apply a
$\mathbb Q$-linear functional $\mathbb R\to\mathbb Q$ fixing $1$ to its
coefficients. This preserves its natural outputs on the domain. A grid in one
wedge forces polynomial equality after extension of scalars
(`P.M01165 87–134`, compare `P.M20608 58–78`).

For degree at least three, `P.M76082 230–253` uses the packing hypotheses to
obtain the sparse estimate off a curve on the union. The special forms with
few values cannot cover the naturals. A section can now take integral pairs,
because negative parameters may fall outside the sector. Instead, the proof
forces the finite list of sections to supply **every sufficiently large output**.

The key is eventual periodicity. A late missed value $m$ would force misses at
$m+jD$ for every natural $j$ and some positive $D$. This produces linearly many
misses, contradicting the two sublinear bounds (`P.M25217 257–303`).

### Where the period and the contradiction come from

Call $n$ covered when some section in the finite list gives an integral
point of the domain at which $f$ takes the value $n$
(`P.M25217 143–145`). The period is built from the denominators of the
sections. Take $D$ to be the product, over all sections in the list, of
the denominators of all coefficients of both component polynomials. Then
$D>0$ and every coefficient denominator divides $D$ (`P.M25217 166–171`).
Shifting the parameter by $D$ does not change integrality of a section
value: in $p(n+D)-p(n)$ the factor $(n+D)^i-n^i$ is divisible by $D$,
which cancels each denominator (`P.M25217 35–53`). Membership of a
section value in the domain is eventually constant along the parameter,
because it is governed by finitely many polynomial sign conditions, so
after some threshold $n_1$ membership at $n$ and at $n+D$ agree for every
section at once. Induction on $k$ then gives the stated equivalence of
coverage at $n$ and at $n+kD$ for all $n\ge n_1$ (`P.M25217 172–189`).

The sublinear count of misses is also explicit. Choose, for each $n$, a
domain point with $f$-value $n$, using surjectivity onto the naturals.
Split the missed values up to $N$ according to whether the chosen point
lies on $H=0$. Off that curve the chosen points are distinct, since their
$f$-values are, and the sparse estimate bounds them by $CN^{1-\delta}$.
For each remaining missed value $n$, the chosen point $z(n)$ lies on
$H=0$ and no section gives that point at $n$. This one witness per
value suffices for the curve bound, which counts distinct values and gives
$C'N^{1/2}$. Adding the two parts bounds all misses by
$CN^{1-\delta}+C'N^{1/2}$ (`P.M25217 191–231`).

For every $P>0$ there is then a threshold $x_0$ beyond which this bound is
$<N/P$: dividing by $N$ leaves $|C|N^{-\delta}+|C'|N^{-1/2}\to0$
(`P.M25217 233–252`). Now suppose some $m\ge n_1+1$ were missed. Apply
the threshold with $P=m+D$. Set $k=\lceil x_0\rceil_+$, the least
nonnegative integer at least $x_0$, and $N=m+kD$. Since $D\ge1$,
we have $x_0\le k\le N$. The
periodicity gives $k+1$ distinct misses $m+jD\le N$ for $j=0,\ldots,k$,
while the count and the threshold give
$k+1\le CN^{1-\delta}+C'N^{1/2}<N/(m+D)\le k+1$, since
$N=m+kD\le(k+1)(m+D)$. This contradiction proves the claim at large
outputs (`P.M25217 257–303`).

Adjoin constant parametrizations for the finitely many small outputs. By
injectivity the resulting list would cover every point of the domain. A
two-dimensional grid has a point outside any such list
(`P.M83910 10–17` and `P.M83910 125–149`). The same proof uses a lower
degree bound from injectivity to conclude degree exactly two.

## Where rationality of the slope enters

The wedge result follows a separate route (`P.M10756 16–29`,
`P.M50596 73–91`). After obtaining degree at most two, it uses the form

$$
f=c(px+qy)^2+dx+ey+g
$$

with rational coefficients (`P.M50596 43–57`). Injectivity forces degree
two and $cp\ne0$. Choose signs so $p>0$. If $p+q\alpha<0$ one gets a
collision, and if it vanishes then $\alpha=-p/q$ (`P.M60291 216–247`).

When $p+q\alpha>0$, the number of points with $px+qy\le R$ is
$\alpha R^2/(2p(p+q\alpha))+O(R)$. The number with $f\le n$ is exactly
$n+1$ for natural $n$. Controlling the linear remainder and comparing the
leading terms gives

$$
c=\frac{\alpha}{2p(p+q\alpha)},\qquad
\alpha=\frac{2cp^2}{1-2cpq}.
$$

The denominator cannot vanish since $2cp^2\ne0$ (`P.M60291 248–295`).

### Why the two counts force the same constant

Put $\ell(x,y)=px+qy$ and let $v$ be the real value of $f$ at an
integer point of the wedge. The comparison lemma determines $c$
from two counts and a bound on the error (`P.M60291 90–94`).

1. **The packing count.** Bijectivity onto $\mathbb{N}$ gives, for
   every natural $n$, exactly $n+1$ wedge points with $v\le n$.
   Their values are precisely $0,\ldots,n$ (`P.M60291 164–185`).
2. **The linear error.** The affine part satisfies
   $|v-c\ell^2|\le K(\ell+1)$ with $\ell\ge0$ on the wedge.
   Indeed, with $\kappa=\min(p,p+q\alpha)>0$, one has
   $\kappa x\le px+qy$ in both sign cases for $q$, using
   $0\le y\le\alpha x$. Hence
   $|dx+ey+g|\le(|d|+|e|\alpha)x+|g|$ is at most a constant
   multiple of $\ell+1$ (`P.M60291 187–214`).
3. **The triangle count.** The imported hypothesis `hTriangle`
   supplies $M$ with
   $|\#\{\ell\le R\}-AR^2|\le MR$ for $R\ge1$, where
   $A=\alpha/(2p(p+q\alpha))$ (`P.M60291 255–280`). The inequalities
   $\alpha>0$, $p>0$ and $p+q\alpha>0$ give $A>0$. Geometrically
   $A$ is the area for $R=1$. The triangle $\{0\le y\le\alpha x,\ px+qy\le R\}$
   has vertices $(0,0)$, $(R/p,0)$ and
   $(R/(p+q\alpha),\alpha R/(p+q\alpha))$, hence area
   $\frac12\cdot\frac{R}{p}\cdot\frac{\alpha R}{p+q\alpha}=AR^2$.

Set $K_0=\max(K,0)$ and $B=2K_0+1$ (`P.M60291 96–102`).
For $R\ge1$, every point with $\ell\le R$ satisfies
$v\le\lfloor\max(c,0)R^2+BR\rfloor$ since $v$ is an integer.
The triangle count is therefore at most the packing count at this
cutoff. Comparing the quadratic coefficients gives $A\le\max(c,0)$,
hence $c>0$ because $A>0$ (`P.M60291 103–131`).

For $R\ge1$ large enough that $K_0\le cR$ and $B\le cR$, the cutoff
$cR^2-BR$ is nonnegative. A point with $\ell>R$ would satisfy
$v\ge c\ell^2-K_0(\ell+1)>cR^2-BR$. Thus every point with
$v\le\lfloor cR^2-BR\rfloor$ has $\ell\le R$. Comparing the counts in
this direction gives $c\le A$ (`P.M60291 132–162`). In both directions
a positive difference between the leading coefficients would make a
positive multiple of $R^2$ at most a linear function of $R$ for all
large $R$. This proves $c=A$.

## Reading the source

References are inclusive lines in the Alpöge–Anonymous–Claude archive
`project-07`. Use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-07 P.M60291
python3 scripts/inventory.py --read . project-07 P.M60291 | cat -n | sed -n '216,295p'
```

For another distinct-output count see [Erdős–Szemerédi](ErdosSzemeredi.md).
The [four-term bound](FourTermEquation.md) uses polynomial evaluations in a
height estimate over a number field. This guide traces source text without a
Lean rebuild or an independent check of the imported results.
