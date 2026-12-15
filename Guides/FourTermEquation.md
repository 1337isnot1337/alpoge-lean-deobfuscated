# A four-term height bound, including one zero coordinate

The [entry point](../EntryPoints/project-12/FourTermEquationA.lean#L20-L26) proves `FourTermEquation.Bound`.
Its most instructive step is a change of variables. A bound for **four nonzero terms**
can control a solution with just **three nonzero terms**. It costs one increment in
an argument of the Ackermann function.

## What is bounded

Take any number field $F$ of degree $d$ and discriminant $\Delta$.
Take a natural number $N\ge 7$ with $N\ne 8$, and two tuples $c,x\in F^4$.
Set $s_i=c_i x_i^N$. The hypotheses are

* every $c_i$ is nonzero,
* $\sum_i s_i=0$,
* $s_i+s_j\ne 0$ for every pair of distinct indices.

Let $S$ be the finite primes where **some** coefficient has multiplicative
valuation different from $1$. A zero or a pole of any coefficient contributes.
Write $W(S)=\sum_{v\in S}\log \mathrm{N}\mathfrak p_v$. Each prime contributes
once, regardless of order or how many coefficients it affects.
With $h$ the source's projective tuple `logHeight` and $A(m)=\mathrm{ack}(13,m)$,
the conclusion is

$$
N h(x)\le h(c^{-1})+A(28)W(S)+A(d+29)(1+\log|\Delta|).
$$

The reciprocal is coordinatewise. There is no division by $d$ in this statement.
See `Statements.FourTermEquation 14–15`, `Statements.FourTermEquation 22–27` and
`Statements.FourTermEquation 31–35`. The wrapper `Statements.FourTermEquationProvedA 10–16`
uses definitional equality for the count, bound and hypotheses. The call
`P.M20912 35` applies `w502001` to `v211985`. Their types in `P.M85440 11–12`
and `P.M85440 38` expose the stronger hypothesis and the change from $28$ to $29$.

## The nonzero case and the missing exponent

First suppose every $s_i$ is nonzero (`P.M68112 21–22`).
At a prime $v$ choose $k$ maximizing the multiplicative valuation of $s_k$.
In ordinary additive notation define

$$
m_j=\mathrm{ord}_v(s_j/s_k)\ge 0.
$$

For $v\notin S$ we have $m_j=N\,\mathrm{ord}_v(x_j/x_k)$.
So every $m_j$ is either zero or at least seven, and $m_j=8$ would force $N=8$.
This is `P.M06116 13–23`. Lean writes the value at order eight as `WithZero.exp (-8 : ℤ)`.

Why are **both** tests useful? The imported alternative in `P.M85440 7–9`,
supplied by `P.M71664 7`, gives two branches.

1. The ordinary bound for $h(s)$ charges primes with some $1\le m_j\le 6$
   (`P.M03121 34–36`). They are all in $S$, so their weight is at most $W(S)$.
2. On the exceptional locus the four terms, after permutation and passage to
   an algebraic closure, have the shape $(a^8,b^8,-c_0^8,-e^8)$ with
   $a^2+b^2=\alpha c_0e$, $c_0^2+e^2=\alpha ab$ and $\alpha^4=2$
   (`P.M19956 97–99`). The estimate `P.M02276 181–185` needs one fixed
   index $i$ such that $m_i\ne8$ at every prime outside $S$. The calculation
   above works for every index, so the proof takes $i=0$.

The second estimate has real mathematical content beyond the valuation test.
`P.M02276 191–225` treats exceptional parameter values separately, then recovers
parameters in $F$ in the remaining case. In `P.M02276 226–241` the equality
$2x^2+3x+2=0$ for a parameter $x$ gets a direct bound. Otherwise the proof
uses the separable polynomial estimate of `P.M03121 16–26` with degree three
and accuracy parameter eight, hence the factor $3-1-1/9=17/9$.
That estimate uses the normalized one-variable height `logHeight₁ x / d`.

`P.M02276 244–276` combines the two branches, absorbing their constants.
Finally $x^N=c^{-1}s$ coordinatewise, so $N h(x)\le h(c^{-1})+h(s)$.
This yields the desired estimate with $A(d+28)$ in `P.M02276 294–305`
and `P.M71664 9`. At $N=8$ the order test breaks down. This explains
the exclusion in this argument without deciding the bound at that exponent.

## Recovering a solution with a zero

Two zero coordinates would violate the pair condition. If there is exactly one,
write the other terms as $t,u,v$ with $t+u+v=0$. Choose $t$ different from
both $u$ and $v$. Such a choice is possible because three equal nonzero
terms cannot sum to zero in characteristic zero (`P.M08018 213–228`).
Replace the four terms by

$$
(2t,-t,u,v).
$$

The sum remains zero. Pair sums are $\pm t$, $\pm(t-u)$ and $\pm(t-v)$,
all nonzero (`P.M08018 122–136`). For instance, over $\mathbb Q$ take
$c=(1,1,-2,1)$ and $x=(1,1,1,0)$. Choosing $t=-2$ gives $(-4,2,1,1)$.

For indices $a,b,e$ carrying $t,u,v$, use
$x'=(x_a,x_a,x_b,x_e)$ and $c'=(2c_a,-c_a,c_b,c_e)$.
Every nonzero coordinate survives, giving $h(x)\le h(x')$ (`P.M08018 150–173`).
Two costs remain.

* Multiply $(c')^{-1}$ by the common scalar $2$. The result is the corresponding
  selection of $c^{-1}$ times $(1,-2,2,2)$. Thus $h((c')^{-1})\le h(c^{-1})+d\log2$
  (`P.M08018 138–148`).
* New bad primes lie over $2$. Their total weight is at most $d\log2$
  (`P.M08018 74–78` and `P.M08018 174–211`).

The inequality $d+A(28)d+A(d+28)\le A(d+29)$ in `P.M08018 29–38` pays for both.
`P.M08018 232–270` joins the nonzero case to the four possible positions of a zero.

### Why a term distinct from the other two always exists

The choice of $t$ above is not made by searching among the three terms.
`v918387` in `P.M08018 213–217` takes three indices $p,q,r$ covering every
nonzero coordinate of $x$, with the three terms $c_px_p^N$, $c_qx_q^N$ and
$c_rx_r^N$ all nonzero and summing to zero. It then tries the terms in a
fixed order. The last line, `P.M08018 228`, splits the first term $p$ when
it differs from both of the others, which is exactly the pair
`hab` and `hae` required by `v537254` at `P.M08018 150–156`.

If the first two terms are equal, the proof splits the third term instead.
The application at `P.M08018 219` passes the indices in the order $r,p,q$,
so $r$ becomes the term to be split and $p$ and $q$ become the other two.
Distinctness is proved, not assumed. If the $r$ term equalled the $p$ term,
then $(hs+hpq-h)/3$ would give the $p$ term equal to zero, contradicting
`hp` (`P.M08018 221`). If it equalled the $q$ term, then
$(hs+2hpq-h)/3$ would give the same contradiction (`P.M08018 222`).
Here $hs$ is the three-term sum, $hpq$ is the assumed equality of the
$p$ and $q$ terms, and $h$ is the supposed equality involving $r$.
Each combination isolates three copies of the $p$ term and divides by $3$,
so three equal nonzero terms cannot sum to zero. The second equality case
keeps the same shape: if the $p$ term equals the $r$ term, the proof
splits $q$ instead, with the two contradictions at `P.M08018 226–227`.

With a term $t$ distinct from the other two $u$ and $v$, the replacement
$(2t,-t,u,v)$ is checked by `w814917` at `P.M08018 122–124`. Its proof has
three components. The sum is zero by `linear_combination hs`
(`P.M08018 126`). Every entry is nonzero by `fin_cases` and the three
nonvanishing hypotheses (`P.M08018 127`). The six pair sums are nonzero:
$2t+(-t)=t$, $2t+u=t-v$, $2t+v=t-u$, $-t+u=-(t-u)$, $-t+v=-(t-v)$ and
$u+v=-t$, after using $t+u+v=0$ to rewrite each sum. The six cases are
closed in `P.M08018 128–136` by the nonvanishing of $t$ and the two
distinctness hypotheses. `v537254` then rewrites the substituted terms as
$![2*(c_ax_a^N),-(c_ax_a^N),c_bx_b^N,c_ex_e^N]$ and applies `w814917`
(`P.M08018 159–164`), so the four-term bound applies to the new tuple.

## Reading the source

References give module names and inclusive lines in the Alpöge–Anonymous–Claude
archive `project-12`. With the source available, use the
[inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-12 P.M08018
python3 scripts/inventory.py --read . project-12 P.M08018 | cat -n | sed -n '122,165p'
```

For different uses of a zero coordinate compare the finite sets in
[Erdős–Szemerédi](ErdosSzemeredi.md). The count of polynomial outputs in
[Polynomial values](PolynomialValues.md) concerns a different meaning of “value”
from the prime valuations here. This is a source reading without a Lean rebuild
or independent verification of the imported estimates.
