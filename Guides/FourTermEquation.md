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

### How Lean decides which term to split

Write $P=c_px_p^N$, $Q=c_qx_q^N$ and $R=c_rx_r^N$. In
`P.M08018 213–217`, the indices $p,q,r$ cover every nonzero
coordinate, the three terms are nonzero and $P+Q+R=0$. The proof
of `v918387` calls `v537254` with the term to split in the first
position. Its hypotheses `hab` and `hae` say that this term differs
from each of the other two (`P.M08018 150–156`).

| Test in order | Indices passed to `v537254` | Term split | Source |
| --- | --- | --- | --- |
| $P=Q$ | $r,p,q$ | $R$ | `P.M08018 218–222` |
| $P\ne Q$ and $P=R$ | $q,p,r$ | $Q$ | `P.M08018 223–227` |
| $P\ne Q$ and $P\ne R$ | $p,q,r$ | $P$ | `P.M08018 228` |

In the first row, either $R=P$ or $R=Q$ would force $3P=0$.
The field has characteristic zero, so this contradicts `hp` ($P\ne0$).
To read the two `linear_combination` calls, treat an equality as its
left side minus its right side. The two expressions below are identically
$3P$, and the corresponding hypotheses make every parenthesis zero.

$$
\begin{aligned}
(P+Q+R)+(P-Q)-(R-P)&=3P,\\
(P+Q+R)+2(P-Q)-(R-Q)&=3P.
\end{aligned}
$$

Lean divides by three in each case. The second row exchanges $Q$ and
$R$ in these calculations. In the last row $Q$ and $R$ may be equal.

With the selected order $t,u,v$, `w814917` proves the conditions for
$(2t,-t,u,v)$ (`P.M08018 122–136`). Its sum is $t+u+v=0$.
Each entry is nonzero, including $2t$ since the field has characteristic
zero. The six pair sums fall into three opposite pairs.

$$
\begin{aligned}
2t+(-t)&=t,         & u+v&=-t,\\
2t+u&=t-v,          & -t+v&=-(t-v),\\
2t+v&=t-u,          & -t+u&=-(t-u).
\end{aligned}
$$

Thus $t\ne0$, $t\ne u$ and $t\ne v$ suffice. In `P.M08018 159–164`,
`v537254` rewrites the terms from $c'$ and $x'$ in precisely this order
and applies `w814917`.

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
