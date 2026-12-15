# Szpiro’s conjecture over number fields and over the rationals

Both proofs use $c_4^3-c_6^2=1728\Delta$. Over a number field the source applies abc to $j/1728$ and accounts for common factors place by place. Over $\mathbb Q$ it first extracts fourth and sixth powers from integral invariants and then applies integer abc. In both proofs the cost of the two powers is $1/3+1/2=5/6$. The remaining sixth explains the limiting exponent.

The Alpöge–Anonymous–Claude release splits `Statements.SzpiroConjecture 175–191` across two projects. The statement files are byte-identical. Each project proves named parts in its own environment.

| Project and reading edition | Public parts | Original theorem |
| --- | --- | --- |
| [project-05, part A](../EntryPoints/project-05/SzpiroConjectureA.lean#L67-L82) | `OverField ∧ ConstantComputable` | `w307933.w765667` |
| [project-10, part B](../EntryPoints/project-10/SzpiroConjectureB.lean#L114-L126) | `OverRationals` | `w266767.w765667` |

These are original source references, checked against the inventory. This walkthrough does not independently verify the imported abc estimates, identify the formal conductor with other definitions in the literature, or report a new Lean build. The [sharp version](SzpiroConjectureSharp.md) has additional conclusions.

## Part A in project-05

### Which discriminant and which conductor?

`Statements.SzpiroConjecture 39–63, 79–87` takes a number field $F$ of degree $d$ and a Weierstrass curve $W/F$ with $\Delta\ne0$. At each finite place $v$ let $m_v$ be `minDiscOrd`. To compute its defining infimum, vary the model by changes of variables over $F$ and require all five coefficients to be integral at $v$. The test for an index $n$ is that the resulting discriminant fails to be divisible by the $(n+1)$st power of the prime. The source can therefore work with a different minimizing model at each place.

The tame exponent $f_v$ is zero if $m_v=0$. Otherwise it is one if a minimizing model has $c_4$ a unit, and two in the remaining case. Write

$$
D=\frac1d\sum_v m_v\log Nv,\qquad T=\frac1d\sum_v f_v\log Nv,\qquad
L=\frac{\log|\operatorname{disc} F|}{d},
$$

where $Nv$ is the absolute ideal norm. The first quantity concerns the curve and the third concerns its base field. For every $m\in\mathbb N$ the target is

$$
D\le \left(6+\frac1{m+1}\right)(T+L)+7C(d,36m+40)+72.
$$

Here $C(d,t)=\operatorname{tower}(100(d+1),d+t)$, with $\operatorname{tower}(0,x)=x$ and each subsequent step replacing the value by 2 raised to that value (lines 11–23).

### How the local terms lead to the exponent

`P.M52474 44–47` invokes `w664660` with the number-field abc estimate `w882926`. Its input is spelled out in `P.M24050 10–12` and `P.M71087 21–25`. For $x\ne0,1$, absolute logarithmic height $h$ and $\epsilon=1/(t+1)$, it gives

$$
h(x)\le (1+\epsilon)(R(x)+L)+C(d,t).
$$

Here $R(x)$ sums $\log Nv/d$ once at each place where $x$ or $x-1$ is a nonunit. `P.M15099 16–22` gets this estimate from `P.M84615 251–275`, which enlarges an earlier constant to the displayed tower. Follow `P.M18111 54–55` and `P.M05588 58–61` to see the local estimates supplied to the reduction.

Suppose $c_4c_6\ne0$. Set $j=c_4^3/\Delta$ and
$x=j/1728$. Then $x-1=c_6^2/(1728\Delta)$, so abc applies. Use additive orders and put

$$
s_v=(\operatorname{ord}_v\Delta-m_v)/12,\quad
a_v=\operatorname{ord}_v c_4-4s_v,\quad b_v=\operatorname{ord}_v c_6-6s_v,
$$

$$
g_v=\min(3a_v,2b_v,m_v+\operatorname{ord}_v1728).
$$

`P.M44073 172–197` defines these adjusted orders and states the local inequality. With $r_v$ the indicator for the radical $R(x)$ it reads

$$
g_v+r_v\le a_v+b_v+f_v+4\operatorname{ord}_v6.
$$

Why is there a correction at 2 and 3? `P.M75699 38–112` uses a uniformizer $\pi$ and a short Weierstrass model. If the minimal invariants are divisible to orders $4t$ and $6t$, rescaling by $\pi^t/6$ would contradict minimality whenever $t>\operatorname{ord}_v6$. `P.M31966 166–229` chooses a minimizing model with `Nat.sInf_mem` and uses this restriction in the three conductor cases. For example, at a prime away from 6 with $m_v>0$ and $a_v=0$, the common order $g_v$ vanishes and $f_v=1$ already covers $r_v$.

Write $A,B,G$ for the normalized sums of $a_v,b_v,g_v$ against $\log Nv$ and $H=h(x)+G$. The estimates in `P.M44073 201–214`, proved in `P.M28203 269–352` and `P.M37077 325–374`, separate two cases.

* When both invariants are nonzero, $D\le H$, $3A\le H$ and $2B\le H+\log 2$. Thus $A+B\le 5H/6+(\log 2)/2$.
* When either invariant vanishes, $D\le 5T+12\log 6$. Here $j$ is 0 or 1728. The proof handles this case before the call to abc at $x$.

`P.M14037 377–439, 482–538` combines the estimates. In the first case, summing the local inequality gives $G+R(x)\le A+B+T+4\log 6$. Since $G\ge0$, adding $G$ to the abc estimate and inserting the bound on $A+B$ yields

$$
\frac{1-5\epsilon}{6}H
\le(1+\epsilon)\left(T+L+4\log6+\frac{\log2}{2}\right)+C(d,t).
$$

The proof bounds the two logarithmic corrections together by 8. It treats the exceptional case using abc at $-1$ to control the constant term. The resulting estimate works for $\max(D,h(j)-\log1728)$.

### Why the input is shifted by 40

Set $t=36m+40$. Then $0<\epsilon=1/(36m+41)<1/5$ and

$$
\frac{6(1+\epsilon)}{1-5\epsilon}=6+\frac1{m+1}.
$$

`P.M20432 15–35, 37–45, 47–75` obtains additive cost $7C(d,t)+56$ for the maximum. The common public allowance $7C(d,t)+72$ also covers restoring $\log1728$ in the $j$ estimate. `Statements.SzpiroConjectureProvedA 9–42` transports **only the first projection** of `w336477`, the discriminant bound, along with a separate proof of `Computable₂`.

For computability, `P.M15099 24–30, 41–44` expresses the tower by primitive recursion. `P.M59046 13–28` composes a computable binary function with $m\mapsto36m+40$ and $u\mapsto7u+72$. `P.M25538 76–77` extracts precisely this component. It is the numerical constant function whose computability is asserted.

## Part B in project-10

### The conductor comes from Tate forms

`Statements.SzpiroConjecture 31–33, 95–160` requires a globally minimal integral equation, meaning that no integral model related by a rational variable change has smaller absolute discriminant. At $p$ consider integral $p$-adic models of the rational curve in the listed Tate forms. For a model $U$ and symbol $\kappa$ the candidate exponent satisfies

$$
f+\operatorname{componentCount}(\kappa)=v_p(\Delta_U)+1.
$$

`conductorExponent` takes the infimum of those natural numbers, and `conductor` forms $N=\prod_p p^{f_p}$. For a model of type $\mathrm I_n$, the discriminant valuation is $n$ and the component count is $\max(n,1)$. The candidate exponent $f=n+1-\max(n,1)$ is zero at $n=0$ and one at $n>0$ (`Statements.SzpiroConjecture 105–106, 136–137, 151–153`).

The proof first works with $T_W=Q(c_4,\Delta)$, where
$Q(x,z)=\prod_{p\mid z}p^{1+\mathbf1_{p\mid x}}$ (`P.M44073 11–19`). `P.M60503 55–64` and `P.M15595 39–71` give exponent zero off $\Delta$, one at primes dividing $\Delta$ but coprime to $c_4$, and between 2 and $2+v_p(1728)$ at primes dividing both $\Delta$ and $c_4$. `P.M93117 31–48, 61–71` reduces the product to primes dividing $\Delta$ and gets $1\le N$ and $T_W\mid N$. This is the direction needed to replace $T_W$ by $N$.

### From integer abc to a bound for all three invariants

For $n\ge0$ set $\epsilon=1/(n+6)$ and $K=\operatorname{tower}(3,12(n+5)+90)$. The public definition at `Statements.SzpiroConjecture 170–171, 181–186` fixes

$$
B=6\big(K(36N)^{1+\epsilon}\big)^{1/(2(1-5\epsilon))}.
$$

`P.M04824 9–10, 15–25` supplies integer abc at index $n+5$ via `P.M15099 12–18` and `P.M51623 25–35`. The input in `P.M71087 10–13` bounds $c$ for positive coprime $a+b=c$ by $K\operatorname{rad}(abc)^{1+\epsilon}$. Follow `P.M56423 9–11` into `P.M75345 16–19, 63–76`.

1. Choose the largest positive $u$ with $c_4=u^4x$ and $c_6=u^6y$ for integers $x,y$. `P.M15763 10–19, 42–61` compares the integral short model with coefficients $-27x,-54y$ to the original. Its discriminant is $(6/u)^{12}\Delta$, so minimality forces $u\le6$. This explains the bounded search in `P.M63382 49–73`. No prime can divide $x$ to order at least 4 and $y$ to order at least 6 simultaneously.
2. Put $z=x^3-y^2\ne0$, $M=\max(|x|^3,y^2,|z|)$. For $xy\ne0$, divide the signed triple $x^3,-y^2,z$ by $g=\gcd(x^3,-y^2)$ before applying abc (`P.M86726 36–55`). The prime-by-prime divisibility at `P.M72165 64–109` gives $g\operatorname{rad}(|q|)\mid |xy|Q(x,z)$ for $q$ the product of the divided terms. Thus $M\le K(|xy|Q(x,z))^{1+\epsilon}$. Since $|xy|^6\le M^5$, this gives $M^{(1-5\epsilon)/6}\le K Q(x,z)^{1+\epsilon}$. `P.M72165 149–268` handles zero invariants separately and carries out the estimate.
3. Since $u^{12}z=1728\Delta$, the extra primes 2 and 3 contribute at most $2^2 3^2=36$ to $Q(x,z)$ beyond $T_W$. `P.M63382 75–108` restores the factor $u^{12}$ and `P.M75345 21–30, 40–49, 63–76` uses monotonicity to obtain
   $$
   \max(|c_4|^3,c_6^2,1728|\Delta|)\le B^{12}.
   $$

The exponent of $N$ after expansion is $6(1+\epsilon)/(1-5\epsilon)=6+36/(n+1)$. The rational parameter has a different scaling from the field parameter.

`Statements.SzpiroConjectureProvedB 29–68` proves equality of the two sets of candidate exponents by matching each Kodaira symbol in both directions, including separate zero and successor cases of $\mathrm I_n^*$. `Statements.SzpiroConjectureProvedB 70–78` takes the first projection of `w066376` **after** supplying the curve and bound arguments. The other projections are used in [the sharp version](SzpiroConjectureSharp.md).

## Reading the originals

With parts 6, 7 and 10 of the [source archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) in the current directory, use the [inventory command](../CONTRIBUTING.md#trace-the-mathematics) to compare the two appearances of $5/6$.

```sh
python3 scripts/inventory.py --read . project-05 P.M14037 | cat -n | sed -n '516,538p'
python3 scripts/inventory.py --read . project-10 P.M72165 | cat -n | sed -n '213,268p'
```
