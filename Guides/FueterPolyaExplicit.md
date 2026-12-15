# Fueter–Pólya explicit injectivity over the rationals

Let $T_0(z)=z$ and $T_{h+1}(z)=2^{T_h(z)}$.
For **every odd natural number** $n\ge T_6(421)$, the function

$$
F_n\colon\mathbb Q^2\longrightarrow\mathbb Q,\qquad F_n(x,y)=x^n+3y^n
$$

is injective. Thus $421$ is the input to six exponentiations. The cutoff is even, so the first eligible odd integer is $T_6(421)+1$.
The same cutoff works for all rational inputs, regardless of denominators.

The [entry point](../EntryPoints/project-03/FueterPolyaExplicit.lean#L12-L24) identifies the predicate by reflexivity, specializes the equality at $421$ and transports the theorem.
See `Statements.FueterPolyaExplicit 11–17` and `Statements.FueterPolyaExplicitProved 4–12`.
Unqualified source references here use `project-03` of the Alpöge–Anonymous–Claude archive.
This walkthrough follows the source without independently checking the upstream arithmetic estimates in Lean.

Oddness matters since even powers identify $(1,0)$ and $(-1,0)$.
Oddness alone is insufficient. At $n=1$ both $(3,0)$ and $(0,1)$ map to $3$.
The theorem gives a sufficient bound and leaves smaller odd exponents undecided by this statement.

## The arithmetic input

`P.M89084 92–96` isolates the following implication. Suppose a natural number $A$ works for both $r=3$ and $r=4$.
For every integer tuple $x=(x_i)_{i=1}^r$ with sum zero, gcd one and **no nonempty proper vanishing subsum**, require

$$
|x_i|\le \exp(A)\operatorname{rad}\left(\left|\prod_j x_j\right|\right)^4
\quad\text{for every }i.
$$

Here the radical is the product of distinct prime divisors.
Singleton subsums ensure that all $x_i$ are nonzero.
The conclusion is injectivity of $F_n$ for odd $n>24+2A$.
The proof of this implication in `P.M15143` is shared with `project-05`. Its two copies have identical SHA-256 hashes.

## From a collision to a primitive tuple

Suppose $F_n(u,v)=F_n(u',v')$.
`P.M15143 333–360` multiplies through by the $n$th power of the product of the four positive denominators.
It suffices to prove

$$
a^n+3b^n=c^n+3e^n\quad\Longrightarrow\quad (a,b)=(c,e)
$$

for integers. If the four coordinates are zero this holds immediately.
Otherwise divide all four by their positive gcd and cancel its $n$th power (`P.M15143 302–331`).
Now no prime divides all coordinates. The proof will take a **second gcd**, this time of the weighted powers, before applying the arithmetic input.

### Why there are three or four summands

Odd powers are strictly increasing on integers. If $a=c$ or $b=e$, equality follows in the other coordinate.
Also $x^n=3y^n$ with $n\ge2$ forces $y=0$. Otherwise the 3-adic valuations would satisfy
$n\,v_3(|x|)=1+n\,v_3(|y|)$, impossible modulo $n$ (`P.M15143 16–28`).

Assume a genuine collision remains. In the zero sum $(a^n,3b^n,-c^n,-3e^n)$, a vanishing pair involving the first term would give one of the following.

* $a^n+3b^n=0$. Replace $b$ by $-b$ in the valuation argument and apply it on both sides of the original equality.
* $a^n=c^n$, already excluded by injectivity of the odd power.
* $a^n=3e^n$. The valuation argument gives $e=0$, and the other pair then gives $b=0$.

Each possibility contradicts a genuine collision (`P.M15143 211–239`).
Every other vanishing pair would leave its complementary pair vanishing too.
Thus if all four coordinates are nonzero, no proper nonempty subsum vanishes.
If one coordinate is zero, the remaining three must be nonzero, and their sum zero rules out any zero pair.
See `P.M15143 30–66` for the subsum lemmas and `P.M15143 240–294` for all four ways a zero coordinate can occur and the four-term case.

## Where the number 24 comes from

Write the surviving terms as $s_i z_i^n$ with $s_i\in\{1,-1,3,-3\}$ and $z_i\ne0$.
The coordinates have no common prime divisor, hence $\gcd_i z_i^n=1$.
Set $g=\gcd_i(s_i z_i^n)>0$. Since each $s_i$ divides $3$, we have $g\mid3$.
The tuple $x_i=s_i z_i^n/g$ now meets all the hypotheses of the arithmetic input (`P.M15143 67–128`).

Take $M=\max_i |z_i|$, attained at $i_0$. Suppose $M\ge2$.
Every prime dividing $\prod_i x_i$ divides $3\prod_i z_i$.
Having at most four summands gives

$$
\operatorname{rad}\left(\left|\prod_i x_i\right|\right)\le 3M^4.
$$

The bound $g\le3$ gives $M^n\le3|x_{i_0}|$.
Combining the estimates and using $\exp(A)\le4^A$ yields

$$
M^n\le3\exp(A)(3M^4)^4\le243\cdot4^A M^{16}.
$$

On the other hand $n>24+2A$ implies $n-16\ge9+2A$, whence

$$
M^n\ge2^{9+2A}M^{16}=512\cdot4^A M^{16}.
$$

This is the contradiction in `P.M15143 129–203`. It explains the chosen margin $24$ without claiming it is optimal.
Thus every original primitive coordinate lies in $\{-1,0,1\}$.
Odd powers fix these three integers, so $a-c=3(e-b)$. The only multiple of three in $[-2,2]$ is zero, giving equality of both pairs (`P.M15143 8–14` and `P.M15143 295–300`).

## Supplying the bound

The rest of the proof has to provide a single $A$ for the tuple estimate. The symbol $j$ below is the number of summands minus one, distinct from the exponent $n$.

1. `P.M15024 15–20` supplies an estimate for a system of $j+1$ linear forms, the coordinate forms together with their sum (`P.M41196 53–70`).
   `P.M72944 10–76` uses this to prove a height bound of the type in `P.M41196 91–97`.
   If the first estimate uses a constant function $S$, the new function is
   $U(j,d,t)=S(j,d,(t+1)(\binom j2+1))+2j^2$ (`P.M96122 42–43`).
2. `P.M22364 13–45` specializes the number field to $\mathbb Q$ and exponentiates the logarithmic inequality for a primitive integer tuple.
   At $t=0$ the power of the radical is $\binom j2+1$, equal to two for three summands and four for four summands.
   Since the radical is at least one, `P.M12871 13–29` uses power four in both cases and any common upper bound on $U(j,1,0)$ for $j\le3$.
3. `P.M15024 322–331` bounds $U(j,d,0)$ for $20\le y$ and $j,d\le y$ by $2^{2^{T_4(y+400)}}=T_6(y+400)$.
   The extra two exponentiations are built into the bound predicate (`P.M26213 26`).
   Set $y=20$. We may take **$A=T_6(420)$**.
4. `P.M12871 31–50` proves $24+2T_6(420)<T_6(421)$.
   Specifically $T_4(420)\ge2$ and $T_4(421)\ge T_4(420)+1$ by `P.M26213 9–24`.
   For $v\ge u+1$ and $u\ge2$, one has $24+2\cdot2^{2^u}<2^{2^v}$.
   This strict comparison is why the public statement can use an inclusive lower bound.

In fact `P.M12871 44–52` proves the predicate for every starting value $z\ge421$ before specializing to $421$.

## Compare the other rational statement

The [rational part of the conjecture](../EntryPoints/project-05/FueterPolyaConjectureB.lean#L272-L297) uses a different choice, $A=U(2,1,0)+U(3,1,0)$ with its own named constant function, and states $n>24+2A$.
The explicit theorem bounds the individual constants directly and uses a common majorant.
Its conclusion concerns injectivity alone. The impossibility of a polynomial bijection $\mathbb Q^2\to\mathbb Q$ is a separate assertion in the other project.

To inspect the numerical contradiction, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-03 P.M15143
python3 scripts/inventory.py --read . project-03 P.M15143 | cat -n | sed -n '171,203p'
```
