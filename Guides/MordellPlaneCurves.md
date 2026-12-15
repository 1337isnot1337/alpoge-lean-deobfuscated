# How genus enters the height bound for plane curves

The proof turns a geometric hypothesis into a **lower bound for the degree of a denominator**. That forces two polynomial norms to have limited common factors. A separate arithmetic argument then bounds a coordinate of the transformed curve. The last step transfers this estimate back to the original point.

The [reading edition](../EntryPoints/project-11/MordellPlaneCurves.lean#L22-L35) identifies five definitions and the final theorem. This guide follows the Alpöge–Anonymous–Claude project 11 source, without a fresh Lean build or independent verification of the inputs.

## What the statement assumes

Let $K$ be a number field of degree $d$, choose an embedding into $k=\overline{\mathbb Q}$, and let $G\in K[X,Y]$ have total degree at most $\delta$. Write $h(z)=\mathrm{logHeight}_1(z)/d$ and suppose $h(G_m)\le\eta$ for every coefficient. For a solution $G(x,y)=0$ in $K$, `Statements.MordellPlaneCurves 57–68` gives, with $X_\ast=15\delta d$,

$$
\max(h(x),h(y))\le
X_\ast^{2\cdot10^9d}(1+\eta+\log|\operatorname{disc}K|)
+X_\ast^{4\cdot10^{16}d}.
$$

The extra predicate `HasLargeHeight` is easy to misread. It contains **no numerical height inequality**. After mapping coefficients to $k$, it requires irreducibility and a field $\Omega=k(u,v)$ with $u$ transcendental, $G(u,v)=0$ and genus $g\ge2$ (`Statements.MordellPlaneCurves 45–47`). The pair $u,v$ lives in the function field, whereas $x,y$ are the coordinates of the point being bounded.

The genus convention is explicit. The places are surjective discrete valuations trivial on nonzero constants. For every divisor $D$ of sufficiently large degree, the dimension of the span of functions satisfying the valuation bounds is $\deg D+1-g$ (`Statements.MordellPlaneCurves 32–41`). In particular the argument uses the function-field genus. The statement makes no smoothness assumption on the displayed plane equation.

`P.M09518 6–14` applies a coordinate estimate at indices $0$ and $1$. The proof of that estimate in `P.M00823 20–29` separates the change of model (`w415927`) from the arithmetic height inequality (`w238596`).

## Choose a function that detects ramification

The first model has a transcendental parameter $t$, degree $N=[\Omega:k(t)]\le\delta$, a derivation $\partial$ with $\partial t=1$, and a generator $y_\ast$ satisfying a monic polynomial $g_0(t,Y)$. All poles of $t$ are simple. The integral model includes a nonzero $\Delta(t)$ and a polynomial $B$ with

$$
B\,\partial_Y g_0\equiv \Delta\pmod{g_0}.
$$

See `P.M39105 9–24`, `P.M39105 41–59` and the existence statement in `P.M39105 104–112`. The set $S$ of roots of $\Delta$ contains all finite branch values and has size at most $2\delta^3$ (`P.M96308 140–155`).

A second generator $s$ is integral over $k[t]$ and satisfies $\operatorname{ord}_Q(\partial s)=-(e_Q-1)$ whenever $Q$ lies over a finite $b$ with $e_Q=\operatorname{ord}_Q(t-b)\ge2$. This is the additive-order version of the `WithZero.exp` convention in `P.M39105 20–24`. The exact pole order matters.

* At each ramified place, `P.M17647 30–46` isolates a proper subspace of choices to avoid. The proof uses coefficients $j^{i+\delta h}$ indexed by pairs $(h,i)$, with $0\le i<\delta$. The exponents are distinct. `P.M17647 47–82` chooses a single bounded $j$ avoiding the exceptional subspaces and produces an integral function $w$.
* Another finite exclusion chooses $0\le c\le\delta^2+2\delta^4$ so $s=w+cy_\ast$ generates the field over $k(t)$ and retains the required derivative poles (`P.M17647 109–124` and `P.M17647 156–175`). `P.M96308 133–139` uses a representation $s=A(t,y_\ast)/\Delta(t)^{2\delta^5+1}$.

## Why the denominator degree exceeds twice the covering degree

The crucial lemma is `v796865` in `P.M62953 31–256`. Its compact statement appears in `P.M39105 87–92`. It gives $N\ge2$ and an integer $0\le l\le |S|N$ such that **every** representation

$$
\nu(t)=\operatorname{Norm}_{\Omega/k(t)}(l+\partial s)
=\frac{A_0(t)}{B_0(t)},\qquad B_0\ne0
$$

has $\deg B_0>2N$. Here is the role of the shift $l$.

1. Form the divisor $R=\operatorname{div}(dt)+2(t)_\infty$. Simple poles give $R_Q=0$ over infinity. At a finite point its coefficient is $e_Q-1$. `P.M62953 61–89` calculates $\deg R=2g-2+2N$.
2. When taking a norm, a zero on one sheet could cancel a pole on another. Over each $b\in S$ there are at most $N$ points. Avoid the negatives of the residue values of $\partial s$ at those points. Among $|S|N+1$ consecutive integers one works (`P.M62953 119–149`). Adding this constant leaves every existing pole of order $e_Q-1$ intact (`P.M62953 150–161`).
3. At each $b\in S$ the order of the norm is at most the negative of the sum of the ramification contributions above $b$ (`P.M62953 178–197`). The corresponding powers of $T-b$ must divide $B_0(T)$. Summing over the distinct $b$ gives $\deg B_0\ge2g-2+2N>2N$ (`P.M62953 217–256`).

This last strict inequality is where genus at least two makes a difference. For genus one the displayed degree calculation gives only $2N$.

## Translate the denominator into a polynomial condition

The new equation $F(U,V,Z)$ is monic of degree $N$ in $Z$. Its coefficient of $Z^i$ is homogeneous of degree $a(N-i)$ in $U,V$, where $a=28\delta^9$. It satisfies $F(1,t,s)=0$. The factor $28$ comes from $2\delta\cdot14\delta^8$ (`P.M39105 131–142` and `P.M96308 163–172`).

Take the two norms, in the algebra obtained by adjoining a root of $F$, of

$$
F_Z\qquad\text{and}\qquad -F_V+lU^{a-1}F_Z.
$$

Call them $D_0,D_1$. The defining condition `v999155` in `P.M40876 13–32` requires that every common divisor $H$ satisfy

$$
\deg H+2N<aN(N-1).
$$

Differentiating $F(1,t,s)=0$ gives $-F_V=F_Z\,\partial s$ at the point. Thus $D_1(1,t)=D_0(1,t)\nu(t)$ with $D_0(1,t)\ne0$ (`P.M09888 338–361`). Write $D_0=HB$ and $D_1=HA$. Cancellation makes $B(1,t)$ a denominator for $\nu$, so $\deg B\ge\deg B(1,t)>2N$. Combining this with the degree bound on $D_0$ proves the common-divisor inequality (`P.M09888 406–433`).

## Where the height estimate enters

The transformed equation comes with a bound on the sum $\Sigma$ of the coefficient heights of $F$ and the auxiliary data, defined in `P.M40876 44–46` and `P.M97649 7–11`. With $Y_\ast=15aNd$, the arithmetic input gives

$$
h(t_0)\le Y_\ast^{16\cdot10^7d}(1+\Sigma+\log|\operatorname{disc}K|)
+Y_\ast^{31\cdot10^{14}d}
$$

when $F(1,t_0,s_0)=0$ (`P.M92723 8–9` and `P.M10611 167–192`). Its proof is another place to study the vanishing argument used in [Effective Roth](EffectiveRoth.md), now over a number field.

* Assuming the height is too large, `P.M10611 113–128` invokes the construction specified in `P.M87940 27–46`. There are five integral coordinates and two relations. In the notation of `P.M58935 16–21` these are a transformed equation $\widetilde F(z_0,z_2,z_1)=0$ and $m_0=z_3z_0+z_4z_2$.
* The selection rule `P.M56484 104–119` supplies a prime avoiding an excluded integer and $d$ maps from the ring of integers into Witt vectors. Their product on each element equals its norm. The rule forces vanishing for every polynomial in a prescribed space at the combined coordinate point.
* `P.M10611 129–143` invokes local nonvanishing witnesses for each map. `P.M88021 244–263` multiplies the polynomials in their separate coordinate blocks. `P.M88021 289–293` checks membership and nonvanishing of the product. This contradicts the selection rule. The production of the local witnesses is a separate input to this argument.

Finally, specialization at $\Delta(t_0)=0$ requires a separate estimate because of the denominator in $s$. `P.M70076 247–255` and `P.M96308 182–187` retain a direct small-height alternative. Otherwise each original coordinate has height at most $(\delta+2)^6(1+\eta+h(t_0))$. The full change-of-model estimate in `P.M39105 144–152` gives $\Sigma\le(\delta d+2)^{200}(1+\eta)$. Since $N\le\delta$, one has $Y_\ast\le X_\ast^{10}$. `P.M00823 37–51` and `P.M00823 63–69` absorb these factors into the two final exponents.

For the genus calculation, use the [source inventory](../CONTRIBUTING.md#trace-the-mathematics) with [MIT archive part 10](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).

```sh
python3 scripts/inventory.py --copies project-11 P.M62953
python3 scripts/inventory.py --read . project-11 P.M62953 | cat -n | sed -n '119,161p'
```
