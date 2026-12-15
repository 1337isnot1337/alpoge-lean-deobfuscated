# Effective Roth through a lower bound for binary forms

Why does the proof need three integer coordinates to study one rational approximation? The third coordinate records the **value** of a binary form. A hypothetical small value makes the three coordinates satisfy size restrictions. Those restrictions force a polynomial to vanish at a point where a separate construction gives it nonzero value.

The [Roth entry point](../EntryPoints/project-11/EffectiveRoth.lean#L12-L25) compares the threshold and theorem type by `rfl`. The argument below follows the original Alpöge–Anonymous–Claude project 11 sources. This is a reading of the proof text, without a fresh Lean build.

## What the threshold measures

Write $d=\deg f\ge 2$, $L=\sum_i |f_i|$, $T=n+1$ and $\ell(a)=\lfloor\log_2 a\rfloor$ for positive integers $a$. Assume $f\in\mathbb Z[X]$ is irreducible over $\mathbb Q$ and $f(\alpha)=0$ with $\alpha$ real. For integers $x,y$ with $y>0$, `Statements.EffectiveRoth 12–25` gives

$$
\log y\ \ge\ 2^{2^{64}T^6(\ell(dT)+2)^5}(1+\log L)
\quad\Longrightarrow\quad
|\alpha-x/y|>y^{-2-1/T}.
$$

The unmarked logarithms are natural. The large multiplier applies to **logarithmic** denominator size. The hypothesis allows equality and the conclusion is strict. For $n=0$ and $d=2$ the multiplier is already $2^{243\cdot 2^{64}}$. No coprimality assumption appears here.

`Statements.EffectiveRothProved 4–13` points to `P.M45653 6–15`. Its last application substitutes the actual degree of $f$ into `w978737` in `P.M00090 98–142`. In that proof $t$ denotes the public $n$.

## Where the lower bound comes from

Homogenize $f$ to $F(X,Y)=\sum_i f_i X^iY^{d-i}$ (`P.M40701 10–11`). Write $M=\max(|x|,|y|)$ and $L(F)$ for the sum of absolute coefficients. The intermediate result concerns *all* homogeneous binary forms of degree $d$ squarefree over $\mathbb Q$ (`P.M21204 14–21` and `P.M10391 75–77`). For coprime $x,y$ with $F(x,y)\ne0$, and $\log M$ sufficiently large relative to $1+\log L(F)$, it gives

$$
(d-\kappa-\beta)\log M < \log|F(x,y)|.
$$

The proof first treats positive inputs within a factor $d+2$ of each other, with $F(1,0)\ne0$. In this version the size is the **minimum** of the inputs (`P.M10391 79–87`).

1. **Encode the value.** Put $z=(x,y,F(x,y))$, so $X_2-F(X_0,X_1)$ vanishes at $z$ (`P.M05058 23–28`). Under the negation of the desired bound, set $H=\min(x,y)$ and $J=4(d+2)\log H$. `P.M07083 11–30, 51–52` and `P.M07083 131–144` use coordinate log sizes divided by $J$ as weights. The two pairs of polynomials used in the argument evaluate to $(y,1)$ and $(x,y)$ (`P.M10391 36–42`). Coprimality is needed within each pair.
2. **Select a prime.** The auxiliary construction supplies a nonzero integer $D$ depending on the form. `P.M07083 168–182` applies the selection rule with excluded integer $xyD$. The rule in `P.M56484 90–101` gives a prime $p>k$ avoiding that integer. Every polynomial in the specified `null` space evaluates to zero at the Witt-coordinate point obtained from $z$. The quantifier over polynomials comes **after** the choice of $p$.
3. **Contradict vanishing.** The other input, `w428036` in `P.M10391 48–62`, supplies a polynomial in that very space with nonzero evaluation for any such prime once its weight inequalities hold. `P.M07083 232–247` verifies the remaining coordinate bounds and applies the universal vanishing result to this witness. `P.M02176 37–46` assembles the parameter, positive-input and change-of-variables lemmas. The construction of the nonvanishing witness is a substantial input here.

### Why the minimum becomes a maximum

Sign changes and a possible interchange of coordinates give a form $G$ and $0\le u\le v=M$ with $G(u,v)=F(x,y)$ (`P.M11173 34–60`). Choose $1\le j\le d+1$ with $G(-j,1)\ne0$. For the new form and point,

$$
G'(A,B)=G(B-jA,A),\qquad (A,B)=(v,u+jv),
$$

we have $G'(1,0)\ne0$, $G'(A,B)=F(x,y)$ and $v\le u+jv\le(d+2)v$. The minimum of these two positive inputs is exactly the original maximum. The determinant is $-1$, and $L(G')\le(d+2)^d L(F)$. `P.M11173 85–149` absorbs this cost by replacing a threshold coefficient $C$ with $(C+1)(d+2)^2$.

## Accounting for the exponent

For $d\ge3$ the key choices are

$$
N=12(\ell(d)+1)T^2+2,\qquad
\kappa=2+\frac{5}{6T},\qquad
\beta=\frac1{12T}.
$$

`P.M10391 24–28` uses the integer parameter $12n+11$ so that its successor is $12T$. The admissibility test in `P.M21204 33` requires $d[4(\kappa-1)]^N\le\kappa^{2N}$. To see why $N$ works, set $s=((\kappa-2)/\kappa)^2$. Then $4(\kappa-1)/\kappa^2=1-s$, and $12T^2s\ge1$. Each block of $12T^2$ powers costs at most $e^{-1}\le1/2$, so $\ell(d)+1$ blocks suffice (`P.M16800 246–316`).

For $|\alpha-x/y|\le1$, `P.M13979 9–14` bounds $|F(x,y)|$ from above by $y^d B|\alpha-x/y|$ with $B=dL(L+1)^d$. Combining with the lower bound and $M\ge y$ gives

$$
|\alpha-x/y|>\frac{y^{-2-11/(12T)}}{B}.
$$

Here $d-\kappa-\beta\ge0$ matters when replacing $M$ by $y$ (`P.M16800 160–187` and `P.M16800 201–243`). The remaining $1/(12T)$ in the public exponent absorbs $B$.

**Unreduced fractions require a separate check.** Reducing to $x'/y'$ can leave $y'$ below the required threshold. `P.M16800 100–130` applies the stronger bound when $d\ge3$ and $y'$ is large enough, using $\log B\le(\log y)/(12T)$. Otherwise the nonzero integer $F(x',y')$ has absolute value at least one, giving $|\alpha-x'/y'|\ge 1/(B(y')^d)$ (`P.M13979 44–72`). `P.M16800 131–158` handles small $y'$ and the entire quadratic case with this estimate.

Finally set $P=\ell(dT)+2$. `P.M00090 25–27` and `P.M00090 75–76` control the auxiliary parameter by $2^{45PN}$ and the selection bound by $2^{2^{51}P^2N^3}$. Since $N\le12PT^2$, we have $P^2N^3\le1728P^5T^6$. `P.M00090 110–142` includes the remaining factors in the stated multiplier. This accounts for the sixth and fifth powers without claiming they are optimal.

## A shared theorem to inspect

`P.M00090 101–107` and the [subspace argument](EffectiveSubspace.md) in `P.M21481 40–62` both invoke `w873140.w794403`. It appears in `P.M51623 32–33` beside the rational abc results. Its proof uses an auxiliary estimate and a family of lifts directly. The [reading edition of the uniform selection step](../Integration/UniformSelection.lean#L44-L51) spells out those inputs. This separates a shared mathematical dependency from the mere fact that several theorems occupy one module.

For the contradiction, use part 10 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-11 P.M07083 | cat -n | sed -n '168,247p'
```
