# Effective Ridout and the two extra factors of a binary form

Suppose $x/y$ approximates a real algebraic number. What if much of $x$ or $y$
is made up of powers of a few primes? The Ridout bound measures this by
multiplying the real approximation error by a product of local norms. The key
to seeing that product in the proof is to follow **three** integer factors
through one prime-factor count.

## The precise inequality

Take natural $d\ge2$ and $t\ge0$, and put $\varepsilon=1/(t+1)$. Let
$f\in\mathbb Z[X]$ have degree $d$, be irreducible over $\mathbb Q$, and have
a real root $\alpha$. Take any finite set of primes $S$, any nonzero integer
$x$ of either sign, and any positive integer $y$ coprime to $x$. Write

$$
L=\sum_i |f_i|,\qquad \sigma=\sum_{p\in S}\log p,\qquad
P_S=\prod_{p\in S}|x|_p |y|_p.
$$

Use natural logarithms and the normalization $|p|_p=1/p$.
The explicit constant in `Statements.EffectiveRidout 44–51` is easiest to
read by breaking up the right-associated powers.

$$
b=(2d+4)^{24(t+1)^2+2},\qquad z=(d+t+2)^b,\qquad C=2^{(z+2)^{16000}}.
$$

Then `Statements.EffectiveRidout 16` and `Statements.EffectiveRidout 28–36` give

$$
\log y\ge C(1+\log L+\sigma)
\quad\Longrightarrow\quad
y^{-2-\varepsilon}<|\alpha-x/y|P_S.
$$

The cutoff is inclusive and the conclusion strict. Adding a prime dividing
$x$ or $y$ makes the conclusion stronger and increases the required cutoff.
For $x=-12$, $y=25$, $S=\{2,5\}$ we have $P_S=1/(4\cdot25)=1/100$ and
$\sigma=\log10$. This illustrates the weighting only. Such a small denominator
does not meet the cutoff. With $S=\varnothing$ the product is one. Compare
[Effective Roth](EffectiveRoth.md), which has a different threshold and allows
unreduced fractions.

## The imported estimate

The [adapter](../EntryPoints/project-03/EffectiveRidout.lean#L20-L33) follows
`Statements.EffectiveRidoutProved 4–17`. It identifies five definitions by
`rfl` and uses `w079463` directly. In `P.M59793 81–82` the projection
`.2.2.2.1` selects the fourth component of `P.M86714 22–26`.
`P.M41319 155–165` constructs that component by feeding a binary-form
estimate with primes removed to the Ridout implication. The actual implication
is `P.M29870 106–107`, supplied with two lemmas at `P.M29870 269`.

For a nonzero integer $m$, let $V_S(m)=\sum_{p\notin S}v_p(m)\log p$.
The original estimate counts each prime with multiplicity capped at $n-1$.
Split that sum into primes in $S$ and those outside. The former contribute
at most $(n-1)\sigma$, the latter at most $V_S(m)$
(`P.M65598 10–16` and `P.M96789 8–27`).

Write $H=\log\max(|x|,y)$. For an integral homogeneous binary form $G$
of degree $D$ squarefree over $\mathbb Q$, the resulting estimate has the form

$$
(D-\kappa-2\beta)H<V_S(G(x,y))+(n-1)\sigma.
$$

It requires coprimality, $G(x,y)\ne0$, admissible parameters and a lower
bound on $H$ depending on the coefficient norm. See `P.M21204 15–18`,
`P.M65598 20–22` and `P.M65598 34–37`. The capped estimate itself is
a substantive input to this reduction.

## Why the degree increases by two

Set $F(X,Y)=\sum_i f_i X^iY^{d-i}$ and $G(X,Y)=XYF(X,Y)$
(`P.M56035 10–11` and `P.M61493 11–17`). The nonzero leading and constant
coefficients keep $Y$ and $X$ from already dividing $F$ (`P.M47374 52–96`).
The resulting form has degree $D=d+2$, remains squarefree over $\mathbb Q$,
and has the same coefficient norm $L$. Also $F(x,y)=y^df(x/y)\ne0$ by
irreducibility and $d\ge2$ (`P.M29870 106–125`).

Removing the primes of $S$ from the product $mxy$ gives

$$
V_S(mxy)\le \log|m|+\log|x|+\log y+\log P_S,
\qquad P_S\ge1/(|x|y).
$$

The first inequality retains all prime factors of $m$ as an upper bound.
The factors of $x,y$ over $S$ cancel via $\log P_S$.
See `P.M61493 19–23` and `P.M95698 30–53`. Apply this with $m=F(x,y)$.

## Recovering the exponent

For $e=|\alpha-x/y|\le1$, the root bound $|\alpha|\le L$ gives
$|x/y|\le L+1$. A polynomial difference estimate then yields

$$
\log|F(x,y)|\le d\log y+K+\log e,\qquad
K=\log d+\log L+d\log(L+1).
$$

The proof establishes $e>0$ before taking logs (`P.M29870 174–185` and
`P.M29870 207–226`). Set
$n=12(\lfloor\log_2 D\rfloor+1)(t+1)^2+2$,
$\kappa=2+2\varepsilon/3$ and $\beta=\varepsilon/12$.
`P.M10391 25–27` gives the parameters. `P.M29870 27–34` starts the
admissibility argument and `P.M29870 187–206` checks the cutoff and applies
the estimate. Its left side is now $(d-5\varepsilon/6)H$.

The cutoff also pays for $K+(n-1)\sigma\le\varepsilon\log y/6$
(`P.M29870 227–246`). To see the cancellation, first use $\log|x|\le H$.

$$
(d-1-5\varepsilon/6)H
< (d+1+\varepsilon/6)\log y+\log(eP_S).
$$

Since $d-1-5\varepsilon/6\ge0$ and $H\ge\log y$, this gives precisely
$(-2-\varepsilon)\log y<\log(eP_S)$ (`P.M29870 20–25`).

For $e>1$, split at $|x|=2Ly$. Below that size use $P_S\ge1/(|x|y)$
directly. Above it, $e\ge |x|/(2y)$ by the root bound. Both give
$eP_S\ge1/(2Ly^2)$, sufficient because $\log(2L)<\varepsilon\log y$
(`P.M29870 161–173` and `P.M29870 247–266`).

## Where the explicit constant enters

The working cutoff is defined in `P.M77217 14–17`. `P.M59793 39–49`
bounds $2^{2(n-1)}$ by $b$, and `P.M59793 58–79` compares the full
working cutoff with $C$. The final step uses monotonicity in the threshold
since $1+\log L+\sigma$ is nonnegative (`P.M59793 8–20`).

References give inclusive lines in the Alpöge–Anonymous–Claude archive
`project-03`. With the sources available, use the
[inventory reader](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-03 P.M29870
python3 scripts/inventory.py --read . project-03 P.M29870 | cat -n | sed -n '185,246p'
```

This walkthrough traces the source without rebuilding Lean or independently
checking the imported binary-form theorem.
