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

See the line-anchored passage translation below for the definitions and the splitting proof read in full.

## Line-anchored passage translation: the capped sum and its split

<!-- passage-translation:start -->
The estimate above is built from three real-valued sums defined at
`P.M65598:10–16` (project-03), a splitting lemma proved at `P.M96789:8–23`,
and two predicates that package the estimate before and after the split
(`P.M65598:20–37`). The capped estimate itself is the hypothesis `w966372`
transported at `P.M96789:25–27`. This passage reads the definitions, the
split, and the transport in full. Every citation `P.Mxxxxx:a–b` refers to
lines `a–b` of the original obfuscated module in project-03, recoverable
byte-for-byte (SHA-256 checked against the source inventory) with
`python3 scripts/edition.py --restore project-03 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w372658` | `P.M65598:10–11` | `def w372658 (r : ℕ) (m : ℤ) : ℝ := ∑ l ∈ m.natAbs.primeFactors, ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l` | the capped prime-factor sum at cap `r` |
| `w832505` | `P.M65598:13–14` | `def w832505 (S : Finset ℕ) (m : ℤ) : ℝ := ∑ l ∈ m.natAbs.primeFactors \ S, (m.natAbs.factorization l : ℝ) * Real.log l` | the guide's `V_S(m)`, primes outside `S` with full multiplicity |
| `w990363` | `P.M65598:16` | `def w990363 (S : Finset ℕ) : ℝ := ∑ l ∈ S, Real.log l` | the guide's `σ`, sum of `log p` over `S` |
| `w285561` | `P.M65598:20–22` | `def w285561 (n d) (κ β C) (F) : Prop := ∀ x y, IsCoprime x y → F(x,y) ≠ 0 → C * (1 + log (coeffNorm F)) ≤ log H → (d − κ − 2β) * log H < w372658 (n−1) (F(x,y))` | the capped estimate predicate, before the split |
| `w235207` | `P.M65598:34–37` | same shape, conclusion `(d − κ − 2β) * log H < w832505 S (F(x,y)) + ((n−1 : ℕ) : ℝ) * w990363 S` | the split estimate predicate, after the split |
| `w767777` | `P.M96789:8–23` | `theorem w767777 (r) (S) (m) : w372658 r m ≤ w832505 S m + (r : ℝ) * w990363 S` | the splitting inequality |

### The split (`P.M96789:8–23`)

`w767777` is proved by splitting the prime-factor sum at membership in `S`
(lines 11–12, `Finset.sum_filter_add_sum_filter_not` and
`Finset.sdiff_eq_filter`). The part outside `S` is bounded termwise by
`min_le_right` (line 23): the capped multiplicity `min r (factorization l)`
is at most the full multiplicity, so that part is at most `w832505 S m`. The
part inside `S` is bounded by `min_le_left` (lines 14–18): each capped
multiplicity is at most the cap `r`, giving at most
`∑ l ∈ primeFactors ∩ S, r * log l`, and enlarging the index set to all of
`S` (nonnegative terms, lines 19–21) gives `r * w990363 S`. Together:
`w372658 r m ≤ w832505 S m + r * σ`. This is exactly the guide's sentence:
primes in `S` contribute at most `(n−1)σ` at cap `r = n−1`, primes outside
contribute at most `V_S(m)`.

### The transport (`P.M96789:25–27`)

`w755930` converts the package form of the capped estimate `w966372` into the
split form `w213947`/`w235207` shape: it intros the admissibility data, calls
the capped estimate to get the inequality with `w372658 (n−1) (F(x,y))` on
the right, and composes with `w767777` via `.trans_le`. The coefficient norm
`w859874 F` and height `w696871 x y = max |x| |y|` (the guide's `H`) are the
same in both predicates (`P.M21204:15–18` defines `w696871`). Note the
predicate `w235207` requires every element of `S` to be prime (line 35),
which the split itself does not need. That requirement is consumed by the
later Ridout implication at `P.M29870:106–107`, outside this passage.

### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The capped estimate package stated as `w966372` at `P.M96789:25`, including
  its admissibility structure `w449064` and the case split in `w680457`
  (`P.M65598:18`).
- The binary-form evaluation `w206100 F x y` and coefficient norm `w859874 F`.
  Used at their types only.
- The hypothesis `w000119 d F` (homogeneous of degree `d`, squarefree over
  `ℚ`, at `P.M21204:16–17`). Used at its type only.
<!-- passage-translation:end -->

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
See `P.M61493 19–23` and `P.M95698 30–84`. Apply this with $m=F(x,y)$.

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
The [parameter definitions](../Edition/P/Roth/B/BinaryFormGrowthBoundFramework.lean#L31-L33) (`P.M10391 25–27`)
give $n$ and the step $12t+11$ that yields $\beta$. The
[application](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L192-L210)
(`P.M29870 187–205`) checks the cutoff and uses the estimate with left side $(d-5\varepsilon/6)H$.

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

## Why the dimension grows quadratically in $t+1$

The [first alternative](../Edition/P/Roth/P/ParametrizedAdmissibilityBounds.lean#L16)
for admissibility requires $\kappa\ge2$ and
[$D(4(\kappa-1))^n\le\kappa^{2n}$](../Edition/P/Roth/A/AdmissibleKappaFormBoundsCopy.lean#L40).
Dividing by $\kappa^{2n}$ gives $Dq^n\le1$, where
$q=4(\kappa-1)/\kappa^2$. How many factors of $q$ suffice to halve the product?

In `P.M29870 27–104`, write $T=t+1$. With $\kappa=2+2/(3T)$, the
[choice of $M=3T(3T+2)$](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L32-L60)
gives $q(1+1/M)=1$. Since $T\ge1$, we have $M\le15T^2$.
[Bernoulli’s inequality](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L61-L84)
gives

$$
(1+1/M)^{4T^2}\ge1+4T^2/M\ge19/15.
$$

Cubing gives at least $2$, so $q^{12T^2}\le1/2$.
Now $r=\lfloor\log_2 D\rfloor+1$ such blocks suffice because $D<2^r$.
The [last step](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L85-L109)
uses $0\le q\le1$ to discard the extra two powers in $n=12T^2r+2$.
They [ensure $n\ge2$](../Edition/P/Roth/T/TruncatedBoundToRidout.lean#L204-L209)
when the proof applies the estimate to $XYF$.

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
