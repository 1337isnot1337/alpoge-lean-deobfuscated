# Skolem positivity and the sign of a residue class

The word *positive* here means **nonnegative**. Global positivity asks whether every term is at least zero. Ultimate positivity asks whether all sufficiently late terms are at least zero.
For example, $u_m=2^m-2$ has initial terms $-1,0$ and satisfies $u_{m+2}=-2u_m+3u_{m+1}$.
It passes only the ultimate test.

The [entry point](../EntryPoints/project-03/SkolemPositivity.lean#L113-L124) combines ten results from the Alpöge–Anonymous–Claude archive `project-03`.
Write **P** for `Statements.SkolemPositivity`. The quantifiers in **P** 145–173 and 185–211 matter.

* The theorem gives computable Boolean functions for both questions on specified families.
* Some families require a **promise** about every nonempty class form. Correctness is conditional on this promise. The statement does not require the algorithm to recognize whether the promise holds.
* For order at most five, the usual list conditions suffice. For simple lists, there is no restriction on order.

This guide traces the source, including where it calls arithmetic estimates. It does not independently verify those estimates or execute the decision procedures.

## What is a class form?

The coefficient list $a$ is in increasing order of powers in the recurrence
$u_{m+k}=\sum_{i<k} a_i u_{m+i}$. In the example above use `[-2, 3]`.
The characteristic polynomial is $X^k-\sum_{i<k}a_i X^i$ (**P** 16–22).
The list predicate `IsRecList` requires equal lengths and a nonzero constant term. `IsSimpleList` also requires separability (**P** 49–55 and 75–76).
The [zero detection entry point](../EntryPoints/project-03/SkolemProblem.lean#L50-L75) also includes a different recurrence convention. Its `recSeqList` reverses the coefficient order (`Statements.SkolemProblem 20–31`).

Fix an order $k$ and an absolute bound $H$ on coefficients and the first $k$ terms.
The sequence predicate `IsRecurrence` requires the recurrence and the nonzero constant term, allowing repeated roots.
Set $F=k!$ and $L=((2F)^{F+1})!$ (**P** 22 and 34–37).
For each $0\le r<L$, a class form is an identity

$$
u_{Lm+r}=\sum_{i=1}^s Q_i(m)\beta_i^m\quad(m\ge0)
$$

with distinct nonzero complex bases and nonzero complex polynomials (**P** 67–73).
An empty sum represents an identically zero subsequence. `ClassesSatisfy` quantifies over **every** representation in every residue class, imposing its condition only for $s>0$ (**P** 111–114).

For instance $u_m=1+(-1)^m$ satisfies $u_{m+2}=u_m$. Since $L$ is even, each even residue class has a single base $1$ and coefficient $2$. Each odd class has the empty form.
A strict sign comparison against the dominant sum could never hold on these odd classes.

## Existence versus every representation

**P** 116–123 promises existence for each residue and the bound $\sum_i(\deg Q_i+1)\le k$ for every class form.
Two different arguments make these quantifiers compatible.

1. `P.M35734 96–141` substitutes $Lm+r$ into the root expansion and groups equal $L$th powers. Each resulting degree plus one is bounded by the sum of root multiplicities in that group.
   `P.M35734 142–199` gives a representation closed under complex conjugation, where the ratio of two distinct bases is never a root of unity. See `P.M16422 13–17` for the full type.
2. `P.M97048 10–13` supplies linear independence in the form of `P.M16422 9–11`. If an exponential polynomial with distinct nonzero bases vanishes at every nonnegative integer, every coefficient polynomial vanishes.
   `P.M15990 49–74` subtracts two representations over the union of their bases, assigning a zero coefficient to any absent base. A nonzero coefficient in one form must occur identically in the other.
   `P.M15990 76–93` transfers the count, non-torsion and conjugation properties to the given form.

Thus the proof may switch to a representation with controlled arithmetic data without changing the dominant part.

## The sign estimate

For $s>0$, let $\rho=\max_i|\beta_i|$, $I=\{i:|\beta_i|=\rho\}$ and $d=\max_{i\in I}\deg Q_i$.
The two variables in the dominant part are independent. The definition in **P** 78–94 gives

$$
D(x,m)=\Re\sum_{i\in I}Q_i(x)\beta_i^m,\qquad
E(m)=\Re\sum_{i\in I}[X^d]Q_i\,\beta_i^m.
$$

The effective sign threshold (**P** 125–131) is a computable $N(k,H)$ such that for all residues and all nonempty forms,

$$
m\ge N(k,H)\quad\Longrightarrow\quad u_{Lm+r}D(m,m)>0.
$$

The threshold is on the class index $m$. Both factors must be nonzero and have the same sign. The estimate leaves open how frequently $D(m,m)$ is negative.

The source proves this by comparison of two sums.

1. `P.M59894 279–280` supplies the representation in `P.M16422 19–29`. It uses a number field of degree at most $k!$, an embedding $\sigma$, a lift of complex conjugation and a common nonzero denominator $\Delta$. Bounds on the algebraic integers are computable in $k,H$.
2. `P.M05302 14–35` transfers the form and bounds its number of terms and degrees. `P.M05302 51–67` splits the numerator into dominant terms $T$ and remaining terms $T'$.
3. The difficult inequality is $\lVert T'\rVert<\lVert T\rVert$ (`P.M05402 87–99`). The upper estimate for $T'$ uses the gap in moduli. With $B$ the arithmetic bound, $X=(k+1)(B+1)(m+1)^k$ and a positive $G$ depending on $k,B$, it gives $kX\exp(-m/G)\rho^m$ as an upper bound (`P.M05402 106–171`).
   Multiple dominant terms can cancel. `P.M05402 198–231` uses the lower estimate for exponential sums at an infinite place from `P.M44426 102–112`. A single dominant term is handled separately in `P.M05402 258–280`.
4. Conjugation makes $T/\sigma(\Delta)$ real. The absolute value of the real part of the scaled remainder is strictly smaller than that of the scaled dominant term. `P.M05302 75–116` now proves the product inequality and supplies a computable cutoff.

See the line-anchored passage translation below for the comparison theorem `w030389` read in full, including the upper estimate for $T'$.

### Line-anchored passage translation: the comparison theorem

<!-- passage-translation:start -->
The difficult inequality of step 3 is a single theorem, `w030389` at
`P.M05402:87–283` (project-03, 283 lines in total). This passage reads its
statement and the upper-estimate half of its proof in full. The two
lower-estimate cases that finish the proof are already traced in one sentence
each in step 3 above and are disclosed as black boxes at the end. Every
citation `P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module
in project-03, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-03 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed
counterparts live in the reading edition and are cited as `Edition/...lean:a–b`.

### Identifier dictionary

| Symbol | Source anchor | Exact Lean signature (excerpt) | Mathematical meaning |
| --- | --- | --- | --- |
| `w030389` | `P.M05402:87–99` | `theorem w030389 {A C} (hA : w283715 A) (hC : w937905 C) {K} [NumberField K] (σ : K →+* ℂ) (τ : K →+* K) (hστ) {k B n} (α : Fin n → K) (P : Fin n → K[X]) ... (m : ℕ) (hm : w905259 A C k B ≤ m) : ‖∑ i ∈ filter (¬‖σ (α i)‖ = R), σ (P i).eval m * σ (α i) ^ m‖ < ‖∑ i ∈ filter (‖σ (α i)‖ = R), ...‖` | the comparison: the non-dominant sum is strictly below the dominant sum in norm: reading name `dominant_sum_beats_rest` |
| `w896591` | `P.M05402:11–35` | `theorem w896591 (P : K[X]) (deg ≤ k) (coeffs house ≤ B+1) (m) : w091271 ((k+1) * ((B:ℝ)+1) * ((m:ℝ)+1)^k) (P.eval m)` | polynomial values inherit a house bound `X`: reading name `houseBound_eval_nat` |
| `w479892` | `P.M05402:35–45` | `theorem w479892 (σ) (1 ≤ X) (w091271 X x) (x ≠ 0) : (X ^ finrank ℚ K)⁻¹ ≤ ‖σ x‖` | a nonzero algebraic integer with house bound `X` is not too small at `σ`: reading name `norm_lower_of_houseBound` |
| `w840557` | `P.M05402:46–78` | `theorem w840557 (0 < G) (4 * G * (K₀ * c * (4 * G) ^ E * E!) + 1 ≤ m) : (K₀:ℝ) * c * ((m:ℝ)+1) ^ E < Real.exp (m / (2 * G))` | polynomial growth is eventually below `exp(m/(2G))`: reading name `poly_lt_exp_of_large` |
| `w091271` | `P.M05402:15, 41` | `w091271 X x` split as `.1` (integrality) and `.2 σ` (bound at every embedding) in the proof | the house bound predicate on an element: reading name `houseBound` in `houseBound_eval_nat` |

### The statement (`P.M05402:87–99`)

Fix a number field `K` with an embedding `σ : K → ℂ` and an involution-like
lift `τ : K → K` intertwining `σ` with complex conjugation
(`hστ : ∀ x, σ (τ x) = conj (σ x)`). The data are `n` bases `α i` and `n`
polynomials `P i`, with `n ≤ k`, `finrank ℚ K ≤ k!`, degrees at most `k`, all
`α i` and all coefficients `P i` integral with house bound `B + 1`. Fix a real
radius `R` attained by some `‖σ (α i₀)‖` and bounding all of them. For every
`m` above the explicit threshold `w905259 A C k B` (built from the two
parameter functions `A, C` satisfying `w283715 A` and `w937905 C`), the sum
over the non-dominant indices (`‖σ (α i)‖ ≠ R`) is strictly smaller in norm
than the sum over the dominant indices (`‖σ (α i)‖ = R`). In the guide's
notation the first sum is `T'` and the second is `T`. The threshold is on the
class index `m`, exactly as the guide states. Both sums carry the same
polynomial factor `σ (P i).eval (m : K)`, which is why one house bound `X`
controls every term of both.

### The upper estimate (`P.M05402:100–190`)

Set `G := w500623 k B` (positive by `w314208`, `P.M05402:83–85`) and
`X := (k + 1) * ((B : ℝ) + 1) * ((m : ℝ) + 1) ^ k`. Four steps produce the
bound `k * X * exp(-m/G) * R^m` for the non-dominant sum.

1. **Polynomial factors.** By `w896591` (`P.M05402:11–35`, triangle inequality
   over the `k + 1` coefficients), every `w091271 X ((P i).eval m)` holds, recorded
   as `w598021` at `P.M05402:118–119`. The evaluations are also nonzero
   (`w022361`, `P.M05402:121–128`), from the root-separation input `w708533`
   and `m ≥ B + 4`, which follows from `hm` since `w905259` unfolds to at
   least `B + 4` (`P.M05402:120`).
2. **The modulus gap.** For a non-dominant index `i`, `w900165`
   (`P.M05402:131–144`) compares `‖σ (α i)‖` with `‖σ (α i₀)‖ = R` for two
   distinct bases related by `τ`. The comparison uses the heights bound
   `w321066 (α i) ≤ B + 1` (`w774704`, from `w275519` and `log x ≤ x − 1`) and
   the fact that distinct dominant moduli differ by a factor at most
   `1 − 1/G`, where `G` majorizes `w230892 (finrank ℚ K) (B + 1)` by
   `w352993` (`P.M05402:78–81`) using `finrank ≤ k!`. Hence
   `‖σ (α i)‖ ≤ (1 − 1/G) * R` (`w427851`). Each non-dominant term is then at
   most `X * ((1 − 1/G) * R)^m` (`w220495`). Note the gap is multiplicative in
   `R` and independent of `m`. That is the whole content of the phrase "uses
   the gap in moduli" in the guide.
3. **From gap to exponential decay.** `(1 − 1/G)^m ≤ exp(-m/G)`
   (`w658319`, `P.M05402:146–152`), by `1 − x ≤ exp(-x)` raised to the `m`th
   power. Summing at most `k` terms (`n ≤ k`, `w220781`,
   `P.M05402:153–171`) gives the guide's bound `k * X * exp(-m/G) * R^m` for
   `‖T'‖`.
4. **Absorbing the polynomial factor.** The threshold hypothesis is spent
   once, to show `k * X^(k! + 1) < exp(m / (2*G))` (`w036682`,
   `P.M05402:172–190`, `w840557` applied with `E := k * (k! + 1)`). Multiplying by
   `exp(-m/G)` leaves `k * X * exp(-m/G) * R^m < exp(-m/(2*G)) * R^m`-scale
   room for the lower estimate on `T` to beat. The factor `2` in `m / (2*G)`
   is exactly this split: half the decay absorbs the polynomial growth, half
   remains as the margin the dominant sum must exceed.

### Un-inspected upstream dependencies (explicit disclosure)

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The gap comparison `w900165`, the modulus-of-difference estimates
  `w275519` and `w777965`, and the root separation `w708533`, used at
  `P.M05402:121–144`.
- The threshold unfoldings `w905259` and `w204996`, used at `P.M05402:120` and
  in `w036682`.
- The two lower-estimate cases finishing the proof: several dominant terms
  (`P.M05402:198–231`, via the exponential-sum lower estimate `P.M44426
  102–112` as traced in step 3 of the guide body) and one dominant term
  (`P.M05402:258–280`, via `w479892`). Only their inputs are identified here.
- The definitions `w091271` (house bound), `w230892` and `w500623` (gap
  quantities, `P.M05402:78–85`), `w283715`, `w937905`, `w792472`. Used at their
  types only.
<!-- passage-translation:end -->

## Why counts five, six and seven differ

The **dominant count** is $c=\sum_{i\in I}(\deg Q_i+1)$. A repeated root can contribute more than one.
The class predicates in **P** 96–109 use the following tests.

* **Stable** means there is a real $X$ such that $D(x,m)\ge0$ for every real $x\ge X$ and every natural $m$.
* **Oscillating** means $E(m)<0$ for at least one natural $m$.
* **Tame** means stable, oscillating, $c\le5$, $c=7$, or $c=6$ with the critical form below excluded.

Suppose a nonempty class is neither stable nor oscillating.
Two results in `P.M16422 40–51`, supplied at `P.M12567 256–260` and `P.M96673 150–153`, give a dominant base $+\rho$ of degree $d$, a different dominant base of the same degree, and $d\ge1$.
The base $-\rho$ is impossible because its ratio to $+\rho$ is torsion. Every other dominant base therefore belongs to a nonreal conjugate pair of equal degrees.

`P.M56468 17–43` and `P.M56468 45–97` count the contribution of $+\rho$ and at least one conjugate pair.
They obtain

$$
c\ge3(d+1),\qquad c-(d+1)\ \text{is even}.
$$

Hence $c\ge6$. If $c=7$, the inequality forces $d=1$, but then $7-2=5$ would have to be even.
This proves the exclusion in `P.M75304 87–91`. It explains the clause for **count seven**. An order-seven recurrence could still have count six.

### The count-six exception

At $c=6$ the remaining case has exactly three dominant terms, each of degree one.
The public predicate `IsCriticalClass 7` requires unit complex numbers $\ell,z$ and real $A,B,C$ with $A>0$ and $0<|B|<7A$ such that for all $x,m$,

$$
D(x,m)=\rho^m\left((Ax+C)(1-\Re(\ell^m/z))+B\Im(\ell^m/z)\right).
$$

The count-six case outside this critical form is treated in `P.M38139 10–24` and `P.M51448 308–334`.
When neither of the first two tests holds, the source gives a related expression with an extra constant $g_0$ inside the parentheses.
Either $g_0$ is bounded away from zero on the negative side, or $g_0=0$ and $7A\le |B|$.
Bounds on how closely powers of $\ell$ approach $1$ and $z$ enter here too.
`P.M43685 177–198` gives a bounded search for a negative value starting beyond any prescribed $M$, using the phase $2\pi(m\xi-t-\eta)$.
`P.M38139 80–102` takes the start beyond the sign threshold and transfers negativity to the recurrence.

## The actual finite tests

For a qualifying nonempty class, **P** 133–143 gives computable $K=K(k,H)$ and $K'=K'(k,H)$ with one of two outcomes.

* Every class term from $K$ onward is nonnegative.
* There is a negative class term with $K\le m\le K'$, and there are negative class terms arbitrarily far out.

`P.M75304 76–85` specifies a cutoff for stable classes and a stronger bounded waiting time for oscillating classes, supplied in `P.M74638 115–134` and `P.M53760 290–306`.
`P.M48845 8–40` combines these with the count-six argument. `P.M48845 42–60` handles the empty form directly.
The negative witness in the bounded interval makes a finite decision possible. The arbitrarily late witnesses justify rejecting ultimate positivity.

Set $H$ to the maximum absolute value in both input lists, defaulting to zero (`P.M43655 14`).
The code checks nonnegativity on these **inclusive intervals of original indices**.

| Question | First index | Last index |
| --- | --- | --- |
| Global positivity | $0$ | $L\max(K,K'+1)$ |
| Ultimate positivity | $LK$ | $L(K'+1)$ |

`P.M34347 138–156` formalizes the inclusive test and its computability.
`P.M48845 62–114` uses division with remainder for the global test.
Every class witness in $[K,K']$ lands between $LK$ and $L(K'+1)-1$.
The ultimate test covers these witnesses, and the global test also includes the whole prefix before $LK$.
`P.M48845 115–147` proves that passing the ultimate test gives nonnegativity from $LK$ and that any eventual lower bound rules out the arbitrarily late negative witnesses.

## Removing the class promise

For $k\le5$, the dominant count is at most the full count, hence at most five. `P.M44675 55–66` applies the tame procedures directly.
When $d=0$, $D(x,m)=E(m)$ independently of $x$. Either a negative value exists or the class is stable with $X=0$ (`P.M44675 13–32`).

For simple lists the root expansion has constant coefficients. After taking $L$th powers, distinct roots may merge, but a sum of constants is still constant.
`P.M30657 13–64` uses uniqueness to show that **every** polynomial in any class form has degree zero.
`P.M30657 66–92` applies both dominant-degree-zero decision procedures.
`Statements.SkolemPositivityProved 55–76` also identifies the simple global result with the proposition used in the companion Skolem theorem. This identification concerns the correctness specification, without asserting that the Boolean functions coincide.

To trace the assembly start at `P.M40932 11–31` and `P.M19548 11–18`.
To inspect the finite tests, use the [inventory reader](../CONTRIBUTING.md#trace-the-mathematics) with the indicated archive present.

```sh
python3 scripts/inventory.py --copies project-03 P.M48845
python3 scripts/inventory.py --read . project-03 P.M48845 | cat -n | sed -n '62,147p'
```
