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

### Why the smaller terms cannot change the sign

<!-- passage-translation:start -->
[The comparison theorem](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L93-L105)
is `w030389` in project 03, `P.M05402:87–99`. Write $R=\rho$ for the
largest modulus of a base under the embedding $\sigma$. The index set
$I=\{i:\lvert\sigma(\alpha_i)\rvert=R\}$ is nonempty. The theorem compares
the norms of **two sums**. Bounding each term separately will work for
the smaller terms $T'$, but several terms in $T$ might cancel.

The statement takes two estimates as inputs (`hA` and `hC`) and a map
$\tau:K\to K$ lifting complex conjugation under $\sigma$. It assumes
$n\le k$, $[K:\mathbb Q]\le k!$, [nondegenerate bases](../Edition/P/Roth/U/UniformDiophantineBoundStatements.lean#L95-L96)
and nonzero polynomials $P_i$ of degree at most $k$. In particular, each
$\alpha_i$ is nonzero and no positive power of a ratio of distinct indices
is one. The bases and coefficients are algebraic integers of house at most
$B+1$, meaning that every complex embedding obeys that bound. The conclusion
holds for every natural $m$ **at least** the threshold `w905259 A C k B`.

#### One upper bound for the remainder

1. **Bound the evaluations.** Each $P_i(m)$ has at most $k+1$ summands.
   The [evaluation lemma](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L17-L39)
   (`w896591`, lines 11–33 of the original) bounds its house by the same
   $X=(k+1)(B+1)(m+1)^k$ for every $i$. Lines 114–123 apply it and use
   $m\ge B+4$ with the integer-root bound `w708533` to rule out $P_i(m)=0$.
2. **Measure the gap.** Fix $i_0\in I$. For $i\notin I$, compare $\alpha_i$
   with $\alpha_{i_0}$ using the conjugation lift and `w900165` (lines 124–148).
   With $G$ the positive integer `w500623 k B`, the result is
   $\lvert\sigma(\alpha_i)\rvert\le(1-1/G)R$. The lift need not send
   one base to the other.
3. **Sum at most $k$ terms.** Lines 149–173 use $(1-1/G)^m\le e^{-m/G}$
   and the triangle inequality. This gives
   $\lVert T'\rVert\le kX e^{-m/G}R^m$.

#### Why the exponent is $k!+1$

The [growth lemma](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L52-L82)
(`w840557`, lines 46–76) shows that an exponential beats the relevant
polynomial beyond an explicit threshold. Lines 174–193 use another part
of the cutoff to obtain

$$
kX^{k!+1}<e^{m/(2G)}.
$$

The [last step](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L200-L287)
splits according to the number of indices in $I$.

- **At least two** (lines 198–257). Restrict to $I$ and apply the
  exponential-sum lower bound `w773307`. This is where the threshold
  on $m$ is used again (line 221). The resulting lower bound for
  $\lVert T\rVert$ is at least $e^{-m/(2G)}R^m$. Since $X\ge1$, the
  displayed growth inequality puts the upper bound for $T'$ strictly below it.
- **Exactly one** (lines 258–281). For the sole index $a$, the
  [norm estimate](../Edition/P/Roth/D/DominantModulusEventualDominance.lean#L41-L50)
  `w479892` gives $\lvert\sigma(P_a(m))\rvert\ge X^{-[K:\mathbb Q]}\ge X^{-k!}$.
  Multiply the upper bound for $T'$ by $X^{k!}$. The extra $X$ already in
  that bound accounts for the $+1$ in the exponent. The product is strictly
  below $e^{-m/(2G)}R^m\le R^m$, so $\lVert T'\rVert<X^{-k!}R^m\le\lVert T\rVert$.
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

### A count-six example where the two indices matter

Can the leading term be nonnegative at every index and the class still
fail the stability test? Take $a=3+4i$ and the integer sequence

$$
u_n=n(5^n-\Re(a^n))+\Im(a^n).
$$

It satisfies the order-six recurrence with characteristic polynomial
$(X-5)^2(X^2-6X+25)^2$. Indeed, each of $5,a,\bar a$ occurs with a
linear polynomial coefficient, so applying the shift minus that base
twice kills its term. In the [source's list order](../Edition/Statements/SkolemPositivity.lean#L16-L20)
the coefficients are `[-15625, 13750, -5775, 1460, -231, 22]` and the
initial terms are `[0, 6, 88, 770, 4272, 13694]`. Thus $H=15625$ suffices.

Use residue zero and take $L$ to be [`skolemPeriod 6`](../Edition/Statements/SkolemPositivity.lean#L34-L37).
Put $\rho=5^L$ and $\ell=(a/5)^L$. The number $a/5$ has infinite order
since its sum with its inverse is $6/5$, which is not an algebraic integer.
Thus the three bases $\rho,\rho\ell,\rho\bar\ell$ remain distinct.
All have modulus $\rho$ and all three coefficients still have degree one,
giving [dominant count](../Edition/Statements/SkolemPositivity.lean#L84-L94) six.
The coefficient polynomials in that order are $Lx$, $(-Lx-i)/2$ and
$(-Lx+i)/2$. Evaluating them at $x$ while retaining the powers at $m$ gives

$$
D(x,m)=\rho^m\big(Lx(1-\Re(\ell^m))+\Im(\ell^m)\big).
$$

* The [oscillation test](../Edition/Statements/SkolemPositivity.lean#L99-L100)
  fails because $E(m)=\rho^m L(1-\Re(\ell^m))\ge0$.
* The [stability test](../Edition/Statements/SkolemPositivity.lean#L96-L97)
  fails too. Fix any large $x$. The powers of $\ell$ are dense on the
  unit circle, so we can find $\ell^m=e^{-i\theta}$ with $0<\theta<\pi$
  as small as needed. Then $D(x,m)<0$ exactly when
  $Lx<\sin\theta/(1-\cos\theta)=\cot(\theta/2)$.
* The [critical form](../Edition/Statements/SkolemPositivity.lean#L102-L114)
  holds with $z=1$, $A=L$, $B=1$, $C=0$. In particular $0<1<7L$.
  This one class therefore violates the tame promise.

The distinction is that the actual term is $u_{Lm}=D(m,m)$. For a
negative term the angle must now satisfy $\cot(\theta/2)>Lm$ at the
very index that produces it. Density alone gives no such rate.
In the source, [`tame_dichotomy_assembly_holds`](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L33-L46)
uses the exclusion of the critical form. The proof passes `hD.2` to both
searches for a negative term (`P.M48845 27–40`).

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

## Three proof chains in detail

The sections above summarise the sign estimate, the finite tests and the removal of the tame promise. This
section unpacks three of those chains step by step. Throughout, **proved** means proved in the cited file
from its stated hypotheses; **imported** means taken as a hypothesis of the cited theorem (its own proof
lies in another module, not traced here).

### 1. Algebraic bounds become a computable sign threshold (`P.M05302`)

The target is `StrictDominantSignAgreement`
([definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L74-L80)): a computable $N(k,H)$ such
that $m\ge N(k,H)$ implies $u_{Lm+r}D(m,m)>0$ for every nonempty class form. The transfer theorem
[`sign_threshold_with_bounds`](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L16-L24) proves this for the
explicit threshold $N(k,H)=\mathtt{combinedGapThreshold}\ A\ C\ k\ (B\,k\,H)$,
where $C$ denotes `auxBound3`. It uses four imported inputs.

* `hA : InfinitePlaceExponentialSumBounds A` and `hC : GeneratorDiscriminantBounds auxBound3` — the
  exponential-sum and discriminant estimates, used only through the comparison $\lVert T'\rVert<\lVert
  T\rVert$ unpacked above;
* `hLift66 : AlgebraicDataBoundWith B`, which says
  ([definition](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L25-L33)) that every bounded
  recurrence has a number field $K$ of degree $\le k!$, an embedding $\sigma:K\to\mathbb C$, a conjugation
  lift $\tau$ with $\sigma(\tau x)=\overline{\sigma x}$, and, in every residue class, data $\alpha_i,P_i,D$
  with $D\ne0$ representing $u_{Lm+r}$ after applying $\sigma$ and scaling by $(\sigma D)^{-1}$, all
  integral of house at most $B(k,H)$;
* `hIndepAux11 : ClassFormCanonical`, which says
  ([definition](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L37-L41)) that **every** class
  form has $\sum_i(\deg Q_i+1)\le k$, nondegenerate bases, and conjugation symmetry.

Fix $k,H,a,u$ bounded data, a residue $r<L$, a nonempty form $\beta,Q$ and $m\ge N(k,H)$. The proof at
[L16–L24](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L16-L24) obtains $(K,\sigma,\tau)$ and the
algebraic form $(\alpha,P,D)$ from `hLift66`, applies canonicity to that algebraic form to get the degree
count, nondegeneracy and conjugation data, and rewrites $D(m,m)$ using representation invariance: two forms
of the same residue have the same dominant part
([proof](../Edition/P/Roth/D/DominantPartRepresentationInvariance.lean#L24-L40), by matching terms via
coefficient uniqueness). Hence it suffices to prove the product inequality for the algebraic form, whose
arithmetic data are controlled.

The bookkeeping that feeds the comparison lemma is
[L26–L50](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L26-L50):

1. **The algebraic form is nonempty.** If $s'=0$ there would be no index matching index $0$ of the original
   nonempty form; matching via uniqueness gives $s'>0$ (L26–L28).
2. **Degrees are preserved and bounded.** Scaling by the nonzero constant $(\sigma D)^{-1}$ preserves
   `natDegree` (L29–L30), so the canonical count $\sum_i(\deg P_i+1)\le k$ transfers (L31); each degree is
   $\le k$ by a single-term estimate (L32–L35); and $s'\le k$ since each summand is at least $1$ (L36–L40).
   Each $P_i\ne0$ (L41).
3. **Nondegeneracy transfers to $K$.** If a ratio $(\alpha_i/\alpha_j)^p=1$ in $K$, applying $\sigma$ gives
   the same relation for $\sigma\alpha_i/\sigma\alpha_j$, contradicting canonicity (L42–L46).
4. **Houses gain one unit of slack.** The bound $B(k,H)$ in $K$ is weakened to $B(k,H)+1$ by monotonicity
   (`linarith`) (L47–L50) — exactly the $B+1$ hypothesis of the comparison lemma.

Now split the $\sigma$-image sum at the maximal modulus
([L51–L64](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L51-L64)). A maximal index exists since $s'>0$
(L55–L58). Let $T$ be the sum over dominant indices of $\sigma(P_i(m))\,\sigma(\alpha_i)^m$ and $T'$ the
rest (L59–L62). Every hypothesis of `dominant_sum_beats_rest` has now been verified — $s'\le k$, $[K:\mathbb
Q]\le k!$, nondegenerate bases, $P_i\ne0$, $\deg P_i\le k$, houses $\le B+1$, a maximal-modulus index, and
all norms $\le\rho$ — so the imported comparison estimate (whose proof is the passage-translated passage
above) yields $\lVert T'\rVert<\lVert T\rVert$ (L63–L64). This is the **only** place in this chain where the
deep exponential-sum lower bound enters.

It remains to convert $\lVert T'\rVert<\lVert T\rVert$ into a statement about real parts. Reconstructing
$u_{Lm+r}$ from the algebraic form gives $u_{Lm+r}=(\sigma D)^{-1}(T+T')$ in $\mathbb C$
([L65–L73](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L65-L73)), and the dominant part of the algebraic
form is exactly $(\sigma D)^{-1}T$ (L74–L80). Conjugation symmetry of the algebraic form implies this
dominant sum is real: pairing each index $i$ with its conjugate partner $c(i)$ is an involution preserving
the maximal modulus set, and evaluations conjugate accordingly
([proof](../Edition/P/Roth/D/DominantPartRepresentationInvariance.lean#L42-L57)); applied here it gives
$\Im((\sigma D)^{-1}T)=0$ ([L81–L84](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L81-L84)).

Therefore, with $R$ the real dominant part, $R=\Re((\sigma D)^{-1}T)$ and $u_{Lm+r}=R+\Re((\sigma
D)^{-1}T')$ ([L85–L93](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L85-L93)). Multiply the norm
inequality by $\lVert(\sigma D)^{-1}\rVert>0$: the rest's real part is at most its norm, while the dominant
part's norm equals the absolute value of its real part because its imaginary part vanishes (L94–L104). Hence
$|\Re((\sigma D)^{-1}T')|<|\Re((\sigma D)^{-1}T)|$. Trichotomy on the dominant real part finishes
([L105–L113](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L105-L113)): if it is negative, the sum
$R+\Re((\sigma D)^{-1}T')$ is still negative; if positive, still positive; zero is impossible since it would
force $|\Re((\sigma D)^{-1}T')|<0$. In both surviving cases the product $u_{Lm+r}D(m,m)$ is positive —
indeed both factors are nonzero with the same sign.

Computability is assembled separately
([L115–L122](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L115-L122)): computable witnesses $A$,
`auxBound3` and $B$ are obtained from `simple_data_computable`, `cube_bound_computable_exists` and
`AlgebraicDataBoundEffective`, and `computable_combined_gap_threshold` (whose threshold is an explicit finite supremum expression plus $4\cdot\mathrm{factorialGapBound}\,k\,B\cdot\mathrm{gapCombinationFactor}\,k\,B$ plus $B+4$,
[definition](../Edition/P/Roth/C/CombinedGapThresholdComputability.lean#L26-L28),
[computability](../Edition/P/Roth/C/CombinedGapThresholdComputability.lean#L87-L90)) shows $N(k,H)$
computable. The bound $B$ itself is effective: its specification
([`algebraicDataBound_spec`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L208-L245)) starts from a
splitting-field representation of degree $\le k!$ with conjugation lift and root multiplicities summing to
$k$ ([statement](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L63-L72), [degree
bound](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L82-L96)), proves coefficient bounds by an
imported interpolation bound ([L139–L144](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L139-L144)),
groups $L$th powers using that $L$ kills torsion in degree $\le k!$ ([torsion
lemma](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L56-L61)) via an imported progression bound
(L220–L222 of the same file), and raises all houses to the single computable bound `algebraicDataBound`
(L205–L206, L223–L234), summarised as
[`algebraic_data_bound_effective`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L285-L286). The full
wiring — canonical bounds, then the sign threshold — is
[`class_forms_and_positivity`](../Edition/P/Roth/R/RecurrencePositivityResults.lean#L17-L23).

### 2. A class dichotomy becomes two finite interval tests (`P.M48845`, `P.M34347`)

Suppose a predicate $P$ admits a computable dichotomy: computable $N,N'$ such that every nonempty $P$-class
either is nonnegative from $N(k,H)$ onward, or has a negative term in $[N,N']$ and negative terms
arbitrarily far out ([definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L106-L116)). This
chain gives computable Boolean tests for global and ultimate positivity on valid
list inputs whose nonempty class forms all satisfy $P$
([specifications](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L118-L126)). No further analysis
of $P$ enters; the searches for stable, oscillating and critical witnesses are entirely inside the
dichotomy's proof.

First, the dichotomy is restated for list recurrences
([`list_recurrence_sign_dichotomy`](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L48-L66)). Given a
valid list input and residue $r$, height bounds make it a `BoundedRecurrenceData` (L57, imported), and an
imported decomposition theorem supplies one class form $\beta,Q$ for this residue (L58). If $s=0$ the form
is empty, so $u_{Lq+r}=0$ for every $q$ (L60–L65) and the left, eventually-nonnegative outcome holds
trivially. If $s>0$, the assumed dichotomy applies directly, using the promise that **every** nonempty form
satisfies $P$ (L66). This is where the proof uses `AllNonemptyClassesSatisfy`.

Second, the finite check itself is proved correct and primitive recursive
([`checkNonnegativeInterval`](../Edition/P/Roth/P/PrimitiveRecursiveListRecurrences.lean#L143-L158)): it
folds `decide (m < lo) || decide (0 ≤ u m)` over `List.range (hi+1)`, i.e. it tests exactly the indices in
$[lo,hi]$ (scanning from $0$ but skipping $m<lo$). Primitive recursiveness uses that iterating the
recurrence step is primitive recursive
([L129–L134](../Edition/P/Roth/P/PrimitiveRecursiveListRecurrences.lean#L129-L134)) together with fold/range/lt primrec lemmas. Correctness is an
induction on the folded list: the `and`/`or` fold is true iff every listed index $\ge lo$ passes
([`check_nonnegative_interval_iff`](../Edition/P/Roth/P/PrimitiveRecursiveListRecurrences.lean#L160-L182)).

Third, computability plumbing ([L68–L91](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L68-L91))
expresses $k=\mathtt{length}$, $H$, $L$, $K=N\,k\,H$, $K'+1$, $LK$, $L(K'+1)$ and $L\max(K,K'+1)$ as
computable compositions (`Primrec` multiplication/maximum and length/height lemmas). The $+1$ in $K'+1$ is
built in here (L79–L80) so that the inclusive upper endpoint below covers the class witness at index $K'$.

**Global test.** The Boolean function checks $[0,\,L\max(K,K'+1)]$
([L92–L99](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L92-L99)). Correctness rewrites the goal by
the interval iff and proves the contrapositive form (L96–L97): if the check passes but some $u_m<0$ (L108),
write $m=Lq+r$ with $q=m/L$, $r=m\%L<L$ (L104–L105) and apply the list dichotomy at $r$ (L98–L99). Three
cases ([L109–L120](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L109-L120)):

* left outcome and $q\ge K$: the class term $u_m$ is nonnegative — contradiction (L110–L113);
* left outcome and $q<K$: then $q+1\le K$, so $m<L(q+1)\le LK\le hi$, and the passing check already gives
  $u_m\ge0$ — contradiction (L114–L117). This is why the global test must include the whole prefix before
  $LK$;
* right outcome: the bounded witness $q_0\in[K,K']$ with $u_{Lq_0+r}<0$ satisfies $Lq_0+r\le hi$ since
  $L(q_0+1)\le L(K'+1)\le hi$, again contradicting the passing check (L118–L120).

The converse is trivial: global nonnegativity restricts to the interval (L97).

**Ultimate test.** The Boolean function checks $[LK,\,L(K'+1)]$
([L121–L130](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean#L121-L130)). Forward: a passing check
yields eventual nonnegativity with the explicit bound $LK$ (L132–L133). For $m\ge LK$ write again $m=Lq+r$;
then $q\ge K$ by division monotonicity (L134–L136). The left outcome gives $u_m\ge0$ (L137–L139). In the
right outcome the witness index $Lq_0+r$ lies in the checked interval: $LK\le Lq_0$ by monotonicity (L141)
and $Lq_0+r<L(q_0+1)\le L(K'+1)$ (L140–L142), so the check gives $u_{Lq_0+r}\ge0$, contradicting its
negativity (L143). Backward: from eventual nonnegativity $\langle M_0,\cdot\rangle$, every checked $m\ge LK$
has $q=m/L\ge K$ (L144–L147); the left outcome applies as before, and in the right outcome the arbitrarily
late negative term at some $q_0\ge M_0$ contradicts eventuality because $Lq_0+r\ge q_0\ge M_0$ (using
$q_0\le Lq_0$, L151–L153). Note the upper endpoint is discarded here (`_` at L144): dichotomy plus
eventuality already forces all terms with $q\ge K$ nonnegative, whereas the forward direction needs the
upper endpoint to catch the bounded witness.

### 3. Discharging the promise: order at most five, and simple lists

The deciders above assume `AllNonemptyClassesSatisfy P`. Two mechanisms
remove that condition. The first is
predicate strengthening: if $P'\Rightarrow P$ pointwise and $P$ has an effective dichotomy, the **same**
$N,N'$ give a dichotomy for the stronger predicate $P'$
([`dichotomy_of_imp`](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L13-L17)). The second is
proving the promise outright for special inputs.

**Degree zero implies stable or oscillating.** If `maximalDominantDegree = 0` then the class is stable or
oscillating
([`stable_or_oscillating_of_degree_zero`](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L19-L38)).
Either some $E(m)<0$ (oscillating, L21–L22) or $E(m)\ge0$ for all $m$ after `push_neg` (L24). In the latter
case every dominant polynomial has degree $\le$ the maximum $=0$, hence degree $0$ (L25–L28); taking the
stability bound $X=0$ (L29), and since a degree-zero polynomial evaluates to its constant coefficient,
`realDominantPart` coincides with `dominantLead2` for every $x,m$ (L30–L36),
so stability follows from $E(m)\ge0$
(L37–L38). No threshold is needed: with $d=0$ the dominant part is independent of $x$. Strengthening
transfers the tame dichotomy first to `stable ∨ oscillating`, then (by this lemma) to `maximalDominantDegree
= 0`, yielding all three decision packages from one dichotomy
([assembly](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L48-L55)).

**Order at most five.** Reuse the tame deciders $f,g$ themselves
([L61–L63](../Edition/P/Roth/P/PositivityClassificationAssembly.lean#L61-L63)): what must be proved is that
every nonempty class of a list with $k\le5$ is tame, via its third disjunct
`dominantMultiplicitySum β Q ≤ 5` ([tame
definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L56-L58)). Canonicity bounds the
**full** count: $\sum_i(\deg Q_i+1)\le k$ (L67, with the list converted to bounded recurrence data by the
imported height lemma); the dominant count is a sub-sum over a filter, hence no larger (L68–L70:
`Finset.sum_le_sum_of_subset`). `omega` closes $c\le\sum_i(\deg Q_i+1)\le k\le5$ (L71), the tame promise
holds, and the tame specifications give both tests unconditionally (L72). The algorithm is unchanged; only
its correctness hypothesis is discharged by counting.

**Simple lists: every class polynomial is constant.** For a simple list the imported input is a root
expansion in a splitting field: $u_m=\sum_j\gamma_j z_j^{\,m}$ with distinct nonzero roots $z_j$
([specification](../Edition/P/Roth/S/SimpleRecurrencePositivitySpecs.lean#L21-L27), whose proof begins by
adjoining the separable characteristic polynomial's root set
([L150–L162](../Edition/P/Roth/R/RecurrenceRootAndDeterminantHeights.lean#L150-L162))). Two proved steps
convert this into "every $Q_i$ has degree zero"
([`simple_class_term_nat_degree_zero`](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L52-L70)):

1. *Grouped constants stay constant.* For `polynomialAtBase` — the sum of $Q_j$ over indices with
   $\beta_j=b$ ([definition](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L14-L16)) — if
   every $Q_j=C(c_j)$ is constant, the grouped polynomial is the single constant $C(\sum_{\beta_j=b}c_j)$,
   with `natDegree` zero even when the sum vanishes
   ([`nat_degree_grouped_constants`](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L19-L27)).
   Distinct roots may merge after raising to $L$th powers, but a sum of constants is still constant.
2. *Uniqueness identifies coefficients across representations.* For any two forms of the same subsequence,
   $Q_i$ equals the grouped polynomial of the other form at base $\beta_i$
   ([`polynomial_at_base_eq_class_term`](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L29-L50)):
   over the union $S$ of both base sets (L34–L38), with $0\notin S$ (L39–L42), the grouped difference sums
   to zero at every $m$ because both grouped sums reconstruct the same subsequence value ([grouped-sum
   lemma](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L28-L37)); coefficient uniqueness
   for vanishing exponential sums
   ([statement](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L39-L52)) then forces the
   difference to vanish at $\beta_i$ (L43–L48), and injectivity of $\beta$ identifies the grouped value with
   $Q_i$ (L49–L50).

Apply this to the simple expansion: applying $\sigma$ to $u_{Lm+r}=\sum_j\gamma_j z_j^{Lm+r}$ gives bases
$\sigma(z_j)^L$ with constant coefficients $C(\sigma\gamma_j\cdot\sigma(z_j)^r)$ (L56–L67,
`map_sum`/`map_pow` then `ring`). The powered bases are nonzero (L68),
even if some coefficients vanish. By step 2, $Q_i$ equals the grouped constant
at $\beta_i$, hence has `natDegree` zero by step 1 (L69–L70). A simple list input
([definition](../Edition/P/Roth/I/IntegerRecurrencePositivityDecision.lean#L22-L24)) drops separability to
become a valid input (L76), gains linearity and height bounds from the list lemma (L77), and assembles
`IsSimpleRecurrence2` (L78–L79; cf.
[definition](../Edition/P/Roth/L/LinearRecurrenceZeroBoundConstants.lean#L23-L25)); then
`maximalDominantDegree`, a supremum over dominant indices
([definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L36-L37)), is $\le0$ since every
degree is zero (L80–L84). Finally the degree-zero deciders — whose specifications are
`DominantDegreeZeroDecisions`
([definition](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L133-L135)), supplied by
[`dominantDegreeZeroNonnegativityDeciders`](../Edition/P/Roth/R/RecurrencePositivityResults.lean#L33-L33) — are
instantiated with this discharged promise for both the global
([L86–L91](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L86-L91)) and ultimate
([L93–L98](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L93-L98)) tests. No new search or
threshold appears: discharging the promise is the entire content of the simple case.

```sh
python3 scripts/inventory.py --copies project-03 P.M48845
python3 scripts/inventory.py --read . project-03 P.M48845 | cat -n | sed -n '62,147p'
```
