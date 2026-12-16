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

### How the existence proof builds a class form

Item 1 above is proved in the module `P.M35734`, by the theorem [`class_form_decomposition_exists`](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L202-L205) (`w305472`, `P.M35734 196–199`).
This subsection follows that proof.
Labels such as L23–L24 link to lines of the reading-edition file `ClassFormDecompositionProof.lean`.
The matching lines of `P.M35734` are six lower.

The statement is [`ClassFormDecompositionExists`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L19-L23).
For bounded recurrence data of order $k$ and a residue $r$, there are $s$, bases $\beta_1,\dots,\beta_s$ and polynomials $Q_1,\dots,Q_s$ that make a class form for $u_{Lm+r}$, and three more properties hold.
Throughout this proof $\deg$ denotes Lean’s `Polynomial.natDegree`, so $\deg 0=0$. The count satisfies $\sum_i(\deg Q_i+1)\le k$.
No ratio $\beta_i/\beta_j$ with $i\ne j$ is a root of unity.
For every $i$ there is $j$ with $\beta_j=\overline{\beta_i}$ and $Q_j=\overline{Q_i}$, where the bar on a polynomial conjugates its coefficients.
The statement assumes $r<L$, but the proof does not use it: the hypothesis is dropped by the `_` at [L203](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L203).

The proof has two halves.
The first works with the whole sequence, and the second with one residue class.

**First half: a root expansion over $\mathbb C$ that is closed under conjugation.** [`exists_conj_stable_expPoly_repr`](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L15-L21) (`w500611`, `P.M35734 9–15`) gives distinct nonzero $\gamma_1,\dots,\gamma_n\in\mathbb C$, natural numbers $\mu_i$ with $\sum_i\mu_i=k$, polynomials $R_i\in\mathbb C[X]$ with $\deg R_i<\mu_i$, and a permutation $\pi$ of the indices, such that

$$
u_m=\sum_iR_i(m)\,\gamma_i^m,\qquad\gamma_{\pi(i)}=\overline{\gamma_i},\qquad R_{\pi(i)}=\overline{R_i}.
$$

It also gives a torsion property: if $\gamma_i/\gamma_j$ is a root of unity, then $(\gamma_i/\gamma_j)^L=1$.

*From a number field to $\mathbb C$.* The input [`exists_numberField_expPoly_repr`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L63-L72) supplies a number field $K$ of degree at most $k!$, an embedding $\sigma:K\to\mathbb C$, a ring map $\tau:K\to K$ with $\sigma(\tau x)=\overline{\sigma x}$, distinct nonzero $\alpha_i\in K$ with multiplicities $\mu_i$ that sum to $k$, a nonzero $D\in K$, and polynomials $P_i\in K[X]$ with $\deg P_i<\mu_i$ and $D\,u_m=\sum_iP_i(m)\,\alpha_i^m$ ([L23–L24](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L23-L24)).
The integrality and house bounds of that input are discarded here.
The proof sets $\gamma_i=\sigma(\alpha_i)$ and $R_i=\sigma(D)^{-1}\sigma(P_i)$ ([L26–L27](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L26-L27)).
The $\gamma_i$ are distinct and nonzero because $\sigma$ is injective ([L28–L29](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L28-L29)).
The degree bound survives ([L30–L32](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L30-L32)).
Applying $\sigma$ to the identity for $D\,u_m$ and dividing by $\sigma(D)$ gives the expansion of $u_m$ ([L33–L39](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L33-L39)).

*The permutation.* For each $i$ the input provides an index $j$ with $\alpha_j=\tau(\alpha_i)$ and $\mu_j=\mu_i$, and `choose` makes $j$ a function of $i$ ([L40](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L40)).
The map $\tau$ is an involution, because $\sigma(\tau(\tau x))=\sigma(x)$ and $\sigma$ is injective ([L41](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L41)).
Since the $\alpha_i$ are distinct, the index function is an involution as well, so it is a permutation $\pi$ ([L42–L44](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L42-L44)).
Then $\gamma_{\pi(i)}=\sigma(\tau(\alpha_i))=\overline{\gamma_i}$ ([L45–L48](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L45-L48)).

*The polynomials are conjugate too.* The input says nothing about $P_{\pi(i)}$.
The proof gets $R_{\pi(i)}=\overline{R_i}$ from uniqueness instead.
Each $u_m$ is an integer, so conjugating its expansion and reindexing by $\pi$ gives a second expansion with the same bases, $u_m=\sum_i\overline{R_{\pi(i)}}(m)\,\gamma_i^m$ ([L49–L56](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L49-L56)).
The differences $R_i-\overline{R_{\pi(i)}}$ therefore define an exponential polynomial that vanishes at every $m$ ([L68–L73](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L68-L73)).
Each difference has degree below $\mu_i$, because $\mu_{\pi(i)}=\mu_i$, so the degrees plus one sum to at most $k$ ([L58–L67](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L58-L67)).
The input [`exp_poly_initial_vanishing`](../Edition/P/Roth/E/ExponentialPolynomialInitialVanishing.lean#L170-L172) ([statement](../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L34-L37)) says that an exponential polynomial with distinct nonzero bases and count at most $k$ that vanishes for all $m<k$ has only zero coefficient polynomials.
So $R_i=\overline{R_{\pi(i)}}$ for all $i$, and the same identity at $\pi(i)$ is $R_{\pi(i)}=\overline{R_i}$ ([L75–L77](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L75-L77)).

*Torsion.* Suppose $(\gamma_i/\gamma_j)^M=1$ with $M>0$.
Then $(\alpha_i/\alpha_j)^M=1$ in $K$, again because $\sigma$ is injective.
The torsion lemma [`root_of_unity_pow_skolemPeriod`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L56-L58) says that every root of unity in a number field of degree at most $k!$ has $L$th power $1$.
Applying $\sigma$ to $(\alpha_i/\alpha_j)^L=1$ gives the claim ([L78–L81](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L78-L81)).

**Second half: one residue class.** [`exists_class_form_of_repr`](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L84-L92) (`w525631`, `P.M35734 78–86`) uses only the output of the first half and $L>0$.
Fix $r$ and write $q=LX+r$ ([L94](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L94)).

*Group equal $L$th powers.* For $b\in\mathbb C$ put

$$
G_b=\sum_{i:\ \gamma_i^L=b}\gamma_i^{\,r}\,R_i(LX+r)
$$

([L95–L96](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L95-L96)).
For each $i$ one has $R_i(Lm+r)\,\gamma_i^{Lm+r}=\bigl(\gamma_i^{\,r}R_i(q)\bigr)(m)\cdot(\gamma_i^L)^m$ ([L107–L113](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L107-L113)).
Collecting the indices with the same $L$th power gives $u_{Lm+r}=\sum_bG_b(m)\,b^m$, where $b$ runs over the finitely many values $\gamma_i^L$ ([L114–L123](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L114-L123)).

*Drop the groups that cancel.* Let $B$ be the set of values $b=\gamma_i^L$ with $G_b\ne0$ ([L97](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L97)).
Leaving out the other values does not change the sum ([L124–L128](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L124-L128)).
The class form has $s=|B|$.
Its bases are the members of $B$, listed through `B.equivFin`, and its polynomials are the matching $G_b$ ([L98](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L98) and [L169–L171](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L169-L171)).
The bases are distinct.
Each is nonzero, as a power of some $\gamma_i\ne0$ ([L165–L168](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L165-L168)).
Each polynomial is nonzero by the definition of $B$, and the identity for $u_{Lm+r}$ is the one just proved ([L172–L175](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L172-L175)).
This step is where an empty form comes from.
In the example $u_m=1+(-1)^m$ of the previous section, the root expansion has $\gamma=(1,-1)$ and $R_1=R_2=1$.
Both bases have $L$th power $1$ because $L$ is even, so the only group is $G_1=1+(-1)^r$.
It is $2$ for even $r$ and $0$ for odd $r$, and for odd $r$ the set $B$ is empty.

*The count.* The claim is $\deg G_b+1\le\sum_{\gamma_i^L=b}\mu_i$ for $b\in B$ ([L129–L130](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L129-L130)).
Substituting the linear polynomial $q$ does not raise a degree, so each term of $G_b$ has degree at most $\mu_i-1$, and $\deg G_b\le\bigl(\sum_{\gamma_i^L=b}\mu_i\bigr)-1$ ([L136–L144](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L136-L144)).
Subtraction of natural numbers stops at zero, so one more fact is needed before adding $1$ to both sides.
The group of $b$ contains some index $i_0$, and $0\le\deg R_{i_0}<\mu_{i_0}$ even if $R_{i_0}=0$. Thus $\mu_{i_0}\ge1$, so the sum is at least $1$ ([L145–L147](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L145-L147)).
Summing the claim over $B$, and then enlarging the sum to all values $\gamma_i^L$, gives $\sum_{b\in B}(\deg G_b+1)\le\sum_i\mu_i=k$ ([L176–L183](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L176-L183)).

*No ratio of two bases is a root of unity.* Take $b=\gamma_i^L$ and $b'=\gamma_j^L$ in $B$ with $(b/b')^M=1$ for some $M>0$.
Then $(\gamma_i/\gamma_j)^{LM}=1$, so the torsion property gives $(\gamma_i/\gamma_j)^L=1$, which says $b=b'$ ([L184–L191](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L184-L191)).
This is the purpose of the period $L$: one exponent removes every root of unity that can occur as a ratio of two roots.

*Conjugation.* The polynomial $q$ has natural-number coefficients, so $\overline q=q$ ([L148–L151](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L148-L151)).
The permutation $\pi$ maps the group of $b$ onto the group of $\overline b$ and conjugates each term, so $G_{\overline b}=\overline{G_b}$ ([L152–L164](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L152-L164)).
Hence $\overline b\in B$ whenever $b\in B$, and the index of $\overline b$ is the $j$ that the statement asks for ([L192–L200](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L192-L200)).

**Assembly.** [L204–L205](../Edition/P/Roth/C/ClassFormDecompositionProof.lean#L204-L205) pass the output of the first half to the second, with $L$ equal to `skolemResiduePeriod k`.
This $L$ is positive because it is a factorial ([definition](../Edition/P/Roth/R/RecurrenceZeroPeriodicityConstants.lean#L31)).

Three inputs are used as statements in this subsection: `exists_numberField_expPoly_repr`, `exp_poly_initial_vanishing` and `root_of_unity_pow_skolemPeriod`.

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

### How the cutoff for stable classes is proved

The cutoff for stable classes is supplied by [`stable_threshold_effective`](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L134-L139) (`w117112`, `P.M74638 129–134`).
Its work is done by [`stable_threshold_with_bounds`](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L21-L132) (`w450960`, `P.M74638 16–127`), which this subsection follows.
Labels such as L94–L96 link to lines of the reading-edition file `EffectiveStableThreshold.lean`.
The matching lines of `P.M74638` are five lower.

**What is proved.** [`NonnegCaseThreshold`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L82-L85) for a function $N_{\mathrm{st}}(k,H)$ says that every stable class form has $u_{Lm+r}\ge0$ for all $m\ge N_{\mathrm{st}}(k,H)$.
The theorem takes a bound $B$ with [`AlgebraicDataBoundWith`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L25-L33) and a sign threshold $N$ with [`StrictDominantSignAgreement`](../Edition/P/Roth/L/LinearRecurrencePositivityDefs.lean#L74-L78).
It also takes the two statements [`ExpPolyVanishingUnique`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L15-L17) and [`ClassFormCanonical`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L37-L41).
It proves the property for [`effectiveCutoffBound`](../Edition/P/Roth/E/EffectiveCutoffComputability.lean#L21-L22), which is

$$
N_{\mathrm{st}}(k,H)=\max\bigl(N(k,H),\ U(k,B(k,H))+1\bigr).
$$

Here $U(k,b)$ is [`uniformCutoffBound`](../Edition/P/Roth/E/EffectiveCutoffComputability.lean#L15-L19), a maximum of elimination bounds that is described below.
In the rest of this subsection $B$ stands for the value $B(k,H)$.

**The empty form.** If $s=0$, the class form is an empty sum, so $u_{Lm+r}=0$ ([L26–L31](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L26-L31)).
From here on $s>0$.

**An algebraic form with the same terms.** The bound gives a number field $K$ of degree at most $k!$, an embedding $\sigma:K\to\mathbb C$ and a ring map $\tau:K\to K$ with $\sigma(\tau(x))=\overline{\sigma(x)}$ ([L32](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L32)).
For the class $r$ it gives bases $\alpha'_j\in K$, polynomials $P'_j\in K[X]$ and a nonzero $\Delta\in K$ such that the bases $\sigma(\alpha'_j)$ and the polynomials $\sigma(\Delta)^{-1}\sigma(P'_j)$ are a class form of the same class ([L33](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L33)).
Each of $\Delta$, the $\alpha'_j$ and the coefficients of the $P'_j$ is an algebraic integer whose image under every embedding of $K$ has absolute value at most $B$.
Both forms represent $u_{Lm+r}$, so by [`expPoly_terms_match_of_eq`](../Edition/P/Roth/O/OscillatingNegativityWindows.lean#L22-L26) every term of the given form is a term of the algebraic one ([L35–L37](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L35-L37)).
This gives a map $f$ with $\sigma(\alpha'_{f(i)})=\beta_i$ and $\sigma(\Delta)^{-1}\sigma(P'_{f(i)})=Q_i$ ([L38](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L38)).
Set $\alpha_i=\alpha'_{f(i)}$ and $P_i=\Delta^{-1}P'_{f(i)}$.
Then $\sigma(\alpha_i)=\beta_i$ and $\sigma(P_i)=Q_i$ ([L55–L62](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L55-L62)), and $\alpha_i\ne0$ because $\beta_i\ne0$ ([L63–L65](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L63-L65)).

**Heights.** An algebraic integer of $K$ whose image under every embedding has absolute value at most $B$ has height at most $\log(B+1)\le B$ ([L39–L49](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L39-L49)).
The height of a product is at most the sum of the two heights, and an inverse has the same height ([L50–L53](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L50-L53)).
So each $\alpha_i$ has height at most $B\le2B$ ([L66–L68](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L66-L68)).
Each coefficient of $P_i$ has height at most $2B$, one $B$ for $\Delta^{-1}$ and one for the coefficient of $P'_{f(i)}$ ([L69–L78](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L69-L78)).

**Counts and degrees.** The canonical statement gives $\sum_i(\deg Q_i+1)\le k$ ([L34](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L34)).
So $s\le k$ ([L79–L83](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L79-L83)) and $\deg Q_i\le k$ for each $i$ ([L84–L88](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L84-L88)).
Because $\sigma$ is injective, $\deg P_i=\deg Q_i$, so every $\deg P_i$ is at most $k$ ([L89–L93](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L89-L93)).

**The torus form.** [`exists_torus_form_of_expPoly`](../Edition/P/Roth/C/ConjugateTorusParametrization.lean#L304-L325) (stated at `P.M34456 298–319`) is applied to $K,\sigma,\tau$, the bases $\alpha_i$, the polynomials $P_i$ and the height bound $2B$ ([L94–L96](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L94-L96)).
It gives a period $p>0$ and exponent vectors $e_1,\dots,e_{2s}\in\mathbb Z^s$.
For each $r'$ and each $\varepsilon$ it gives polynomials $c_1,\dots,c_{2s}\in K[X]$, which depend on $(r',\varepsilon)$.
The unit torus is the set of $z\in\mathbb C^s$ with $|z_j|=1$ for every $j$.
For a real $x$ and a point $z$ of the unit torus write

$$
\Lambda_{r',\varepsilon}(x,z)=\sum_{i=1}^{2s}\sigma(c_i)(x)\prod_{j=1}^{s}z_j^{e_{ij}}.
$$

Let $d=[K:\mathbb Q]$ and $t_d=\mathrm{torsionBound2}(d)$, and set ([L97–L99](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L97-L99))

$$
D_0=\mathrm{factorialPowBound}\bigl(s,\ \mathrm{boxSizeBound}(s,d,4B\,t_d)\bigr),\qquad h_c=4B+4B\,t_d+2.
$$

Besides $p>0$, the proof uses six of the properties that the theorem lists.

* Each entry $e_{ij}$ has absolute value at most $D_0$.
* For $r'<p$ and $\varepsilon<2$, each coefficient of each $c_i$ has height at most $h_c$.
* Each $c_i$ has degree at most $\max_i\deg P_i$, which is at most $k$.
* $\Lambda_{r',\varepsilon}(x,z)$ has imaginary part $0$ for every real $x$ and every $z$ on the unit torus.
* If $\Re\Lambda_{r',\varepsilon}(x,z)\ge0$ for every $z$ on the unit torus, then $D(x,2(pq+r')+\varepsilon)\ge0$ for every $q$.
* If the class is stable, then for all large real $x$, $\Re\Lambda_{r',\varepsilon}(x,z)\ge0$ for every $z$ on the unit torus.

**No sign change beyond the elimination bound.** Set $X_0=\mathrm{eliminationRootBound}(d,s,2s,D_0,k,h_c)$, with [`eliminationRootBound`](../Edition/P/Roth/T/TorusEliminationNonvanishing.lean#L24-L25) ([L100](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L100)).
[`torusElimination_eval_ne_zero`](../Edition/P/Roth/T/TorusEliminationNonvanishing.lean#L27-L32) (stated at `P.M42140 21–26`) is about [`torusEliminationPolynomial`](../Edition/P/Roth/T/TorusMinimumEliminationPolynomial.lean#L170-L172), a polynomial in one variable over $K$ built from $D_0$, the $c_i$ and the $e_i$.
From the first three properties it gives that the image of this polynomial under $\sigma$ is nonzero at every real $x>X_0$.
[`torus_nonneg_of_eliminant_ne_zero`](../Edition/P/Roth/T/TorusMinimumEliminationPolynomial.lean#L198-L207) (stated at `P.M15772 193–202`) takes the first and fourth properties, that fact and the conclusion of the sixth.
It gives $\Re\Lambda_{r',\varepsilon}(x,z)\ge0$ for every $r'<p$, every $\varepsilon<2$, every real $x>X_0$ and every $z$ on the unit torus ([L101–L106](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L101-L106)).
The assumption that the class is stable is used only here, to get the conclusion of the sixth property ([L106](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L106)).

**The cutoff exceeds the elimination bound.** $U(k,b)$ is the maximum over $n\le k$ and $d'\le k!$ of the same expression as $X_0$, with $n$ in place of $s$, $d'$ in place of $d$ and $b$ in place of $B$.
Since $s\le k$ and $d\le k!$, this gives $X_0\le U(k,B)$ ([L108–L117](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L108-L117)).
So $m\ge U(k,B)+1$ gives $X_0<m$ ([L118–L119](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L118-L119)).

**From the torus to the sequence.** Write $m=2(pq+r')+\varepsilon$ with $\varepsilon=m\bmod2$, $r'=\lfloor m/2\rfloor\bmod p$ and $q=\lfloor\lfloor m/2\rfloor/p\rfloor$ ([L121–L122](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L121-L122)).
Then $r'<p$ and $\varepsilon<2$, so the previous two steps and the fifth property with $x=m$ give $D(m,m)\ge0$ ([L123–L125](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L123-L125)).
Since $m\ge N(k,H)$ and $s>0$, the sign threshold gives $u_{Lm+r}\,D(m,m)>0$ ([L126–L127](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L126-L127)).
A negative $u_{Lm+r}$ would make this product at most $0$, so $u_{Lm+r}\ge0$ ([L128–L132](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L128-L132)).

**The final theorem.** `stable_threshold_effective` proves [`StableThresholdEffective`](../Edition/P/Roth/C/ClassificationProofPlanStatements.lean#L62), which says that a computable function with this property exists.
It gets `ClassFormCanonical` from [`transfer_class_form_bounds`](../Edition/P/Roth/E/ExponentialPolynomialClassUniqueness.lean#L81), a computable $B$ from [`algebraic_data_bound_effective`](../Edition/P/Roth/E/EffectiveAlgebraicDataBound.lean#L285-L286) and a computable $N$ from [`sign_threshold_effective`](../Edition/P/Roth/E/EffectiveSignThreshold.lean#L115-L116) ([L135–L137](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L135-L137)).
The cutoff is then computable by [`computable_effective_cutoff_bound`](../Edition/P/Roth/E/EffectiveCutoffComputability.lean#L205-L208) ([L138–L139](../Edition/P/Roth/E/EffectiveStableThreshold.lean#L138-L139)).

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
valid list input and residue $r$, height bounds make it a `BoundedRecurrenceData` (L57, imported), and the
decomposition theorem ([traced above](#how-the-existence-proof-builds-a-class-form)) supplies one class form
$\beta,Q$ for this residue (L58). If $s=0$ the form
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
[`simpleDominantPositivityProof`](../Edition/P/Roth/R/RecurrencePositivityResults.lean#L33-L33) — are
instantiated with this discharged promise for both the global
([L86–L91](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L86-L91)) and ultimate
([L93–L98](../Edition/P/Roth/S/SimpleRecurrenceNonnegativityDeciders.lean#L93-L98)) tests. No new search or
threshold appears: discharging the promise is the entire content of the simple case.

```sh
python3 scripts/inventory.py --copies project-03 P.M48845
python3 scripts/inventory.py --read . project-03 P.M48845 | cat -n | sed -n '62,147p'
```
