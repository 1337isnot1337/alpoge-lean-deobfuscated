# How does abc over the rationals control the primes of Fibonacci numbers?

Write $F_n$ for the Fibonacci numbers, $L_n$ for the Lucas numbers
$2,1,3,4,7,11,\ldots$ and $\operatorname{rad}(m)$ for the product of the
primes dividing $m$. The twelfth Fibonacci number is $F_{12}=144=2^4\cdot 3^2$,
with radical only 6. Put it into the identity $L_n^2-5F_n^2=4(-1)^n$:

$$
322^2-5\cdot 144^2=4,\qquad\text{so after division by 4}\qquad
161^2 = 5\cdot 72^2+1 .
$$

This is a sum of coprime numbers, $25920+1=25921$, whose three terms contain
only the primes 2, 3, 5, 7 and 23. The radical of their product is 4830, much smaller
than 25921. The abc inequality says that this cannot happen often. Every
Fibonacci number with a small radical would give such a triple, so radicals
of Fibonacci numbers must be large.

From there it is a short step to single primes. If abc holds for one exponent
$1+\varepsilon$ with $\varepsilon<1/3$, then for every $y$ all but finitely many
$F_n$ have a prime factor $p>y$ with $p^2\nmid F_n$.

## Which abc is needed

Only the inequality over the rationals. For coprime natural numbers
$a+b=c$ with $a,b>0$ it says

$$
c\le K\operatorname{rad}(abc)^{1+\varepsilon}.
$$

The formula $F_n=(\varphi^n-\psi^n)/\sqrt5$ might suggest abc over
$\mathbb Q(\sqrt5)$. The identity above is the norm of
$L_n+F_n\sqrt5=2\varphi^n$, and it has integer terms. Project 05 makes the same choice: its
[abc statement](../../Edition/P/AdditionalResults/A/AbcAndEffectiveNumberFieldVariants.lean#L17-L20)
speaks of natural numbers only. Lean checks that its inequality and the one in the
published statement `AbcInequalityRationals` [are the same definition](Check.lean#L12-L13).

## Step 1: the common factor

The two terms $5F_n^2$ and 4, or $L_n^2$ and 4, need not be coprime. Their common factor
divides 4. For $5F_n^2$ it is [exactly 4 if 3 divides n, and 1 otherwise](RadicalBound.lean#L114),
because $F_n$ is even exactly when $3\mid n$. For $n=5$ the sum
$11^2+4=5\cdot 5^2$ is already coprime.

In general let $g=\gcd(a,b)$ and apply abc to $a/g+b/g=(a+b)/g$. If every prime
dividing $ab(a+b)$ divides $M$, the radical of the smaller triple is at most $M$.
Multiplying back by $g$ gives

$$
a+b\le K\,g\,M^{1+\varepsilon}.
$$

This is [abc_with_common_factor](RadicalBound.lean#L48). The factor $g$ stands
outside the power, so here it costs at most 4 in the constant and nothing in the
exponent. Without any bound on $g$ there would be no conclusion: $2^k+2^k=2^{k+1}$ has
radical 2 for every $k$.

## Step 2: why a square on both sides helps

The parity of $n$ decides whether the sum is $5F_n^2+4=L_n^2$ or
$L_n^2+4=5F_n^2$. [In both cases](RadicalBound.lean#L100) the largest term is at least $5F_n^2$. The
primes of the three terms divide $10\,L_n\operatorname{rad}(F_n)$. Since $L_n\le 3F_n$
for $n\ge1$, [abc gives](RadicalBound.lean#L147)

$$
5F_n^2\le 4K\,\bigl(30\,F_n\operatorname{rad}(F_n)\bigr)^{1+\varepsilon}.
$$

Nothing is known about the primes of $L_n$, so the proof allows
$\operatorname{rad}(L_n)$ to be as large as $L_n$. That uses up one power of $F_n$ out
of two. The other one must come from $\operatorname{rad}(F_n)$. Solving for it,

$$
F_n^{\theta}\le 30\left(\frac{4K}{5}\right)^{1/(1+\varepsilon)}\operatorname{rad}(F_n),
\qquad \theta=\frac{1-\varepsilon}{1+\varepsilon}.
$$

This is [radical_bound](RadicalBound.lean#L196). As $\varepsilon$ tends to 0 the
exponent tends to 1. So abc for all $\varepsilon>0$ gives, for every $\delta>0$,
[a constant](RadicalBound.lean#L224) $c>0$ with
$\operatorname{rad}(F_n)\ge c\,F_n^{1-\delta}$ for all $n\ge1$. That is the form in the source.

The published statement supplies the pairs $\varepsilon=1/(k+1)$ and
$K=T_3(12k+90)$, where $T_3(x)=2^{2^{2^x}}$. [The bound then reads](RadicalBound.lean#L243)
$F_n^{k/(k+2)}\le 30\,T_3(12k+90)\operatorname{rad}(F_n)$.

## Step 3: from the radical to a single prime

Suppose every prime $p>y$ that divides $m$ divides it at least twice. Compare
$\operatorname{rad}(m)^2$ with $m$. A prime above $y$ causes no trouble, since its square
already divides $m$. A prime up to $y$ may be missing one factor, and the product
$y\#$ of all primes up to $y$ supplies it. Hence [this divisibility](SimplePrimes.lean#L20) holds:

$$
\operatorname{rad}(m)^2\mid m\cdot y\#,\qquad\text{and}\qquad y\#\le 4^y .
$$

If also $m^\theta\le C\operatorname{rad}(m)$, then $m^{2\theta-1}\le C^2 4^y$.
For $\theta>1/2$ this fails once $m$ is large, so
[a large m has a prime](SimplePrimes.lean#L36) $p>y$ that divides it exactly once. With
$\theta=(1-\varepsilon)/(1+\varepsilon)$ the condition $\theta>1/2$ is
$\varepsilon<1/3$. Since $F_n\to\infty$, this proves
[the statement for all large n](SimplePrimes.lean#L58), and then
[infinitely many such primes](SimplePrimes.lean#L72) occur.

The exponent $1/2$ itself would not be enough for this step. The square of a prime $q$ has
$\operatorname{rad}(q^2)=(q^2)^{1/2}$ and [no prime divides it exactly once](Check.lean#L64-L71).
In the published family $k=2$ gives exactly $\theta=1/2$, and $k=3$ is the first member that works.

## An explicit index

Take $\varepsilon=1/7$, so $\theta=3/4$ and $2\theta-1=1/2$. Let $K=2^k$. The last
inequality, squared, becomes $F_n\le C^4\,16^y$ with $C\le 30\cdot 2^k$, and
$30^4=810000<2^{20}$. On the other side [F grows at least like](SimplePrimes.lean#L82)
$2^{(n-2)/2}$. Comparing exponents of 2 gives a prime $p>y$ with $p\mid F_n$ and
$p^2\nmid F_n$ [as soon as](SimplePrimes.lean#L100)

$$
n\ge 42+8k+8y .
$$

Read in the other direction, the largest prime dividing $F_n$ exactly once
grows at least linearly in $n$. The source takes $\varepsilon=1/6$ and obtains the index
$80+8\lfloor\log_2 K\rfloor+10y$. A smaller $\varepsilon$ improves the factor of $y$, but it
also changes $K$. With the published constant for $\varepsilon=1/7$,
[the index is](SimplePrimes.lean#L134) $42+8\cdot 2^{2^{162}}+8y$.

## What is assumed

There is one hypothesis, and it is about abc.

| Result | Hypothesis |
| --- | --- |
| [radical_bound](RadicalBound.lean#L196) | The inequality for one pair $\varepsilon>0$, $K$ |
| [radical_lower](RadicalBound.lean#L224) | For every $\varepsilon>0$ some $K$ |
| [eventually_simple_prime](SimplePrimes.lean#L58), [infinite_simple_primes](SimplePrimes.lean#L72) | One pair with $0<\varepsilon<1/3$ |
| [simple_prime_above](SimplePrimes.lean#L100) | The pair $\varepsilon=1/7$, $K=2^k$ |
| [explicit_radical_bound](RadicalBound.lean#L243), [explicit_simple_prime](SimplePrimes.lean#L134) | The public proposition `AbcInequalityRationals.Statement` |

The last row asks for exactly the proposition proved in project 11, whose
[entry is recorded as checked](../../data/entry-checks.tsv) in this repository. Applying
that proof would remove the hypothesis. It needs an import of about 2,500 modules, and
this note has not compiled that step. The theorems here are therefore conditional.

## Source and replay

Adapted from project 05 of Alpöge, Anonymous and Claude. Line numbers are those of the
original files and link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| [P.M30871 8–18](../../Edition/P/Consequences/F/FibonacciLucasSquareRelation.lean#L13-L23) | `w624936`, `w540019` | [The identity](RadicalBound.lean#L84). |
| [P.M00895 12–93](../../Edition/P/Consequences/I/IntegerAbcFromNaturalAbc.lean#L17-L98) | `w186404` | abc for integers with signs and a common factor. [Positive terms](RadicalBound.lean#L48) are enough here. |
| [P.M79643 10–88](../../Edition/P/Consequences/F/FibonacciRadicalBoundFromIntegerAbc.lean#L15-L93) | `w335481` | [The inequality for squares](RadicalBound.lean#L147). The source has $F_n^2$ on the left instead of $5F_n^2$. |
| [P.M24302 10–47](../../Edition/P/Consequences/F/FibonacciRadicalLowerBound.lean#L15-L52) | `w098361` | [Solving for the radical](RadicalBound.lean#L196). |
| [P.M41851 10–63](../../Edition/P/Consequences/L/LargeSimpleFibonacciPrimeDivisors.lean#L15-L68) | `w551401` | [The explicit index](SimplePrimes.lean#L100). The source passes to a 2-full multiple, replaced by [one divisibility](SimplePrimes.lean#L20). |

The source [combines these steps](../../Edition/P/Consequences/A/AbcCorollariesAndEffectiveBounds.lean#L119-L131)
with the same abc hypothesis. [Check.lean](Check.lean) compares the radical, the abc
inequality and the radical bound with the source by definitional equality. It derives the
source forms of the other results, checks the numbers above, and audits axioms and direct
dependencies. The two proof files import no module of the proof library.

```sh
lake env python3 scripts/check_examples.py Notes/FibonacciRadical
```
