# Why must new primes keep dividing Fibonacci numbers exactly once?

Call a prime $p$ a **simple** divisor of $m$ if $p$ divides $m$ but $p^2$
does not. Write $\operatorname{rad}(m)$ for the product of all primes
dividing $m$, and $S(m)$ for the product of the simple ones. For the
eighteenth Fibonacci number,

$$
F_{18}=2584=2^3\cdot 17\cdot 19,\qquad
\operatorname{rad}(F_{18})=2\cdot 17\cdot 19=646,\qquad
S(F_{18})=17\cdot 19=323.
$$

Compare $\operatorname{rad}(m)^2$ with $m\,S(m)$ one prime at a time:

| prime | exponent in $\operatorname{rad}(F_{18})^2$ | exponent in $F_{18}\,S(F_{18})$ |
| --- | --- | --- |
| 2 | 2 | 3 + 0 |
| 17 | 2 | 1 + 1 |
| 19 | 2 | 1 + 1 |

A simple prime has exponent 1 in $m$ and gets the missing 1 from
$S(m)$. Any other prime already has exponent at least 2 in $m$. So for every
$m\ge 1$

$$
\operatorname{rad}(m)^2\le m\,S(m).
$$

This is [radical_sq_le](Proof.lean#L12). In the example the two sides are
$417316$ and $834632$, and the ratio 2 is the spare factor of the prime 2.

## From one inequality to infinitely many primes

Suppose $\operatorname{rad}(m)\ge c\,m^{\theta}$ with $c>0$. Then

$$
S(m)\ \ge\ \frac{\operatorname{rad}(m)^2}{m}\ \ge\ c^2 m^{2\theta-1}.
$$

If $\theta>1/2$ the right side grows with $m$. Now let $m$ run through
a sequence of positive integers tending to infinity. If only finitely
many primes were ever simple divisors, every $S(m)$ would divide
their product, so $S(m)$ would be bounded. That is a
contradiction, and [infinitely many primes](Proof.lean#L50) are simple
divisors of some term.

For Fibonacci numbers the source assumes that for every $\delta>0$ there is
a $c>0$ with $\operatorname{rad}(F_n)\ge c\,F_n^{1-\delta}$ for all
$n\ge 1$. It uses $\delta=1/4$, which is $\theta=3/4$. Any
$\delta<1/2$ would do.

## What each hypothesis does

**The exponent must exceed 1/2.** Take the squares of the primes,
$4,9,25,49,\ldots$. Here $\operatorname{rad}(p^2)=p=(p^2)^{1/2}$, so the radical
bound holds with $\theta=1/2$ and $c=1$. No prime is ever a simple
divisor. [Lean checks this example](Check.lean#L27).

**The sequence must grow.** A constant sequence satisfies a radical bound for
every $\theta$, and it has only finitely many prime divisors.

**The bound for 2-full numbers is not needed.** The source statement also
assumes $\operatorname{rad}(n)^k\le n$ for $n\ge1$ whenever every prime dividing $n$
divides it at least $k$ times. Its proof multiplies $F_n$ by $P^2$, where
$P$ is the product of the supposedly finite set of simple primes, so that
the case $k=2$ applies. Comparing exponents directly removes this
hypothesis, and replaces $P^2$ by $S(F_n)\le P$. The
effective version in the same project, P.M41851, also
[multiplies by one factor instead of a square](../../Edition/P/Consequences/L/LargeSimpleFibonacciPrimeDivisors.lean#L23-L39).

## What the same proof says about a single Fibonacci number

Keeping $S(F_n)$ instead of $P$ gives [more than infinitude](Proof.lean#L81).
Under the same radical bound, for every $\varepsilon>0$ there is a $c>0$ with
$S(F_n)\ge c\,F_n^{1-\varepsilon}$ for all $n\ge 1$. The constant can be
small: $F_{12}=144=2^4\cdot 3^2$ has no simple prime at all, so $S(F_{12})=1$.

## What is assumed

The radical bound for Fibonacci numbers stays a hypothesis here. The source
[derives it from its abc statement](../../Edition/P/Consequences/A/AbcCorollariesAndEffectiveBounds.lean#L119-L131)
in other modules. This note covers only the last step.

## Source and replay

Adapted from project 05 of Alpöge, Anonymous and Claude. Original line
numbers link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| [P.M66015 10–24](../../Edition/P/Consequences/S/SimplePrimesFromRadicalLowerBound.lean#L16-L30) | `w688113`, `w870863`, `w055529` | Pass to a 2-full multiple. Replaced by [the comparison of exponents](Proof.lean#L12). |
| [P.M66015 26–59](../../Edition/P/Consequences/S/SimplePrimesFromRadicalLowerBound.lean#L32-L65) | `w091437` | Infinitely many simple primes. [Proved here](Proof.lean#L70) from the statement for general sequences. |

[Check.lean](Check.lean) compares the final theorem type with the source by
definitional equality, checks the numbers above and the squares of primes,
and audits axioms and direct dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/SimplePrimeDivisors
```
