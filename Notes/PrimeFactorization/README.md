# Why does a sum over all primes recover a logarithm?

For $r=-12/5$, the exponents of $2,3,5$ are $2,1,-1$. Every other
prime contributes zero. The [rational formula](Proof.lean#L35) gives

$$
\sum_{p\ \mathrm{prime}} v_p(r)\log p
=2\log 2+\log 3-\log 5=\log |r|.
$$

The sign disappears on taking absolute values. The negative exponent
comes from the denominator.

## From a finite product to a prime sum

The [integer proof](Proof.lean#L21) starts with $n=|q|$ in the natural
numbers. Mathlib gives $\log n$ as a finite sum over the support of
`n.factorization`. We can sum over all natural numbers because the exponent
vanishes off that support. Every nonprime has exponent zero, so restricting
the index to primes preserves the sum. At a prime $p$ the exponent is
`padicValInt p q`. This proves the Lean `HasSum` statement without a
separate convergence estimate.

The integer theorem even accepts $q=0$. Lean assigns zero to
`Real.log 0` and `padicValInt p 0`, and the factorization of zero has empty
support. This special case is a convention. For $r\ne 0$ the rational
proof uses the ordinary logarithm law for a quotient. It subtracts the
two integer sums for the numerator and denominator, with subtraction of
exponents in $\mathbb Z$.

## When the rational depends on the prime

Let $i(p)$ choose a label for each prime from a finite set, and attach a
nonzero rational $x_i$ to each label. Multiplying every choice by one
nonzero rational $y$ changes the sum by exactly $\log|y|$. The
[common factor rule](Proof.lean#L71) says

$$
\sum_p v_p(x_{i(p)}y)\log p
=\sum_p v_p(x_{i(p)})\log p+\log|y|.
$$

For each fixed rational $a/b\ne 0$, only primes dividing $|a|b$ can have
nonzero valuation, taking $b>0$. The [finite support proof](Proof.lean#L54)
uses this single set of divisors. Taking a finite union over labels covers
every possible choice, even when a label occurs infinitely often. Lean can
therefore distribute the finite sum after splitting each valuation into
two terms. The term for $y$ is a full prime sum for a fixed rational,
so the rational formula applies to it directly.

## Source and checks

Original mathematics by Alpöge, Anonymous and Claude. The [teaching proof](Proof.lean)
imports only Mathlib and separates the finite-support step into `factorizationSum`.

Every one of the 56 [proof entries](../../EntryPoints/README.md) imports one
version of P.M39212 transitively. In project 11 the [field-counting proof](../../Guides/ClassGroupsAndFields.md)
also imports P.M02221, which extends the integer formula to rationals.

| Original declaration | Teaching theorem | Proof step |
| --- | --- | --- |
| [Project 11, P.M39212, lines 9–19](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M39212.lean#L9-L19) · `w357961.w000981` | `integerLog` | Restrict the sum to primes. |
| [Project zeros, P.M39212, lines 9–24](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P/M39212.lean#L9-L24) · `w357961.w000981` | `integerLog` | The alternate proof reindexes along the injection of primes into naturals. |
| [Project 11, P.M02221, lines 10–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M02221.lean#L10-L22) · `w403962.w862778` | `finiteValuationSupport` | Bound the support by a divisor set. |
| [Project 11, P.M02221, lines 24–37](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M02221.lean#L24-L37) · `w403962.w300523` | `rationalLog` | Subtract two integer sums. |
| [Project 11, P.M02221, lines 39–60](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M02221.lean#L39-L60) · `w403962.w744242` | `commonFactor` | Sum the common factor over all primes. |

The two versions of P.M39212 use the same declaration name. The
[project 11 check](Check.lean) and [alternate check](CheckZeros.lean)
therefore import them separately. They compare theorem types by definitional
equality and audit axioms. The first also tests $q=0$ and checks that
`rationalLog` uses `integerLog` and that `commonFactor` uses both preceding
rational lemmas.

```sh
lake env python3 scripts/check_examples.py Notes/PrimeFactorization
```
