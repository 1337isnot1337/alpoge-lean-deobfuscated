# When do small traces force an element to be small?

Take $y=\sqrt 3$ in $\mathbb Q(\sqrt 3)$. The traces of $y,y^2,y^3,\ldots$ are

$$
0,\quad 6,\quad 0,\quad 18,\quad 0,\quad 54,\quad\ldots
$$

All of them are divisible by 3 and all of them are divisible by 2. Now
compare the two primes. Write a valuation multiplicatively, so that $v(x)<1$
means that $x$ is small. If $v(3)<1$ then $v(\sqrt 3)^2=v(3)<1$, so
$\sqrt 3$ is small. If $v(2)<1$ then $v(3)=v(1+2)=1$, so $\sqrt 3$
is a unit. The traces look equally good at both primes, but they detect
the size of $y$ only at 3.

## Where the prime 2 gets lost

In a quadratic extension $y^2=e_1y-e_2$, where $e_1$ is the trace and $e_2$ the
norm. Write $t_k$ for the trace of $y^k$. Taking the trace of the equation
gives $t_2=e_1t_1-2e_2$, so

$$
e_1=t_1,\qquad 2e_2=e_1t_1-t_2 .
$$

For $\sqrt 3$ the second equation reads $2e_2=-6$. The right side is small
at 2 and at 3. Dividing by 2 gives $e_2=-3$, which is still small at 3
but no longer at 2.

In degree $N$ the same step is needed for each coefficient. Newton's
identities are

$$
k\,e_k=e_{k-1}t_1-e_{k-2}t_2+\cdots+(-1)^{k-1}t_k
\qquad(1\le k\le N),
$$

with $e_0=1$. Suppose every $t_k$ is small and $e_1,\ldots,e_{k-1}$ are
already known to be small. Then $k\,e_k$ is small. To conclude that $e_k$
itself is small we need $v(k)=1$.

## From small coefficients to a small root

The element $y$ satisfies

$$
y^N=e_1y^{N-1}-e_2y^{N-2}+\cdots+(-1)^{N-1}e_N .
$$

Suppose $v(y)\ge 1$ and every $e_k$ is small. Each term on the right has
value $v(e_k)\,v(y)^{N-k}<v(y)^N$. By the ultrametric inequality the sum
is also smaller than $v(y)^N$. It equals $y^N$, a contradiction.

Together these steps give [the criterion](Proof.lean#L119). Let $L/F$ be a
finite extension of degree $N$ with $F$ of characteristic zero, and let $v$ be
a valuation on $L$. If

- $v(k)=1$ for $k=1,\ldots,N$, and
- $v(\operatorname{Tr}(y^k))<1$ for $k=1,\ldots,N$,

then $v(y)<1$.

## What each hypothesis does

**The integers up to $N$ must be units.** The integer $N$ itself cannot
be dropped from the list. If $v(N)<1$, take $y=1$. Every power has trace
$N$, which is small, while $v(1)=1$.
[Lean checks this](Check.lean#L84) and [both primes for √3](Check.lean#L60-L79).

**Only $N$ traces are needed.** The recursion for $e_N$ stops at $t_N$. The
source assumes that the traces of all positive powers are small.

**$v(y)\le 1$ is not needed.** The source assumes that $y$ lies in the
valuation ring and shows $v(y^N)<1$. Comparing with $v(y)^N$ in place of 1
also rules out $v(y)>1$.

**Characteristic zero** makes $L/F$ separable, so the trace is the sum over the
embeddings of $L$. It also lets the proof divide by $k$ in $F$.

The source asks that the valuation ring contain $\mathbb Q$. Then both $k$
and $1/k$ have value at most one, so every positive integer is a unit and
[the source statement follows](Proof.lean#L131). It is used for
[function fields over a base whose valuation ring contains ℚ](../../Edition/P/Arithmetic/T/TraceCriterionForSmallValuation.lean#L20).

## Source and replay

Adapted from project 02 of Alpöge, Anonymous and Claude. Original line
numbers link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| P.M31009 [24–54](../../Edition/P/Arithmetic/T/TracePowerValuationCriterion.lean#L30-L60), [69–89](../../Edition/P/Arithmetic/T/TracePowerValuationCriterion.lean#L75-L95) | `w402970` | [Newton's identities and the equation for y](Proof.lean#L66). |
| [P.M31009 55–68](../../Edition/P/Arithmetic/T/TracePowerValuationCriterion.lean#L61-L74) | `w402970` | [Small traces give small coefficients](Proof.lean#L20). |
| [P.M31009 90–99](../../Edition/P/Arithmetic/T/TracePowerValuationCriterion.lean#L96-L105) | `w402970` | [Small coefficients give a small root](Proof.lean#L43). |

The source runs the first two steps in one induction. Here they are
separate, so the division by $k$ appears in a single line.
[Check.lean](Check.lean) compares the final theorem type with the source by
definitional equality, computes the traces for $\sqrt 3$, and audits axioms
and direct dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/PowerTraces
```
