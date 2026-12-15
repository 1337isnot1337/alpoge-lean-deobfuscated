# Which primes can be cancelled from an integral linear system?

Over the integers $6u+10v=14$ has the solution $(u,v)=(-1,2)$. Since
$14=7\cdot 2$, we can ask whether $6u+10v=2$ also has a solution. Dividing
$(-1,2)$ by 7 does not give integers. First subtract something that the
equation cannot see:

$$
6\cdot 20+10\cdot(-12)=0,\qquad
(-1,2)-(20,-12)=(-21,14)=7\,(-3,2).
$$

Now divide by 7. Indeed $6\cdot(-3)+10\cdot 2=2$.

The same trick fails for the prime 2. The equation $6u+10v=2$ is solvable,
but $6u+10v=1$ is not, because the left side is always even.

## What made 7 work

Let $A$ be a matrix over a commutative ring $R$. Suppose $Ax=p\,b$. Then
$x$ lies in the kernel of $A$ modulo $p$. We needed a vector $y$ with
$Ay=0$ exactly and $x\equiv y$ modulo $p$. Writing $x-y=pz$ gives

$$
p\,Az=A(x-y)=p\,b,
$$

and $Az=b$ as long as multiplication by $p$ on $R$ is injective.

So $p$ can be cancelled whenever every kernel vector modulo $p$ lifts to a
kernel vector. The converse holds too. If $Ax=p\,b$ and cancellation
gives $z$ with $Az=b$, then $y=x-pz$ is the required lift. Hence the two properties
are [equivalent](Proof.lean#L21). For $A=(6\ \ 10)$,
[every prime except 2 can be cancelled](Check.lean#L27).

## Where the factorial comes from

Suppose $Ax=n\,b$ has a solution for some $n\ne 0$, and every prime above $N$
can be cancelled. Remove the prime factors of $n$ one at a time. A factor
$p>N$ disappears. A factor $p\le N$ divides $N!$, so it can be
replaced by a full factor $N!$. The result is a solution of
[$Ax=(N!)^a\,b$ for some $a$](Proof.lean#L41).

The number $N$ depends only on $A$. The numbers $n$ and $a$ can depend on $b$.
A single factor $N!$ need not be enough. For the one equation
$2^e x=2^a$, with $N=2$, the exponent $a$ [has to be at least $e$](Check.lean#L40).

## Why a bound on A gives a bound on the bad primes

In the source, $R$ is a polynomial ring over $\mathbb Z$, and $g$ bounds the size of
$A$. A hypothesis about syzygies supplies an integral matrix $B$ with $AB=0$.
Its columns generate the kernel of $A$ over every field in which
$G(g)!$ is invertible. Here $G$ is a fixed growth function.

For a prime $p>G(g)$ the field $\mathbb F_p$ qualifies. If $Ax\equiv 0$
modulo $p$, then $x\equiv Bw$ modulo $p$ for some $w$ with integral
coefficients. The vector $Bw$ is killed by $A$ exactly, since $AB=0$. So [the kernel
lifts](Proof.lean#L65) and $N=G(g)$ works.

## What each hypothesis does

**Multiplication by $p$ must be injective.** Over $\mathbb Z/2$ with $p=2$ and $A=0$
every vector is its own lift, but $0\cdot x=1$ has no solution.
[Lean checks this example](Check.lean#L52).

**The product $AB$ must vanish exactly.** Generators of the kernel modulo $p$
always exist, and their coefficients can be lifted to integers. For such a matrix
we only know $AB\equiv 0$ modulo $p$, so $Bw$ need not be killed by $A$.

The existence of $B$ stays a hypothesis here, as in the source. This note
also leaves open how large $a$ has to be.

## Source and replay

Adapted from project 01 of Alpöge, Anonymous and Claude. Original line
numbers link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| [P.M11602 14–36](../../Edition/P/Arithmetic/F/FactorialDenominatorsForIntegralSolutions.lean#L20-L42) | `w580563` | [Lifts for large primes](Proof.lean#L65). |
| [P.M11602 37–48](../../Edition/P/Arithmetic/F/FactorialDenominatorsForIntegralSolutions.lean#L43-L54) | `w580563` | [Cancel one prime](Proof.lean#L21). The converse is added here. |
| [P.M11602 50–72](../../Edition/P/Arithmetic/F/FactorialDenominatorsForIntegralSolutions.lean#L56-L78) | `w183788` | [Induction over the primes dividing n](Proof.lean#L41). |
| [P.M11602 74–80](../../Edition/P/Arithmetic/F/FactorialDenominatorsForIntegralSolutions.lean#L80-L86) | `w815812` | [The source statement](Proof.lean#L86), which passes from $G(g)$ to a larger value $G'(g)$. |

[Check.lean](Check.lean) compares the final theorem type with the source by
definitional equality, checks the examples above, and audits axioms and direct
dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/PrimeCancellation
```
