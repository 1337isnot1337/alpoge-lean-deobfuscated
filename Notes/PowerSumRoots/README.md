# How do small power sums keep every root small?

Take the three numbers $2,-1,-1$. Their first three power sums are

$$
p_1=0,\qquad p_2=4+1+1=6,\qquad p_3=8-1-1=6 .
$$

Suppose we know only these sums. How large can the three numbers be?
They are the roots of $x^3+c_1x^2+c_2x+c_3$, and Newton's identities
compute the coefficients one at a time:

$$
\begin{aligned}
c_1&=-p_1=0,\\
2c_2&=-(p_2+c_1p_1)=-6,\\
3c_3&=-(p_3+c_1p_2+c_2p_1)=-6 .
\end{aligned}
$$

The polynomial is $x^3-3x-2=(x-2)(x+1)^2$. Small power sums give small
coefficients, and a monic polynomial with small coefficients has small
roots. The question is how much each step costs.

## The factor k cancels

Let $z_1,\ldots,z_n$ be complex numbers, with repetition allowed, and let
$w$ be one of them. Write $M=|w|$ and suppose

$$
|p_k|\le \delta M^{k-1}\qquad(1\le k\le n).
$$

If $M\le\delta$ there is nothing to do. Otherwise $\delta<M$, and we claim
that the coefficients satisfy the same bound as the power sums:
$|c_k|\le\delta M^{k-1}$ for $1\le k\le n$. Newton's identity is

$$
-k\,c_k=p_k+c_1p_{k-1}+\cdots+c_{k-1}p_1 .
$$

The first of the $k$ terms is at most $\delta M^{k-1}$. By induction every
other term satisfies

$$
|c_i\,p_{k-i}|\le \delta M^{i-1}\cdot\delta M^{k-i-1}
\le \delta M^{k-1},
$$

because one factor $\delta$ is less than $M$. So the sum is at most
$k\,\delta M^{k-1}$, and [dividing by $k$](Proof.lean#L20) proves the claim.

Now use $w^n=-(c_1w^{n-1}+\cdots+c_n)$. Each of the $n$ terms on the right is
at most $\delta M^{k-1}M^{n-k}=\delta M^{n-1}$, so $M^n\le n\,\delta M^{n-1}$ and

$$
|w|\le n\,\delta .
$$

This is the [relative bound](Proof.lean#L70). In the example $w=2$ and
$\delta=3$ works, which gives $2\le 9$. For $n=1$ the bound is an equality.

## What changes from the source

The source proves $|w|\le n^2\,2^n\,\delta$, which is $216$ in the example.
It bounds the earlier coefficients $c_i$ in Newton's identity by $2^nM^i$,
from the number of products of $i$ roots. Keeping the sharper bound from the
induction removes the factor $2^n$. The remaining extra factor $n$ is a
rounding already present at the end of the source proof. For $n=10$ the two
constants are $102400$ and $10$.

The source also assumes that $w$ is the largest of the numbers, since its
bound for $c_i$ needs $|z_a|\le M$ for every $a$. The induction never bounds
the other roots, so that hypothesis can be dropped.

All $n$ power sums are needed. For $n=2$ the numbers $R,-R$ have $p_1=0$
for every $R$. Only $p_2=2R^2$ detects their size.

## One bound for all the sums

Suppose instead that $|p_k|\le A$ for $1\le k\le n$. A number with $|w|>1$
satisfies the relative hypothesis with $\delta=A$, so
[$|w|\le\max(1,nA)$](Proof.lean#L130). The source has $n^2\,2^nA$ in place of $nA$.

The same induction gives a second bound that does not depend on $n$. Put
$B=\max(1,A)$. Then $|p_k|\le B^k$, and the claim with $\delta=M=B$ reads
$|c_k|\le B^k$. If $|w|=r\ge 2B$, then

$$
r^n\le Br^{n-1}+B^2r^{n-2}+\cdots+B^n\le r^n-B^n,
$$

which is impossible. The [second inequality](Proof.lean#L94) is an induction
on $n$: it is an equality for $r=2B$. Hence [$|w|<2\max(1,A)$](Proof.lean#L140).
In the example $A=6$, and the two bounds are $18$ and $12$.

We do not claim that either constant is the best possible.

## Where this is used

In project 02 the numbers are the images of one function under the field
embeddings attached to a sample point, and the power sums come from traces. The two bounds turn
[estimates on trace coefficients](../../Edition/P/Arithmetic/F/FrameHeightFromTraceCoefficients.lean#L51-L75)
into height bounds. Those later theorems keep the source constant here.

## Source and replay

Adapted from project 02 of Alpöge, Anonymous and Claude. Original line
numbers link to the reading edition.

| Passage | Coded name | Role |
| --- | --- | --- |
| [P.M07400 22–43](../../Edition/P/Arithmetic/L/LinearFactorNewtonIdentities.lean#L28-L49) | `w794107` | Imported Newton identity for the coefficients. |
| [P.M53704 13–44](../../Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean#L18-L49) | `w806291` | Coefficient bound, [proved here](Proof.lean#L20) without $2^n$. |
| [P.M53704 46–93](../../Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean#L51-L98) | `w609191` | Relative bound, [proved here](Proof.lean#L70) for any root with constant $n$. |
| [P.M53704 95–106](../../Edition/P/Arithmetic/R/RootBoundsFromPowerSums.lean#L100-L111) | `w464305` | Common bound, [proved here](Proof.lean#L130) with constant $n$. |

The bound $2\max(1,A)$ is an addition. [Check.lean](Check.lean) derives both
original theorems, at their exact types, from the new ones. It also checks
the worked example, the pair $R,-R$, the axioms, and that no proof uses the
original bounds.

```sh
lake env python3 scripts/check_examples.py Notes/PowerSumRoots
```
