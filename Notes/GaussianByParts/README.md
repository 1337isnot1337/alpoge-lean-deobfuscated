# How does one integration by parts identity identify a Gaussian?

For a centred Gaussian of variance $c$, integration by parts gives

$$
\int x f(x)\,d\mu=c\int f'(x)\,d\mu
$$

for smooth bounded $f$ with bounded derivative. Try the same identity on a
fair sign, where $\mu$ puts mass $\frac12$ at each of $\pm1$ and $c=1$.
For $f(x)=\sin(sx)$ the [two sides](Check.lean#L36) are
$\sin s$ and $s\cos s$. At $s=\pi/2$ these are 1 and 0, so this one test
already shows that a fair sign is not Gaussian.

The source proves the converse. A probability measure with a finite mean
that satisfies the identity for every test function is Gaussian. Sines and
cosines are the only tests needed.

## The identity is a differential equation

Let $\varphi(s)=\int e^{isx}d\mu$ be the characteristic function.
Differentiating under the integral produces a factor $x$, which is why we
need a finite mean. Put $f(x)=e^{isx}$ in the identity, which just combines
the cosine and sine tests. The factor $x$ turns into $c\cdot is$, and

$$
\varphi'(s)=i\int xe^{isx}\,d\mu=-cs\,\varphi(s).
$$

So $\varphi(s)e^{cs^2/2}$ has derivative zero. It equals 1 at $s=0$, hence
$\varphi(s)=e^{-cs^2/2}$. The characteristic function determines the
measure. For $c=0$ it is the point mass at zero.

## What if the identity is only nearly true?

The same calculation keeps track of errors. Let the defect $D(s)$ be the left
side minus the right side for $f(x)=e^{isx}$. [The product](Proof.lean#L27)
now satisfies

$$
\bigl(\varphi(s)e^{cs^2/2}\bigr)'=iD(s)e^{cs^2/2}.
$$

Suppose $|D(t)|\le Kt^2$ for all $t$. On the way from $0$ to $s$ the
exponential on the right is at most $e^{cs^2/2}$. Integrate, then divide by
this factor. [The result](Proof.lean#L37) is

$$
\bigl|\varphi(s)-e^{-cs^2/2}\bigr|\le\frac{K|s|^3}3.
$$

The source measures a test by a number $L$ such that $f'$ changes by at most
$L|x-y|$ between $x$ and $y$. For $\sin(sx)$ and $\cos(sx)$ this is
$s^2$, which explains the assumed size of $D$. If every test has error at most $LT$,
the real and imaginary parts of $D(s)$ are at most $Ts^2$, so
[we can take](Proof.lean#L78) $K=\sqrt2\,T$. The source's theorem
[is the case](Proof.lean#L117) $T=0$.

For the fair sign [every test has error](Check.lean#L41) at most $2L$.
Its characteristic function is $\cos s$, so we have proved

$$
\bigl|\cos s-e^{-s^2/2}\bigr|\le\frac{2\sqrt2}3|s|^3.
$$

## Sums of independent variables

An earlier lemma in the source bounds the error for a sum. For independent
centred $X_j$ with finite moments and variances $c_j$, it
gives $T=\sum_j\bigl(E|X_j|^3+c_jE|X_j|\bigr)$.
[Combining it with the estimate above](Proof.lean#L131) bounds the distance
from the characteristic function of $\sum_jX_j$ to $e^{-cs^2/2}$, where
$c=\sum_jc_j$.

Take $n$ fair signs divided by $\sqrt n$. Each term contributes
$2n^{-3/2}$, so $T=2/\sqrt n$, and the bound tends to zero for
each fixed $s$. The characteristic function of this sum is
$\cos(s/\sqrt n)^n$. For $n=100$ and $s=1$ it is about $0.60602$, while
$e^{-1/2}\approx0.60653$. The bound is about $0.094$, so it
is far from sharp here. It sees each $X_j$ only through its variance,
$E|X_j|$ and $E|X_j|^3$, and makes no use of symmetry.

This controls characteristic functions at each $s$. It does not bound
the difference of the distribution functions.

## Source and replay

Adapted from project 01 of Alpöge, Anonymous and Claude, P.M26168.
The original line numbers link to the reading edition.

| Passage | Coded name | Teaching proof |
| --- | --- | --- |
| [101–112](../../Edition/P/Auxiliary/G/GaussianSteinIdentityAndErrorBounds.lean#L107-L118) | `v812981` | Imported bound for sums, applied in [`independentSum`](Proof.lean#L131). |
| [120–131](../../Edition/P/Auxiliary/G/GaussianSteinIdentityAndErrorBounds.lean#L126-L137) | private `w922440` | Real and imaginary parts, inside [`defect_le`](Proof.lean#L78). |
| [133–152](../../Edition/P/Auxiliary/G/GaussianSteinIdentityAndErrorBounds.lean#L139-L158) | private `w435450` | [`charFun_deriv`](Proof.lean#L16) keeps the defect. |
| [154–169](../../Edition/P/Auxiliary/G/GaussianSteinIdentityAndErrorBounds.lean#L160-L175) | `w427681` | [`isGaussian`](Proof.lean#L117) follows from the estimate with $T=0$. |

The three estimates with an error term and the statement for independent sums are added
here. The identity for Gaussian measures themselves is quoted as motivation
and is not proved.

[Check.lean](Check.lean) recovers the source theorem at its original
type, checks the fair sign, and audits axioms and direct dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/GaussianByParts
```
