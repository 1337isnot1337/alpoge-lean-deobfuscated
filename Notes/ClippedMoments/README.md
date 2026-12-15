# When do weakly converging measures have converging means?

Put mass $1/N$ at the point $N$ and the rest at zero. The mean is 1 for
every $N$. For a bounded continuous function $g$ the average is
$(1-1/N)g(0)+g(N)/N$, which tends to $g(0)$. So the measures converge
weakly to the point mass at zero, whose mean is 0. Weak convergence
misses a small mass that moves far away.

The second moments $N^2\cdot\frac1N=N$ grow without bound. The source
shows that a uniform bound on them rules this out. A bound on
the averages of $|x|$ would not, since here they all equal 1.
[Lean checks the example](Check.lean#L27-L79).

## Clip, then estimate what was lost

Weak convergence applies to bounded functions, so replace a value $a$ by
the nearest point of $[-R,R]$. With $R=10$ the value 20 becomes 10.
The error is zero inside the interval and $|a|-R$ outside. Since
$(|a|-2R)^2\ge0$,

$$
|a|-R\le\frac{a^2}{4R}.
$$

[This pointwise bound](Proof.lean#L14) replaces the source's $a^2/R$. It is
an equality at $|a|=2R$, as in the example, where both sides are 10.
Now let $f$ be continuous and square integrable for a probability measure
$\rho$. [Integrating](Proof.lean#L34) shows that clipping $f$ changes its
mean by at most $\frac1{4R}\int f^2\,d\rho$. A
point mass at $2R$ with $f(x)=x$ [attains this](Check.lean#L21).

Suppose the second moments of $f$ under $\rho$ and $\sigma$ are at most
$B$. Two clipping errors and the clipped averages give
[the three-term estimate](Proof.lean#L89)

$$
\left|\int f\,d\rho-\int f\,d\sigma\right|
\le\left|\int f_R\,d\rho-\int f_R\,d\sigma\right|+\frac{B}{2R},
$$

where $f_R$ is the clipped function. For $B=1$ and $R=50$ the last term
is $1/100$, whatever the two measures are.

Let $\nu_i$ converge weakly to $\mu$, with second moments at most $B$.
Given $\varepsilon>0$, first choose $R$ so that $B/(2R)<\varepsilon/2$.
This one $R$ works for every $i$. Then $f_R$ is a fixed bounded continuous
function, and its averages eventually differ by less than
$\varepsilon/2$. Hence [the means of $f$ converge](Proof.lean#L103).

In the escaping example the second moment is $N$. The level $R$ would have
to grow with $N$, and weak convergence says nothing about a bounded
function that changes along the sequence.

## Do we need to assume anything about the limit?

The source also assumes that $f$ is square integrable for $\mu$. This
[follows from the other hypotheses](Proof.lean#L48). For each $K$ the
function $\min(f^2,K)$ is bounded and continuous, and its averages under
$\nu_i$ are at most $B$. Pass to the limit in $i$ to get the same bound
under $\mu$. Letting $K$ grow, Fatou's lemma gives $\int f^2\,d\mu\le B$.

The space needs only a topology whose open sets are measurable. The proof
also works for any index filter. The source uses sequences.

## Source and replay

Adapted from the zeros project of Alpöge, Anonymous and Claude,
P.M10944. The original line numbers link to the reading edition.

| Passage | Coded name | Teaching proof |
| --- | --- | --- |
| [39–50](../../Edition/P/Auxiliary/T/TruncatedMomentConvergence.lean#L45-L56) | `v036057`, `w753174`, `w856578` | [Clipping](Proof.lean#L9) with an extra factor $1/4$ in the error. |
| [54–64](../../Edition/P/Auxiliary/T/TruncatedMomentConvergence.lean#L60-L70) | `w514195`, `w384005` | [The change in one mean](Proof.lean#L34). |
| [66–87](../../Edition/P/Auxiliary/T/TruncatedMomentConvergence.lean#L72-L93) | `w356364` | [`means_converge`](Proof.lean#L103) without the hypothesis on the limit. |

Lines 15–33 of the source prove weak convergence from pointwise convergence
of characteristic functions. This note takes weak convergence as given.
The source combines the two steps in a
[Gaussian limit of weighted sums](../../Edition/P/Auxiliary/W/WeightedBivariateGaussianLimit.lean#L127).

[Check.lean](Check.lean) derives the source theorem at its original type,
checks the examples, and audits axioms and direct dependencies.

```sh
lake env python3 scripts/check_examples.py Notes/ClippedMoments
```
