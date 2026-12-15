# Extending a lift from a short interval to every required size

In the [individual level argument](IndividualSystems.md), the main input
is a quantitative lift for every order $j\le n$ and every size
$10\Delta\le z\le 2J$. This chapter follows project 11 of
Alpöge–Anonymous–Claude through P.M90697 and P.M92557. It explains the
two inductions and the change of sample that connects them.

Fix the same level $l$ and the same systems at the primes throughout.
Use the notation

$$
D=\left\lceil J^{10(n+4)+20}\right\rceil,\quad
\Delta=\log D,\quad R=2\log J+4,\quad
L=l^{256},\quad u=t^{-5}/\sqrt t.
$$

Write $\sigma$ for the [degree slope](LiftScales.lean#L20-L21).
A [fit](LevelAdmissibility.lean#L49-L56) with error $\varepsilon$
and degree bound $H$ means that for every qualifying integer sample
there is one global candidate of degree at most $H$ and one exceptional
set of size at most $\varepsilon$ times the number of window primes.
The [candidate](LevelAdmissibility.lean#L36-L40) must be regular and have mean zero.
Its filtration is at the top at $-(t+1)$ and at the bottom strictly above $t+1$.
Outside that set the candidate must approximate the local target to
distance $\varepsilon$ for **every** uniform residue whose mismatch
probability is at most $J^{-4}$.

## The short interval and a hard bound

P.M78262 lines 43–51 and 101–112 give the shape of the
[triangular induction](ShortLifts.lean#L22-L46). At a fixed choice of
lower and upper local systems, suppose the stage predicate $S(k,j)$
holds along $k=0$. Its step takes
$S(k,j+1)$ and $S(k,j)$ to $S(k+1,j+1)$ for $k\le j<n$.
For example $S(2,2)$ needs both $S(1,2)$ and $S(1,1)$, which in turn
use all three entries $S(0,0), S(0,1), S(0,2)$. Induction on $k$
fills the triangle. The stage predicate and its two laws remain inputs.
The archived predicate involves equivariant families between the two
systems, control of exceptional primes and a further lifting property.

The extraction law on the diagonal $S(j,j)$ still requires a sample
$V$ with uniform residue choices of error $2J^{-5}$ and a pointwise bound

$$
|V(\omega)|\le D^{50+2(n-j)}+2.
$$

Take the [centered sample](FiniteBoxLaw.lean#L109-L119). Its absolute
value is at most $e^z$, and for $\Delta\le z\le30\Delta$ we have
$e^z\le D^{30}\le D^{50+2(n-j)}$. The
[box comparison](ResidueTests.lean#L53-L68) supplies its residue choices.
Thus [diagonal extraction](ShortLifts.lean#L61-L82) yields a candidate
with degree at most $L$, an excluded fraction at most $t^{-6}$, and
local error at most $t^{-6}$ for this sample.

## Why another integer sample can use the same excluded primes

An approximate box law allows rare values far outside the box. To
transfer the result from $V$ to an arbitrary qualifying sample $V'$,
[match the observations](BoxRenaming.lean#L43-L69) on a common finite
support by a permutation. This permutation extends to the whole product
space by leaving every coordinate outside the support unchanged.
Each sample differs from the box law by at most $J^{-5}$ on every event.
Hence one can choose a renaming $r$ with
$\Pr[V\circ r\ne V']\le 2J^{-5}$, as in P.M84161 lines 222–227.
Here $r$ is the inverse of the permutation acting on the candidate.

At each good prime choose $E_0$ for $V'$ with mismatch at most $2J^{-5}$.
Test against any eligible $E$ for $V'$. The
[two union bounds](SampleTransport.lean#L77-L107) give

$$
\Pr[E_0\ne (V\circ r)\bmod p^n]\le 4J^{-5}\le J^{-4},
\qquad
\Pr[E_0\ne E]\le 2J^{-5}+J^{-4}\le J^{-3},
$$

using $J\ge4$. The first inequality means $E_0\circ r^{-1}$ can be
tested against $V$. The assumed isometric action transfers that estimate
to $E_0$. The second inequality controls the distance between the two
local targets by the entropy estimate in P.M37473 lines 16–20, specialized
to $\delta=0$ and $\varrho=1$.

Indeed, set $\tau=J^{-3}$ and $N=\log(p^n)\le 11nt\le J$. The
[binary entropy bound](ResidueEntropy.lean#L18-L36) gives
$H(\tau)\le 2\sqrt\tau\le 2/J$ and $\tau N\le1/J$.
Admissibility gives $t^{b-1}\le l$ with $b=84n+94+\operatorname{orderCutoff}(2000,n)$. Thus $t^6\le l$. Since $3l^8\le J$ and $4\le l^2$, the
[distance increment](ResidueEntropy.lean#L83-L97) is at most

$$
4\sqrt{H(\tau)+\tau N}\le l^2\sqrt{3/J}\le l^{-2}\le l^{-1}\le t^{-6}.
$$

The same excluded primes still work. The total error is at most
$2t^{-6}$. The [action and entropy hypotheses](ResidueEntropy.lean#L99-L113)
remain geometric inputs. The arithmetic estimates above are proved in
the reading edition.

## The long interval and the remaining split law

The [outer induction](LiftRecurrence.lean#L112-L182) aims for error
$(5R^j-4)u$ and degree bound $\sigma jz+(2R^j-1)L$. At $j=0$ a
compatible origin suffices. At order $j+1$ the
[split law](LiftRecurrence.lean#L50-L56) of P.M54950 lines 129–136
uses two inputs for $z\ge30\Delta$. Put $q=\lfloor e^{z/2}\rfloor$.

| Order | Size | Source of the input |
| --- | --- | --- |
| $j+1$ | $z/2+\Delta$ | The shorter interval at the same order |
| $j$ | $z-\log q$ | The previous order |

The first size is at most $3z/5$. The second lies between $z/2$
and $z/2+1$, from [rounding the split point](LiftIteration.lean#L35-L46).
Consequently the interval can grow by a factor of $5/3$ per step.
[The depth estimate](LiftIteration.lean#L59-L75) says that
$r=\lfloor 2\log J+3\rfloor$ steps suffice to reach $2J$.

The split adds $4u$ to the sum of the input errors, and
$\sigma\log q+l^{219}$ to the sum of the degrees.
[The rounding calculation](LiftIteration.lean#L31-L33) bounds the extra
linear cost, beyond $\sigma(j+1)z$, by $\sigma n(\Delta+1)$.
Together with $l^{219}$ this fits inside $L$. Thus after $r$ steps
the error and the part of the degree beyond $\sigma(j+1)z$ are at most

$$
2t^{-6}+r(5R^j u),\qquad L+r(2R^jL).
$$

Using $r\le R-1$ and $2t^{-6}\le u$ gives the claimed budgets for
$j+1$. The growth assumption $5R^n\le\sqrt t$ and $l^{530}\le J$
also keep the split inputs within their caps $t^{-5}$ and $J^2/2$.

[The combined theorem](ResidueEntropy.lean#L130-L134) still assumes
the compatible origin, the triangular stage laws and extraction,
the action and entropy hypotheses, and the split law. In particular
the short interval proof uses the effect of the system choices in
P.M90697 lines 21–27 through its stage inputs. It does not construct
these systems. Source comparisons check projected statements with
these choices fixed. They do not identify the abstract stages with
the archived geometric objects.
