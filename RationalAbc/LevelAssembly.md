# From one lift per level to one lift per coordinate

Fix a size window, a coordinate $j\in\operatorname{Fin}(n)$ and an integer sample $L$.
[The assembly theorem](LevelAssembly.lean#L101-L180) follows P.M27798 lines 80–152.
It constructs one global element $y$, an exceptional set of natural numbers and an error
$e_p\ge 0$ for **each prime**. The same $e_p$ enters both the height inequality and
the local approximation. This lets [the later pruning argument](SizeLifts.lean#L204-L269)
turn a height budget into a count of bad primes.

## What is given at one level

Write $\eta=t^{-2}$, $u_l=l(1-\eta/4)$ and
$d=\log((1+\eta/2)/(1-\eta/4))$. Each $u_l$ lies between zero and $t^b$.
The coordinate $j$ is numbered from zero. Set $a=(1+3/\sqrt t)(j+1)$.
For each $l$ the [single lift](LevelAssembly.lean#L68-L83) has mean zero,
is bounded at radius $t+2$, and has degree at most $a u_l d z+t^C$.
Outside at most $t^{-5}N$ exceptional integers, with $N$ the prime count in
$[J^{10},2J^{10}]$, the reduction at a prime in that interval is within
$2t^{-5}$ of the local combination for the basis weight at $(l,j)$.
This conclusion requires a uniform residue modulo $p^n$ whose probability of
disagreement with $L$ modulo $p^n$ is at most $J^{-4}$.

The [box test](FiniteBoxLaw.lean#L20-L58) has a different tolerance, $J^{-5}$.
For every integer event it compares the law of $L$ with the uniform law on
$[-\lfloor e^z\rfloor,\lfloor e^z\rfloor]$. A finite-coordinate event has
the same probability as its count divided by the number of coordinate assignments
(P.M17797 lines 116–124). For $z\ge 0$, subtracting $\lfloor e^z\rfloor$
from the uniform representative modulo $2\lfloor e^z\rfloor+1$ gives that
[law exactly](FiniteBoxLaw.lean#L76-L106), at any copy index.
For example, if $e^z=2$, the five representatives yield $-2,-1,0,1,2$.
The event of being even has probability $3/5$ and the box discrepancy is zero.
Reduction modulo two is still biased. That explains the separate mismatch test.

P.M27798 lines 26–34 use finite counts for the mismatch as well.
[Common support](FiniteBoxLaw.lean#L121-L126) puts the two local maps on one finite set
before the count is taken. The reading uses the resulting full-space probability.
The original also specifies the filtration at the two endpoints of the radius.
At lines 62–64 antitonicity gives the boundedness used here. The converse would
need care since P.M26432 lines 33–35 require the bottom value only strictly above
the upper endpoint.

## Where the powers come from

1. [Scale and round](LiftAddition.lean#L78-L90) by $u_l$. A good offset in $[0,1)$
   preserves the degree upper bound after scaling (P.M45441 lines 39–48).
   Shifting back and rounding each cost at most one in distance. Thus a rounded
   level has absolute mean at most two, degree at most $a u_l^2 d z+t^b t^C$,
   and step bound at most $\lceil t^b(t+2)\rceil+1$.
2. [Add the rounded levels](LiftAddition.lean#L113-L161) in a specified order.
   There are at most $2t^2$ terms. The [step calculation](LevelAssembly.lean#L38-L50)
   allows radius $R=\lfloor t^{b+5}\rfloor$ throughout. Each binary addition
   contributes a nonnegative defect at $p$. Their sum is $e_p$.
   The [binary height bound](LiftAddition.lean#L93-L107) charges at most
   $2c_0 R^2$ per step **including** the weighted defect on any finite test set
   of primes. The local distance caused by a single addition is at most
   $\sqrt{8R e_p}$ by P.M45441 lines 114–116.
3. Summing gives $|\operatorname{mean}(y)|\le 4t^2$. The coefficient of $az$
   in the degree budget is $\kappa=\sum_l u_l^2d$. The remaining degree budget
   is $2t^2(t^b t^C+2c_0(t^{b+5})^2)$. A union bound costs at most $2t^{-3}N$
   exceptional integers. For a good prime the distance to the collapsed family
   is at most $2t^2(2+t^b(2t^{-5})+\sqrt{8t^{b+5}e_p})$.
   No independence of the bad sets is needed.

## Which assumptions remain

[The canonical specialization](LevelAssembly.lean#L183-L200) retains the mean bound
and the range $t^2\le z\le2J$ of P.M36416 lines 28–30. The version used by
the size construction drops the mean bound and works for $0\le z$ and $Ct\le z\le2J$.

[Geometry](LiftAddition.lean#L20-L73) lists the operations and laws needed to read
P.M61577 over an abstract arithmetic model. [The common system](LevelSystems.lean#L38-L83)
uses one collection of local combinations for the first family and its lifts,
as in P.M27798 lines 43–45. It assumes access to that collection through
the abstract level predicate. [The interpretation of the family predicate](LevelSystems.lean#L23-L34)
works in both directions so the shear rule can also be recovered for an existing
size witness. These are hypotheses. Constructing the concrete arithmetic model,
the individual lifts and the remaining exchange input is separate work.

The source comparison replays the finite-coordinate test, the two numerical
lemmas of P.M48730 lines 117–137 and all four declarations of P.M61577
over the stated operations. It checks both directions of the sum and lift record
translations and tests the projected conclusion of P.M36416 lines 28–30.
It does not establish an equivalence of the complete original arithmetic model
with these projections.
