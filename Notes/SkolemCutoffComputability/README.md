# Computing the period and the two Skolem cutoffs

Original mathematics: Levent Alpöge, Anonymous and Claude.

The period $L(N)$ depends only on the order $N$. The two cutoffs
also use a size bound $M$ and two computable functions
$A:\mathbb{N}^3\to\mathbb{N}$ and $C:\mathbb{N}^2\to\mathbb{N}$.
Lean takes the arguments of each function as one tuple when stating
computability. The conclusion supplies computability of the period on
$\mathbb{N}$ and both cutoffs on $\mathbb{N}^2$.

The proof computes the bounds from these inputs. Their arithmetic
validity and eventual periodicity of the zero predicate are separate results.

A bounded sum is a recursion on its length. Start at zero and add the
next entry. Run this recursion twice to sum over a rectangle. At order
$N$ the rows run from $0$ through $N$ and the columns from $0$ through
$N!$. The two sums use entries $A(i,N,d)$ and $C(i,d)$ respectively.
Neither function needs to be monotone. The archive writes out the sums
separately. The teaching proof [shares the recursion](Proof.lean#L66-L76)
through `computableRectangleSum`.

Write $L(q)$ for the residue period of order $q$ and $T(q,M)$ for
the class-index bound `levelBound A C q M`. The whole-sequence
periodicity cutoff is

$$
  N + \sum_{q=0}^N L(q)\bigl(T(q,M)+1\bigr).
$$

Each summand uses its own order $q$. The search cutoff adds $L(N)$. Whether these numbers
suffice for a particular recurrence is proved separately in the
[bounded decision route](../../SkolemZero/ReadableBoundedDecisionRoute.md).

## Source and replay

[Project-03 P.M99389](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L11-L143) supplies the exact
computability result, with the definitions of the cutoffs unchanged
from [P.M40951:26–49](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M40951.lean#L26-L49). The [reversible
comparator](../../Edition/P/Roth/S/SkolemPeriodAndBoundComputability.lean)
is imported only by [Check.lean](Check.lean).

| Archive passage | Reading step |
| --- | --- |
| [P.M99389:43–54](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L43-L54), `w540486` | `computableSumOverRange` |
| [P.M99389:55–83](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L55-L83), `w980719`, `w038771`, `w352400` | Torsion bound inside `computeResiduePeriod`, then `computeCoefficientRadius` |
| [P.M99389:85–119](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L85-L119), `w316424`, `w111084`, `w479594` | The two sums and the class-index cutoff |
| [P.M99389:121–143](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M99389.lean#L121-L143), `w982845`, `w297355`, `w969478` | Sum over possible orders, add one period, and return all three outputs |

The check compares nine full types and their binder modes, checks the
standard axioms, and requires the actual shared fold and output stages
in the adapted proof. It rejects dependencies on the original proof.

```sh
python3 scripts/check_examples.py Notes/SkolemCutoffComputability --plan
lake env python3 scripts/check_examples.py Notes/SkolemCutoffComputability
```
