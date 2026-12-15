# How the Skolem periods survive a drop in recurrence order

Write $L(q)$ for the period at order $q$ and $T(q,M)$ for the level
bound at size $M$. The whole-sequence cutoff contains a separate term
$N$ in addition to the sum.

$$
B(N,M)=\sum_{q=0}^{N}L(q)\bigl(T(q,M)+1\bigr)+N.
$$

At order zero the recurrence vanishes. At order $N+1$ there are two cases.

* **The last coefficient vanishes.** Drop the first sequence value and use
  the order-$N$ result. Restricting the coefficients and the initial data
  preserves the bound $M$. Since $B(N+1,M)\ge B(N,M)+1$, moving both
  indices back one step leaves them strictly past the smaller cutoff.
  The extra one comes from the final $+N$ in the formula. The old period
  divides the new one, so we can reduce the congruence to the smaller
  modulus and cancel the shift.
* **The last coefficient is nonzero.** The new summand
  $L(N+1)(T(N+1,M)+1)$ is exactly the cutoff required by the
  nonzero-last criterion. The full cutoff is at least that large.

The proof obtains a positive period at every order. For indices strictly
past the cutoff in the same residue class, either both sequence values
vanish or neither does. Their values can still differ.

The [proof](Proof.lean) retains both archived hypotheses: the
[trailing-zero shift](../../SkolemZero/TrailingZeroShift.lean) and the
nonzero-last periodicity criterion. The latter is the output of
[project-03 P.M50225](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M50225.lean#L20-L71),
which moves the class-index argument back to whole-sequence indices.
This step supplies neither arithmetic bound and does not assemble the
entire Skolem decision procedure.

| Archive declaration | Teaching proof |
| --- | --- |
| [P.M55575:9–15](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55575.lean#L9-L15), `w807252` | `torsionBoundNondecreasing` |
| [P.M55575:17–41](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M55575.lean#L17-L41), `w306507` | `periodicZerosAtEveryOrder` |

[Proof.lean](Proof.lean) shares the published recurrence and cutoff
definitions; it does not import the original induction. The
[checker](Check.lean) imports that one reversible [reading-edition
module](../../Edition/P/Roth/R/RecurrenceZeroBoundInduction.lean),
compares both complete theorem types with their original proofs, and
checks the axiom and proof dependencies. Its dependency check allows
only the named shared reading-edition definitions, not an archived
theorem. The later
[P.M85133 assembly](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M85133.lean#L27-L60)
uses this order induction in all five branches.

## Replay

From the repository root with its pinned Lean and Mathlib:

```sh
python3 scripts/check_examples.py Notes/SkolemOrderInduction --plan
lake env python3 scripts/check_examples.py Notes/SkolemOrderInduction
```

The comparison builds the original induction and its small project
import closure. Two statement-data modules in that closure import
`Mathlib`, so having the pinned Mathlib cache is useful. This is not a
build of the complete original Skolem statement.
