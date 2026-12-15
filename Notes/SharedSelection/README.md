# How does one prime-selection bound serve abc, Roth and the Subspace Theorem?

The three proofs share a height bound. They can choose different primes.
The order matters here. First fix the height threshold using only the size
parameters. Then specify the point, its polynomial relations and a nonzero
integer whose prime divisors must be avoided. The selection theorem
produces a prime and a lift with the required vanishing properties.

[Follow the Lean proof](Check.lean). It imports the three published
statements and proves each of them using the teaching arguments. None
of the three final proof modules occurs in its imports.

## Where the input comes from

The [selection step](Check.lean#L49-L56) follows project 11 of the
[Alpöge–Anonymous–Claude release](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html).
It uses three results from the renamed library.

| Original passage | What it supplies |
| --- | --- |
| P.M02305 | The [local estimate](../../Edition/P/PrimeSelection/A/AuxiliaryHeightEstimateAssembly.lean#L33) controls the auxiliary height. |
| P.M98521 | A [family of lifts](../../Edition/P/Arithmetic/P/PrimeParameterLiftFamily.lean#L70) realizes the required sizes. |
| P.M95433 | The [uniform bound](../../Edition/P/PrimeSelection/P/PrimeSelectionAndExplicitAbcBounds.lean#L22) combines these inputs. |

The [four equalities](Check.lean#L33-L45) let Lean check separately what
is quantified, which vanishing test is required, how the height envelope
is formed and which growth function it uses. Each proof is `rfl`, so
the translation preserves the numerical bound exactly.

## Where the arguments diverge

* For [abc](Check.lean#L59-L68), elimination gives a certificate. Applying
  the [radical estimate](../../RationalAbc/Membership.lean#L42) at the selected
  prime gives a lower bound for the radical above a cutoff. Choosing the
  cutoff in two ways yields the ordinary inequality and the
  [logarithmic gap with constants 12 and 78](../../RationalAbc/LogGap.lean#L19-L21).
* For [Roth](Check.lean#L71-L72), the proof needs only one family of instances.
  The [specialization](../../EffectiveRoth.lean#L168-L177) takes three
  coordinates, one relation and two factors per stage. The same height
  envelope controls both thresholds.
* For the [Subspace Theorem](Check.lean#L76-L77), the
  [specialization](../../EffectiveSubspace/Assembly.lean#L104-L112) sets
  both size parameters to `k`. The proof checks that the Subspace cutoff
  dominates each required threshold. It then
  [combines the estimates](../../EffectiveSubspace/Assembly.lean#L569-L603)
  and supplies [elimination](../../EffectiveSubspace.lean#L79-L85).

All three conclusions hold without additional hypotheses. The
[standalone reconstruction](../../RATIONAL_ABC.md) still has to supply
prime selection entirely in the teaching library.

## Reproduce the check

After [setting up Lean](../../Edition/README.md#lean-build-records), run

```sh
python3 scripts/check_examples.py Notes/SharedSelection --plan
lake env python3 scripts/check_examples.py Notes/SharedSelection
```

The proof draws on 2,488 renamed implementation modules and the published
statements of [abc](../../Edition/Statements/AbcInequalityRationals.lean),
[Roth](../../Edition/Statements/EffectiveRoth.lean) and
[Subspace](../../Edition/Statements/EffectiveSubspace.lean).
The [audit](Check.lean#L81-L92) rejects any axiom besides propositional
extensionality, classical choice and quotient soundness.
