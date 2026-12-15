# How can one choice of prime serve both abc and Roth?

For both arguments the prime has to avoid the divisors of a given nonzero
integer. It must also force certain polynomial expressions to vanish.
The useful feature is **uniformity**. The height threshold is fixed
before we see the point, its relations or the integer to avoid. Different
instances can produce different primes.

[Read the complete Lean argument](Check.lean). Both conclusions have the
published types, [rational abc](../../Edition/Statements/AbcInequalityRationals.lean)
and [Effective Roth](../../Edition/Statements/EffectiveRoth.lean).
Neither final proof module appears in the imports.

## Where the input comes from

The [selection step](Check.lean#L47-L54) follows project 11 of the
[Alpöge–Anonymous–Claude release](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html).
It uses three results from the renamed library.

| Original passage | What it supplies |
| --- | --- |
| P.M02305 | The [local estimate](../../Edition/P/PrimeSelection/A/AuxiliaryHeightEstimateAssembly.lean#L33) controls the auxiliary height. |
| P.M98521 | A [family of lifts](../../Edition/P/Arithmetic/P/PrimeParameterLiftFamily.lean#L70) realizes the required sizes. |
| P.M95433 | The [uniform bound](../../Edition/P/PrimeSelection/P/PrimeSelectionAndExplicitAbcBounds.lean#L22) combines these inputs. |

The [four equalities](Check.lean#L31-L43) let Lean check separately what
is quantified, which vanishing test is required, how the height envelope
is formed and which growth function it uses. Each proof is `rfl`, so
the translation preserves the numerical bound exactly.

## Where the arguments diverge

* For [abc](Check.lean#L57-L66), elimination gives a certificate. Applying
  the [radical estimate](../../RationalAbc/Membership.lean#L42) at the selected
  prime gives a lower bound for the radical above a cutoff. Choosing the
  cutoff in two ways yields the ordinary inequality and the
  [logarithmic gap with constants 12 and 78](../../RationalAbc/LogGap.lean#L19-L21).
* For [Roth](Check.lean#L69-L71), the proof needs only one family of instances.
  The [specialization](../../EffectiveRoth.lean#L168-L177) takes three
  coordinates, one relation and two factors per stage. The same height
  envelope controls both thresholds.

This proves both statements without additional hypotheses. The
[standalone reconstruction](../../RATIONAL_ABC.md) still has to supply
prime selection entirely in the teaching library.

## Reproduce the check

After [setting up Lean](../../Edition/README.md#lean-build-records), run

```sh
python3 scripts/check_examples.py Notes/SharedSelection --plan
lake env python3 scripts/check_examples.py Notes/SharedSelection
```

The proof is short, but a fresh build includes over 2,400 renamed modules.
The [audit](Check.lean#L74) rejects any axiom besides propositional
extensionality, classical choice and quotient soundness.
