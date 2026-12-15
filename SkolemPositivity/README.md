# Finite decision tests for recurrence classes

This first passage adapts the final theorem of project 03, P.M48845.
Original mathematics: Alpöge, Anonymous and Claude.

The input is an effective dichotomy for a given class predicate. For a valid
list satisfying that predicate for every nonempty class form in each residue, a bad class
has a negative term with class index between `K` and `K'`, and negative
terms arbitrarily far out. Writing an original index as `m = L*q + r`
puts the bounded witness in `[L*K, L*(K'+1)]`. The two tests use that
window differently. The global test inspects the prefix as well; the
ultimate test does not. Its reverse implication uses the late witnesses.

## Archive map

The [reversible draft](../Edition/P/Roth/D/DecisionFromClassDichotomy.lean)
provides the original statements and proofs. These are archive line numbers.

| Original lines | Reading |
| --- | --- |
| 42–60 | Existing `list_recurrence_sign_dichotomy`, reused without translation |
| 62–85 | The computable endpoints inside `decideNonnegativityFromClassWindows` |
| 92–114 and 119–147 | `SignCasesByResidue` and `certifyNonnegativeTail` factor out the shared residue argument |
| 87–147 | `windowCriteria` proves both range characterizations |
| 62–147 | `decideNonnegativityFromClassWindows : DichotomyImpliesDecision`, adapted from `w369983` |

Only the last row is a new public declaration. The other new declarations
are private helpers. The class dichotomy is still a hypothesis, and this
passage does not translate or prove the arithmetic estimates supplying it.

## Replay

From the repository root with the pinned Lean and Mathlib installed:

```sh
lake build +P.Roth.D.DecisionFromClassDichotomy
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/SkolemPositivity"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      -o "$dir/SkolemPositivity/DecisionsFromClassWindows.olean" \
      SkolemPositivity/DecisionsFromClassWindows.lean
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      SkolemPositivity/CheckDecisionsFromClassWindows.lean
  ' sh "$tmp"
)
python3 scripts/check.py
```

The check compares the entire public type by definitional equality and
reports the axioms. It also checks that the proof uses the list-level
dichotomy without calling the original final decision theorem. The
teaching module's build output is temporary; the default Lake target
and the recorded Edition builds are unchanged.
