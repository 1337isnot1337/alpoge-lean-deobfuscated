# A crowded window in an integer interval

Let `G` be a finite set of naturals in `[a,b)`. Split it by the quotient
label `(i-a)/W`, with `W > 0`. There are at most `(b-a)/W + 1` labels
(using integer division). If each carried at most `N-1` points, the
given cardinality could not fit. The quotient inequalities put the
large fiber in `[a+W*t, a+W*t+W)`. The proof uses direct finite
pigeonhole, avoiding the original union cover and contradiction.


| Archive | Reversible Edition | Adapted theorem |
|---|---|---|
| [P.M10770, 8–34][archive], `w180387` | [IntervalPigeonholeWindow, 13–39][reading], `ArithmeticResults.exists_window_with_many` | `ProgressionBoundsTeaching.existsWindowWithAtLeast` |

The original imports P.M18343, a module on arithmetic progression
products. None of those definitions are needed here. In the later
endpoint estimates the window is used with `W = 600` and `N = 30`
([square bound, line 75][square], [radical threshold, line 79][radical]).
This file does not prove either endpoint estimate.

## Replay on the upstream pin

Use a checkout with the repository's Lean 4.34.1 toolchain and Mathlib
revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. Place both Lean files
at the paths shown here and run the following from the checkout root:

```sh
# The original Edition chain has seven named modules and imports umbrella Mathlib.
# Skip the cache command if the Mathlib oleans are already present.
lake exe cache get Mathlib
lake build '+P.Consequences.I.IntervalPigeonholeWindow:olean'

lake env bash <<'SH'
set -eu
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mkdir -p "$out/ProgressionBounds"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o "$out/ProgressionBounds/IntervalPigeonhole.olean" \
  ProgressionBounds/IntervalPigeonhole.lean
lean -DwarningAsError=true ProgressionBounds/CheckIntervalPigeonhole.lean
SH
```

The comparison uses the actual reversible theorem, not a copied
signature. It checks the kernel types up to binder names, retains
implicit binder modes, accepts only the three standard axioms on both
sides, and rejects a transitive dependency on the original module in
the adapted proof. The checker uses private imports only for the two
proof modules whose bodies it needs to inspect. This does not build
the ReadingLibrary as a whole.

To check only the adapted proof, no Edition target or umbrella Mathlib
cache is needed:

```sh
lake exe cache get Mathlib.Combinatorics.Pigeonhole Mathlib.Order.Interval.Finset.Nat
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  ProgressionBounds/IntervalPigeonhole.lean
```

A limited Lean 4.35.0 smoke of the teaching file passed with warnings
as errors. A temporary fixture with the exact archived theorem body
and only its needed Mathlib imports matched the adapted type and
reported only `propext`, `Classical.choice` and `Quot.sound` on both sides.
This is not the pinned Edition comparison or the module-level isolation audit.

[archive]: https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-05/src/P/M10770.lean#L8-L34
[reading]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/049f0a524ebe5b2cfee5a151b061d8a2eaae54db/Edition/P/Consequences/I/IntervalPigeonholeWindow.lean#L13-L39
[square]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/049f0a524ebe5b2cfee5a151b061d8a2eaae54db/Edition/P/Consequences/P/ProgressionEndpointSquareBound.lean#L75
[radical]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/049f0a524ebe5b2cfee5a151b061d8a2eaae54db/Edition/P/Consequences/P/ProgressionEndpointRadicalThreshold.lean#L79

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49504854973) passed the exact type, standard-axiom and proof-dependency checks.
