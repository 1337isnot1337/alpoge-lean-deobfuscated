# A finite atypical cover from finitely many optimal subvarieties

Why could there be finitely many covering pieces even if there are
infinitely many atypical components? Enlarge a component inside the
given subvariety, choosing the largest dimension at no higher defect.
That makes the enlargement optimal. Intersect the given subvariety with
the least special superset of the enlargement. Any strictly larger
subvariety of this intersection containing the enlargement would have
smaller defect, contradicting optimality. So the enlargement is a
component and is still atypical. Each original component lies in one
of these finitely many optimal components.

The teaching proof isolates those two arguments as separate lemmas.
It assumes finiteness of optimal subvarieties, along with the abstract
dimension and special-closure hypotheses. It is not a proof of
Zilber–Pink itself.

## Exact source and scope

[P.M41482 in project-zilber-pink](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zilber-pink/src/P/M41482.lean#L9-L74)
and [its project-01 copy](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-01/src/P/M41482.lean#L9-L74)
are byte-identical.

| Archive lines | Reading step |
|---|---|
| 9–14 | Any containing special set bounds the defect. |
| 16–32 | The least special superset attains that bound. |
| 48–62 | Greatest admissible dimension gives an optimal enlargement. |
| 63–74 | The least special closure makes the enlargement atypical. |
| 34–74, `w483806` | Select the finite covering family. |

[CheckSpecialDefectPrinciple.lean](CheckSpecialDefectPrinciple.lean)
compares the complete type with
[`special_defect_principle`](../Edition/P/Siegel/S/SpecialDefectPrinciple.lean#L40-L80).
It also checks the standard axiom allowlist, requires both factored
steps in the proof, and rejects dependencies on **any** declaration in
the reversible proof module, including private helpers.

## Narrow replay

Use the repository's pinned Lean 4.34.1 and Mathlib. With Mathlib
objects available, run from the repository root on a POSIX shell:

```sh
lake build +P.Siegel.S.SpecialDefectPrinciple
tmp="$(mktemp -d)"
mkdir -p "$tmp/ZilberPink"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  run_lean -o "$1/ZilberPink/SpecialDefectPrinciple.olean" ZilberPink/SpecialDefectPrinciple.lean
  run_lean ZilberPink/CheckSpecialDefectPrinciple.lean
' sh "$tmp"
```

This builds the four Edition modules on the original route:
`P.M41482 → P.M07519 → P.M64548 → P.M04243`, and the two teaching and
check files. It does not build the published Zilber–Pink entry.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49501683242) passed the type, axiom and proof dependency checks.
