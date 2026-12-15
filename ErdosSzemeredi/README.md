# Finite probability and entropy in the Erdős–Szemerédi argument

The two passages use the archive's same finite-distribution model.

- **Conditional copy marginals.** On a common observation fibre of mass `m`, a pair has weight `w(a) * w(b) / m`. Cancelling the fibre mass recovers the first marginal. If the fibre mass is zero, the atom's weight is zero. Swapping the pair gives the second marginal.
- **Conditional cross-entropy.** A predictor constant on each observation fibre may have total mass at most one on its possible outcomes. The expected log loss still bounds conditional entropy. The proof applies `log t ≤ t - 1` on positive-weight atoms; its correction term cancels inside each outcome cell and is bounded by the observation-fibre mass.

## Source and use

| Original project-03 declaration | Teaching declaration |
| --- | --- |
| `P.M90108` 55–83, `w647791` | `ErdosSzemerediTeaching.firstMarginalOfConditionalCopies` |
| `P.M90108` 85–101, `w464647` | `ErdosSzemerediTeaching.secondMarginalOfConditionalCopies` |
| `P.M96991` 36–99, `w980674` | `ErdosSzemerediTeaching.conditionalEntropyLeExpectedLogLoss` |

The three public theorem types are unchanged. Some steps of `P.M96991` 13–34 are adapted as private helpers. The rest of both source modules and the published sum–product estimate are out of scope.

The original sources are in [MIT archive part 5](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part5of14.tar.gz), under `Arithmetic/project-03/src/P/`: `M90108.lean` (SHA-256 `a52e793088a65a74f7acaf77d6c2a56f2c6d80e56f38e44c4d32a50d6d1746c8`) and `M96991.lean` (SHA-256 `fd8a904c3472d9791dd3a091aa198838a349222dab8311e3c6c633a9497eafc7`). The [marginal proofs](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/97915c40ea3f457f9a1da600094ed54aa7c50021/Edition/P/Consequences/E/EntropyLawsAndCouplingMarginals.lean#L60-L106) and [cross-entropy proof](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/97915c40ea3f457f9a1da600094ed54aa7c50021/Edition/P/Consequences/C/ConditionalEntropyCrossEntropyBound.lean#L19-L105) remain unchanged in the reversible edition.

Both teaching files import just the mirror of `P.M77800` for the exact existing definitions. Its direct archive dependencies are `P.M81064` and `P.M51105`, each of which imports Mathlib but no other archive modules.

- `P.M81953` 26–31 uses the first marginal at the always-true event to normalize the coupled distribution. `P.M99423` 147–150 uses the second marginal to transport a joint law, and thus conditional entropy, back to the original distribution.
- `P.M58859` 38–44 builds a predictor with weight `1 - κ` at a conditional mode; the call at 71 bounds conditional entropy by that predictor's expected loss in the low-disagreement argument.

## Combined replay

Use the repository's pinned Lean `v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the reading-edition checkout root, with the packet extracted separately:

```sh
packet="$PWD"
test "$(cat lean-toolchain)" = 'leanprover/lean4:v4.34.1'
lake build +P.Consequences.E.EntropyLawsAndCouplingMarginals \
  +P.Consequences.C.ConditionalEntropyCrossEntropyBound
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/ErdosSzemeredi"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  cd "$2"
  for name in EntropyProofAudit ConditionalCopyMarginals ConditionalCrossEntropy; do
    lean -o "$1/ErdosSzemeredi/$name.olean" "ErdosSzemeredi/$name.lean"
  done
  lean ErdosSzemeredi/CheckConditionalCopyMarginals.lean
  lean ErdosSzemeredi/CheckConditionalCrossEntropy.lean
' sh "$out" "$packet"
```

The checkers compare each complete type by `rfl` and reject axioms outside `propext`, `Classical.choice`, and `Quot.sound`. They traverse theorem dependencies and reject both reversible proof modules from each teaching module's transitive import closure, so an intermediary import cannot conceal reuse.

The teaching proofs previously passed focused checks on cached Lean `v4.35.0` and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` using the exact relevant definition bodies and unchanged comparison declarations. All three complete types and standard axiom lists were confirmed.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49504473253) passed the exact type comparisons, standard-axiom audit, and proof-dependency checks.
