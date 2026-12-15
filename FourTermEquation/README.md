# Four-term equation: split one summand

The proof replaces a missing fourth term by transforming a three-term
relation `t + u + v = 0` into `(2*t, -t, u, v)`. If `t` is nonzero and
different from each of `u,v`, the three pairs meeting the first entry
have sums `t`, `t-v` and `t-u`. Every other unordered pair is the
complement of one of these. In a zero-sum quadruple, complementary
pair sums are negatives of each other. This replaces the original
ordered-pair tactic search by one reusable complement argument.

The downstream [height reduction, P.M08018:150–165](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-12/src/P/M08018.lean#L150-L165)
uses the construction to duplicate a base while replacing its coefficient
by `(2c_a,-c_a)`. The nonzero and distinctness assumptions are unchanged.
This passage is not the height estimate or the argument for finding the
term `t` in an input tuple.

## Exact source receipt

[MIT project 12](https://math.mit.edu/~drew/alpoge-anon-claude/project-12/index.html),
archive part 11. Both pinned mirror files match the source inventory.

| Source lines | Archive declaration | Full-file SHA-256 |
| --- | --- | --- |
| [P.M68112:21–22](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-12/src/P/M68112.lean#L21-L22) | `w439130.w559789.v774258`, supporting definition | `5314950e5dc8ae950621f4f64f1c9a89ec850e46e03bdc1a14e50e04daf63cfa` |
| [P.M08018:122–136](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-12/src/P/M08018.lean#L122-L136) | `w439130.w242815.w502001.w814917` | `659db272a262758a352c31e2cb720ee287efb9b9b532686c46dfcf7ad6e9042e` |


The [reversible proof](../Edition/P/Arithmetic/A/AckermannHeightBoundThreeTerms.lean#L128-L142)
uses the same characteristic-zero field, nonzero terms, zero-sum relation, and
two disequalities. The teaching file imports only the Mathlib results it uses.

## Narrow replay

From the repository root with its pinned Lean 4.34.1 and warm Mathlib objects:

```sh
lake build '+P.Arithmetic.A.AckermannHeightBoundThreeTerms:olean'
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mkdir -p "$tmp/FourTermEquation"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  strict_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  strict_lean -o "$1/FourTermEquation/SplitZeroSum.olean" FourTermEquation/SplitZeroSum.lean
  strict_lean FourTermEquation/CheckSplitZeroSum.lean
' sh "$tmp"
```

The checker compares the original predicate by definitional equality, the
entire statement by `rfl`, and the proof's standard axioms and independence
from the original theorem. This builds a single Edition target for comparison
(25 Edition modules in its closure), not the overall height theorem.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49505553697) passed the exact type, standard-axiom and proof-dependency checks.
