# Newton lifting of a simple root

Suppose `f(a₀) ∈ I`, the derivative at `a₀` is a unit modulo `I`, and the
commutative ring is `I`-adically complete. The quotient need not be a field:
a nonzero derivative modulo `I` is not enough. Completeness puts `I` in the
Jacobson radical, so the unit derivative lifts to a unit in the ring.

With the Newton displacement `δ = -f(b)/f'(b)`, the constant and linear
terms in `f(b+δ)` cancel. Only a multiple of `δ²` remains. So if `f(b)`
is in `I^k`, the new residual is in `I^(2k)`. For example, in the
5-adic integers with `I=(5)`, take `f(X)=X²-6` and `a₀=1`. The first
step is `1 + 5/2 = 7/2`, and the residual improves from `-5` to
`25/4`. The Lean proof tracks one extra ideal power per step to construct
the limit. Separatedness then makes its residual exactly zero, and it
has the original residue class.

The source is
[project-09 P.M26899, lines 8–90](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-09/src/P/M26899.lean#L8-L90).
Its caller in
[P.M60107, lines 9–50](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-09/src/P/M60107.lean#L9-L50)
uses it to obtain a root in multivariate formal power series with the
prescribed constant coefficient. This packet deals only with the
local lifting step, not the height argument that uses these series.

The proof uses Mathlib's
[quadratic Taylor formula](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Algebra/Polynomial/Taylor.lean#L163-L171).
It does not invoke Mathlib's completed Henselian-ring instance.
[Check.lean](Check.lean) checks the full type against the
[Edition theorem](../Edition/P/Arithmetic/A/AdicSimpleRootLifting.lean#L13-L16),
checks the axioms, and rejects delegation to either existing lifting proof.

## Narrow replay

With the repository's pinned Lean 4.34.1 and Mathlib cache available,
run from the repository root:

```sh
lake build +P.Arithmetic.A.AdicSimpleRootLifting
tmp="$(mktemp -d)"
mkdir -p "$tmp/AdicRootLifting"
lake env sh -ec '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  run_lean() { lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 "$@"; }
  run_lean -o "$1/AdicRootLifting/Newton.olean" AdicRootLifting/Newton.lean
  run_lean AdicRootLifting/Check.lean
' sh "$tmp"
```

Only the checker imports the Edition. Neither command builds the
published height statement.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49508952038) passed the exact type, standard axioms, both proof-isolation guards and the Newton/completeness milestones.
