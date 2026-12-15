# Filling removable singularities in an integer power product

[The Artin holomorphy guide](../Guides/ArtinHolomorphy.md#filling-in-the-removable-singularities)
traces how a weighted order inequality is obtained. This teaching proof
starts **after** that inequality. It does not derive it for Artin factors.

The right half-plane hypothesis gives each entire factor a nonzero value
at $2$, ruling out infinite order by the identity principle. An integer
power multiplies the order by its signed exponent. Nonnegative total order
then makes the product's meromorphic normal form analytic at every point.
The normal form agrees with the raw product where every factor is nonzero.
At a zero of a factor the raw value can be wrong: $z z^{-1}$ evaluates
to $0$ at zero in Lean, but its analytic extension is $1$.

Source: published archive, project-zeros,
[P.M30959](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html),
lines 15–58 (`w725925`). The [reversible proof](../Edition/P/Zeta/E/EntireIntegerPowerProduct.lean)
names it `exists_entire_prod_zpow`. The theorem type is unchanged;
the rewrite exposes the identity-principle, signed-order, and normal-form steps.

## Replay

At the repository root, with the pinned Lean and Mathlib installed:

```sh
python3 scripts/edition.py --line project-zeros P.M30959 15
lake build +P.Zeta.E.EntireIntegerPowerProduct
objects=$(mktemp -d)
mkdir -p "$objects/ArtinHolomorphy"
lake env bash -c '
  set -eu
  objects=$1
  export LEAN_PATH="$objects${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3)
  lean "${flags[@]}" -o "$objects/ArtinHolomorphy/IntegerPowerProduct.olean" \
    ArtinHolomorphy/IntegerPowerProduct.lean
  lean "${flags[@]}" ArtinHolomorphy/CheckIntegerPowerProduct.lean
' bash "$objects"
python3 scripts/check.py
```

The checker limits direct teaching imports to Mathlib and Lean’s `Init`.
It compares the full types by definitional equality, audits the exact
three standard axioms for both proofs, and rejects transitive dependencies
on any declaration from the original proof module. The source checks do not run Lean.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49500373042) passed the exact type and dependency check.
