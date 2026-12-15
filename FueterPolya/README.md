# A radical bound implies injectivity of weighted odd powers

This adaptation explains ten theorems in project 03, module `P.M15143`,
from the [archive][] by Alpöge, Anonymous and Claude. It keeps
the [reversible reading edition][mirror] unchanged.

The conclusion is that `(x,y) ↦ x^n + 3*y^n` is injective on rational
pairs for odd `n > 24 + 2*A` **assuming** `PrimitiveSumRadicalBound A`.
This passage neither proves that bound nor specializes the result to
the later tower cutoff.

| Archive lines | Teaching module | Main idea |
| --- | --- | --- |
| 8–65 | `Valuations` | Rule out a nonzero power equaling three times another via the 3-adic valuation; a vanishing proper subsum and its complement would each need at least two terms. |
| 67–203 | `PrimitiveBound` | Normalize the weighted powers by a gcd dividing 3; bound the radical by three times the fourth power of the largest base. |
| 205–300 | `CollisionCases` | Treat all four zero-coordinate cases with one three-term argument; in the four-term case, rule out the three pairs containing the first term. |
| 302–360 | `RationalInjection` | First divide out the gcd of integer coordinates, then clear the four rational denominators; both passages use homogeneity. |

The proof gets its predicates and supporting facts from
`P.Arithmetic.R.RationalPolynomialBijectionReductions` (archive `P.M89084`).
The checker separately imports `P.Arithmetic.I.InjectivityFromRadicalBounds`
(archive `P.M15143`) to compare statements and audit proof dependencies. Neither the checker nor the teaching modules replace the
archive.

[mirror]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/e8ce989f6900c425d5b8cb79a92552e5a9976729/Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean
[archive]: https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html

## Replay and source inventory

From the repository root with its pinned Lean 4.34.1 and Mathlib:

```sh
lake build +P.Arithmetic.I.InjectivityFromRadicalBounds
(
  tmp=$(mktemp -d)
  trap 'rm -rf -- "$tmp"' EXIT
  mkdir -p "$tmp/FueterPolya"
  lake env sh -ec '
    dir=$1
    export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
    for name in Valuations PrimitiveBound CollisionCases RationalInjection; do
      lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
        -o "$dir/FueterPolya/$name.olean" "FueterPolya/$name.lean"
    done
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
      FueterPolya/CheckInjectivity.lean
  ' sh "$tmp"
)
python3 scripts/check.py
```

[The contributor’s replay at `ea4e0c0`](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49499254181) checked all ten types by definitional equality, audited the axioms and found no dependence on the ten named original theorems. The project-03 and project-05 archive copies of `P.M15143` share SHA-256 `529ee085adb94c2f66f67892eb3d9a13d2374598b253cc03ccbf151628865e5f`.
