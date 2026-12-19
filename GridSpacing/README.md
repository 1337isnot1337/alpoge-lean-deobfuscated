# Why rounding the grid size costs at most one power of x

Original mathematics by Alpöge, Anonymous and Claude, project-zeros,
P.M36205 line 13 (`w870789`) and lines 15–44 (`w713584`).

For a = x^h and L = log x, let N = ⌈aL⌉. The spacing is L/N.
Once x > 1 and L ≥ 1, the entire rounding argument is

    aL ≤ N ≤ aL + 1 ≤ a(x − 1) + 1 ≤ ax.

The last two inequalities use log x ≤ x − 1 and a ≥ 1. In particular,
N is positive. Dividing L by the two extremes gives

    1/(ax) ≤ L/(ax) ≤ L/N ≤ 1/a.

For example, x = 4 and h = 1 give N = 6. The spacing log(4)/6 is
between 1/16 and 1/4. For any fixed b > 0, the upper bound x^(−h)
eventually falls below b because h > 0.

[Layered correlation assembly](../Edition/P/Zeta/L/LayeredCorrelationAssembly.lean#L69) uses b = min(β₁/2, 1/50), so one threshold enforces both restrictions.

The original proof uses eventual domination of 2aL by ax. Here the
pointwise rounding lemma works even at a = 1, L = 1. Only the final
choice of sufficiently large x uses limits.

## Replay from the repository root

```sh
lake build +P.Zeta.E.EventualScaleInequalities
mkdir -p .lake/build/lib/lean/GridSpacing
lake env lean -o .lake/build/lib/lean/GridSpacing/Bounds.olean GridSpacing/Bounds.lean
lake env lean GridSpacing/Check.lean
```

The proof imports only Mathlib. The checker imports the renamed module
separately, compares the spacing definition and all six conclusions by
definitional equality, and checks the axioms of the resulting theorem.
