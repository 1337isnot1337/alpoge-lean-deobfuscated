# Group a Skolem recurrence on one residue class

Original mathematics: Levent Alpöge, Anonymous and Claude (project 03).

Let $N$ be the order bound and $M$ the size bound. The
[residue-collapse statement](../../Edition/P/Roth/S/SkolemProblemSpecifications.lean#L98-L110)
takes $n\le N$ distinct nonzero bases $\alpha_i$ generating a number
field $K$ of degree at most $N!$. Each $P_i$ has degree less than $N$.
The bases and coefficients satisfy the stated integrality and house
bounds. Fix $L$ equal to `skolemResiduePeriod N` and $0\le r<L$.

Suppose the sum vanishes at $Lm+r$ for one $m$ **strictly past**
`levelBound A C N M`. Why must it vanish throughout that residue class,
including indices before the cutoff?

First take a positive exponent annihilating the roots of unity in $K$.
By monotonicity and the degree bound it is at most `torsionBound2 (N!)`.
Since $L$ is the factorial of this last number, the exponent divides $L$.
Thus $ζ^L=1$ for every root of unity $ζ$ in $K$.

Mathematically, for each common value `b = αᵢ^L`, the grouped
coefficient polynomial is the sum of `αᵢ^r Pᵢ(L T + r)` over the
indices with that common value. The grouping hypothesis supplies the
reindexed family after zero coefficient polynomials are dropped,
with nondegenerate bases, nonzero coefficient polynomials, the needed
degree and house bounds, and equality for every class index. The proof
assumes this grouping result.

If no coefficient polynomial survives, the finite sum is zero at
any index. Otherwise the surviving count $n'$ satisfies
$0<n'\le n\le N$. Thus `N > 0` and the grouped coefficient radius is
at least one. Transfer the assumed late zero using the grouping
equality, then apply
[the nonempty cutoff](../SkolemClassIndexCutoff/Proof.lean).

## Source and verification

| Project-03 source | Reading step |
| --- | --- |
| `P.M28172` 10–16 | The torsion budget grows with the field-degree bound |
| `P.M28172` 27–33; `P.M67970` 62–67 | The residue period kills each root of unity |
| `P.M28172` 34–38; `P.M75280` 81–90 | Call the original grouping hypothesis and handle the empty sum |
| `P.M28172` 39–45 | Obtain positive order and radius at least one, then hand the nonempty case to the existing cutoff |
| `P.M75280` 92–104; `P.M28172` 25–86 | Exact original residue-collapse implication |

Both historical integer-root and house-height premise arrows
remain in the statement. The reused nonempty cutoff supplies their
needed instances. The original arithmetic bounds and grouping
premises remain explicit. This is the collapse on a single class,
not the order induction, computability or the final Skolem theorem.

```sh
lake env python3 scripts/check_examples.py Notes/SkolemResidueGrouping
```

The check compares directly with the unchanged reversible Edition
theorem and the shared definitions. It requires the actual torsion
theorem and nonempty cutoff, and excludes use of the original
whole-assembly theorem in the reading proof. No archived Lean fixture
is needed. The maximal direct original closure is 13 Edition modules,
including the comparison module itself.
