# How the exponent gap absorbs logarithms

Original mathematics by Alpöge, Anonymous and Claude. The [teaching proof](Bounds.lean)
imports only Mathlib. The [checker](Check.lean) imports the renamed modules separately.

For p < q, divide the target growth rate into two factors, xᵖ and x^(q − p).
The second factor grows faster than any fixed power of log x. Mathlib expresses
this as a little-o estimate. Multiplication by a constant preserves little-o,
so taking the bound with tolerance 1 gives

    |C · (log x)^k| ≤ x^(q − p)

for all sufficiently large positive x. The absolute value handles either sign
of C. Multiplying by the nonnegative first factor gives the required bound.

| Original declaration | Teaching proof | Substitution |
| --- | --- | --- |
| P.M12326, lines 12–32, `w743103` | `absorbLogPower` | General estimate |
| P.M12326, lines 34–37, `w379004` | `absorbLog` | p = 0, k = 1 |
| P.M92776, lines 8–26, `w249988` | `scaledLogPower` | C = D^c, p = 0, q = 1, k = c |

Both modules occur in project-zeros. Project-zilber-pink also uses P.M92776.
The last row uses the fact that natural numbers tend to infinity when cast
to the reals. Expanding (D · log m)^c works even for c = 0, when the bound
reduces to 1 ≤ m eventually.

## Replay from the repository root

```sh
lake build +P.Zeta.P.PowerBeatsLogEventually +P.ZeroEstimates.L.LogPowerEventualLinearBound
mkdir -p .lake/build/lib/lean/LogGrowth
lake env lean -o .lake/build/lib/lean/LogGrowth/Bounds.olean LogGrowth/Bounds.lean
lake env lean LogGrowth/Check.lean
```

The checker compares all three types by definitional equality, checks their
axioms and verifies that both special cases use the shared estimate.
