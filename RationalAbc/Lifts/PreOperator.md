# Splitting off one digit

[PreOperator.lean](PreOperator.lean) follows a recurring step in project 11.
An operator at level `j` takes a map with values in `ZMod (p ^ j)` and
returns a point of a metric cone. To handle one extra digit, evaluate the
old operator on the tail and add a scaled contribution from the low digit.

## Two ways to shorten an input

Take the residue of 47 modulo $5^3$. Its base-five digits are $142$.
Splitting off the low digit gives $2$ and the tail $9$, since
$47 = 2 + 5\cdot9$. Truncating first modulo $5^2$ gives $22$.
Its low digit is still $2$, and its tail is $4 = 9 \bmod 5$.

For any nonzero `p`, `digitEquiv` proves the bijection by giving the
inverse `joinDigits a b`. Its representative `a.val + p * b.val` is
strictly below `p ^ (j + 1)`, so reduction loses nothing. The key
calculation for truncation, with `m = p ^ j`, is

```text
n % (p * m) = n % p + p * (n / p % m).
```

Thus reducing the input at the top leaves its low digit alone and
reduces its tail one level lower. These two equalities prove
`liftLevel_preShift` for **every** scale, without any uniformity or
independence law. Its statement takes a model to supply the reference map.

* `P.M07926:18–20` defines reduction, indexed digits and the tail.
  `lowDigit_eq_digit_zero` simplifies the indexed formula at zero.
  The representative calculations correspond to `P.M07926:29–32`.
  The archive proves injectivity and counts elements in `P.M07926:46–51`,
  `P.M07926:97–99` and `P.M07926:108–109`. The explicit inverse and
  `mod_digit_decomposition` are additions here.
* `P.M07926:76–77` and `P.M31879:60–62` give the two truncation identities
  in more general indices. `P.M73510:16` and `P.M73510:22–23` define the
  operator type, change of level and unit shift. We specialize the change
  of level to one step. `P.M19725:19` defines the scaled shift.
  `P.M98555:15–21` identifies the unit case and proves commutation there.

## What uniformity adds

The remaining identities are **conditional on `DigitSplitModel`**.
In the archive, uniformity involves finite codomains, locality and equal
fibre probabilities. Independence involves locality and a product law
(`P.M27058:29–31`). The reference depends on the partition into fibres
(`P.M79179:23`). Here the predicates and reference are parameters.
The interface alone allows `Uniform` to be false everywhere. This file
neither constructs the archive model nor identifies its `ref` with
`w851296 W`.

| Model input | Role and source in project 11 |
| --- | --- |
| `uniform_equiv` | Relabel a uniform map by a bijection, as in `P.M31879:20–21`. |
| `uniform_prod` | Extract independent uniform coordinates from a uniform pair, the forward implication in `P.M74183:74–75`. |
| `ref_equiv` | Relabelling preserves fibres. The archive uses mutual determination in `P.M68071:29–30`. |
| `ref_zero` | A map to a subsingleton has zero reference. This bundles the comparison with a constant in `P.M02440:23–25` and `P.M68071:33–35`. |
| `ref_pair` | Split the reference of an independent pair, the first conjunct of `P.M68071:64–65`. The second conjunct about the pairing is outside this interface. |

Applying the first two laws to `digitEquiv` gives `uniform_digits`
(`P.M02440:11–13`, `P.M93734:17–19`). For two **jointly** uniform
inputs, `digitPairEquiv` groups the two low digits together and the two
tails together. This proves `uniform_digit_pairs` by the same argument
(`P.M76008:11–15`, `P.M98555:37–40`).

The pair of digits determines exactly the same fibres as the original
map. Use `ref_equiv` to relabel and `ref_pair` to split, obtaining
`ref_digits` (`P.M02440:15–18`). In the cone, `x ⊞₂ y` is twice the
geodesic midpoint. [MetricCone.smul_box](ConeAlgebra.lean) distributes
a common scale over this operation (`P.M19347:61–62`). This proves
`ref_split` for independent pairs and `scaled_ref_digits` for the digit
split. Compare `P.M76008:27–29` and `P.M93734:34–40`.
Consequently `preShift_ref` takes the scaled reference at level `j` to
the scaled reference at level `j + 1` on uniform inputs.

## Why only the initial condition matters

`preIterate M G i j` decreases both counters at each unit shift until
one reaches zero, then uses `G` at the remaining level
(`P.M19725:20–22`). Starting at `(j, j)` always ends at `G 0`.
In `preIterate_diagonal` the hypothesis `G 0 = fun _ => 0` is precisely
the initial condition from `P.M71507:30–35`. At level zero there is one
residue, so `ref_zero` supplies the other side. Each induction step uses
uniformity of the tail and `ref_digits`. The simpler `diagonal_identity`
specializes to an everywhere-zero family.

This is the induction from `P.M02440:20–28` under the model laws.
The wrapper in `P.M02440:30–32` proves the concrete lift statement
`P.M74285:60–61`, which remains outside this translation. Other omitted
steps include regularity and order bounds in `P.M93734:21–31` and
`P.M93734:42–55`, the carry and its application in `P.M76008:35–41`
and `P.M76008:50–70`, and the full propagation result in
`P.M98555:23–83`.
