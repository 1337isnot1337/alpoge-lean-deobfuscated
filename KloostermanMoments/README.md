# From reciprocal pairs to a Kloosterman sum bound

The goal is to bound a single Kloosterman sum over the units modulo a prime $p$.
For $(h,k)\ne(0,0)$, the three arguments below give $|S_p(h,k)|^4\le 3p^3$.

1. [Count the quadruples](ReciprocalSumQuadruples.lean) of units with equal pair sums and equal reciprocal sums.
2. [Compute the fourth moment](FourthMoment.md) by summing over both frequencies. Each surviving quadruple contributes $p^2$.
3. [Use a unit orbit](UnitOrbit.md) to find $p-1$ distinct frequency pairs with the same value as the sum we want to bound.

## Why three families suffice

Write $s=a+b=c+d$. When $s\ne0$, the reciprocal-sum equality reads
$s/(ab)=s/(cd)$. Clearing the two nonzero denominators and cancelling
$s$ gives $ab=cd$. Then $(c-a)(c-b)=0$, so $(c,d)$ equals $(a,b)$ or
$(b,a)$. When $s=0$, the pairs are $(a,-a)$ and $(c,-c)$. These three
covers each use two freely chosen units, so at most $3(q-1)^2$ ordered
quadruples are possible over a field with $q$ elements. The families
can overlap, so adding their sizes gives an upper bound.

## Source for the count

Alpöge, Anonymous and Claude, project-04, module P.M96949, [archive part 6](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
The source inventory also records identical copies in projects 06 and 07.

| Archive lines | Original name | Edition name | Teaching name |
|---|---|---|---|
| 11–30 | `w415835` | `sum_inv_sum_eq_cases` (private) | `classifyPairs` (private) |
| 32–36 | `w377148` | `equalSumInvSumQuadruples` | `equalSumReciprocalSumQuadruples` |
| 38–69 | `w518227` | `card_equal_sum_inv_sum_le` | `cardEqualSumReciprocalSumLe` |

The [reversible Edition module](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/44c8d6057509aaf2376af79bf39c5fce418f6ab6/Edition/P/AdditionalResults/F/FiniteFieldReciprocalSumQuadruples.lean)
is `P.AdditionalResults.F.FiniteFieldReciprocalSumQuadruples`. The official archive SHA-256 and extracted
source SHA-256 match the repository inventory.

- `Arithmetic_part6of14.tar.gz`: `a815d8d127bf509d214a280e3ea23ef8b2837ab097872fd6442f25d440bde2cb`
- `Arithmetic/project-04/src/P/M96949.lean`: `8ef0ae95c7159c3adcd77ff73bf5499d10763e4f709b7ac1f574b1defd489175`

## Replay the three arguments

After [setting up Lean and Mathlib](../Edition/README.md#lean-build-records), run these commands from the repository root.

```sh
python3 scripts/check_examples.py KloostermanMoments --plan
lake env python3 scripts/check_examples.py KloostermanMoments
```

The [count checker](CheckReciprocalSumQuadruples.lean) compares all three types,
including a private lemma, and the definition of the counting set.
The [moment checker](CheckFourthMoment.lean) and [orbit checker](CheckUnitOrbit.lean)
compare the later statements and their binder modes. They check the axioms
and follow the proof dependencies back to the teaching argument.

See the [Lean 4.34.1 replay of all three arguments](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49528688969)
and the [earlier replay of the count](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507082019).
