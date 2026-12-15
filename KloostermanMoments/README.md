# Counting reciprocal-sum quadruples for the Kloosterman fourth moment

Orthogonality in the [fourth-moment identity](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/44c8d6057509aaf2376af79bf39c5fce418f6ab6/Edition/P/AdditionalResults/K/KloostermanFourthMomentIdentity.lean#L48-L56)
leaves ordered quadruples of units with equal pairwise sums and equal
reciprocal sums. The [prime-modulus bound](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/44c8d6057509aaf2376af79bf39c5fce418f6ab6/Edition/P/AdditionalResults/P/PrimeKloostermanThreeQuarterBound.lean#L46-L60)
uses the resulting count. This draft proves the count, not the
orthogonality identity or the final estimate for Kloosterman sums.

Write $s=a+b=c+d$. When $s\ne0$, the reciprocal-sum equality reads
$s/(ab)=s/(cd)$. Clearing the two nonzero denominators and cancelling
$s$ gives $ab=cd$. Then $(c-a)(c-b)=0$, so $(c,d)$ equals $(a,b)$ or
$(b,a)$. When $s=0$, the pairs are $(a,-a)$ and $(c,-c)$. These three
covers each use two freely chosen units, so at most $3(q-1)^2$ ordered
quadruples are possible over a field with $q$ elements. The families
need not be disjoint; this is an upper bound.

## Exact source

Alpöge, Anonymous and Claude, project-04, [archive part 6](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html).
The source inventory also records identical copies in projects 06 and 07.

| Archive lines | Original name | Edition name | Teaching name |
|---|---|---|---|
| 11–30 | `w415835` | `sum_inv_sum_eq_cases` (private) | `classifyPairs` (private) |
| 32–36 | `w377148` | `equalSumInvSumQuadruples` | `equalSumReciprocalSumQuadruples` |
| 38–69 | `w518227` | `card_equal_sum_inv_sum_le` | `cardEqualSumReciprocalSumLe` |

The [reversible Edition module](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/44c8d6057509aaf2376af79bf39c5fce418f6ab6/Edition/P/AdditionalResults/F/FiniteFieldReciprocalSumQuadruples.lean)
is `P.AdditionalResults.F.FiniteFieldReciprocalSumQuadruples`. The official archive SHA-256 and extracted
source SHA-256 matched the repository checksums:

- `Arithmetic_part6of14.tar.gz`: `a815d8d127bf509d214a280e3ea23ef8b2837ab097872fd6442f25d440bde2cb`
- `Arithmetic/project-04/src/P/M96949.lean`: `8ef0ae95c7159c3adcd77ff73bf5499d10763e4f709b7ac1f574b1defd489175`

## Narrow pinned replay

From the repository root, set `PACKET` to the directory containing these
two Lean files. Use the repository toolchain and the cached Mathlib imports
listed in the two proofs. The original source has no other Edition
dependencies; the adaptation drops its `LinearCombination` import.

```sh
lake build +P.AdditionalResults.F.FiniteFieldReciprocalSumQuadruples
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$PACKET/ReciprocalSumQuadruples.lean" "$PACKET/CheckReciprocalSumQuadruples.lean" "$work/"
lake env bash -c '
  set -eu
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  flags=(-DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3)
  lean "${flags[@]}" -o ReciprocalSumQuadruples.olean ReciprocalSumQuadruples.lean
  lean "${flags[@]}" CheckReciprocalSumQuadruples.lean
' bash "$work"
```

The check compares all three full types, including the private lemma,
as well as the value of the counting-set definition. It requires the
three standard axioms on both sides and rejects use of the Edition
module by any of the three adapted declarations. No tarball or
downstream module is needed for replay.

The [pinned Lean 4.34.1 replay](https://github.com/aadrianvv/alpoge-lean-deobfuscated/actions/runs/49507082019) passed exact comparisons, standard axioms only, and the proof dependency audit.
