# From the published abc bound to an arbitrary positive ε

The [published statement](../Edition/Statements/AbcInequalityRationals.lean)
uses the exponents $1+1/(n+1)$ and gives a tower bound for each natural
number $n$. The [ordinary abc predicate](../Edition/P/Auxiliary/A/AbcConjectureStatement.lean)
allows every real $ε>0$. Can a discrete list of exponents cover that range?

[The comparison](PositiveEpsilon.lean) takes the published statement as a
hypothesis. Fix $ε$ and choose $n$ with $1/(n+1)<ε$. Use the very same
constant $K=\operatorname{tower}(3,12n+90)$ for every triple that follows.
For instance, when $ε=1/10$, choosing $n=10$ gives an exponent of $1+1/11$.

The base $r=\operatorname{rad}(abc)$ is the product of the distinct prime
divisors of $abc$. Mathlib identifies its radical with the product used in
the published formula. Since $r\ge 1$ and $K\ge 0$,

$$
c\le K r^{1+1/(n+1)}\le K r^{1+ε}.
$$

The order of the quantifiers matters. Lean asks for $K$ before it introduces
$a,b,c$. Choosing a different $K$ for each triple would make this argument
useless.

[The final step](CheckPositiveEpsilon.lean) supplies the complete renamed
proof, giving `RationalAbcReading.ordinary_abc` without extra hypotheses.
Lean checked that both the comparison and the resulting theorem use only
`propext`, `Classical.choice` and `Quot.sound`. This proves the implication
for the positive, coprime natural-number formulation above. It makes no
claim about the number-field version.

## Reproduce the check

The [build notes](../Edition/README.md#lean-build-records) explain the size
of the import tree. From the repository root, run the following in Bash.

```bash
lake build +Statements.AbcInequalityRationalsProved +P.Auxiliary.A.AbcConjectureStatement
lake env bash -ec '
  dir=$(mktemp -d)
  trap "rm -rf -- \"$dir\"" EXIT
  mkdir -p "$dir/WorkedExamples"
  export LEAN_PATH="$dir:$LEAN_PATH"
  lean -o "$dir/WorkedExamples/PositiveEpsilon.olean" WorkedExamples/PositiveEpsilon.lean
  lean WorkedExamples/CheckPositiveEpsilon.lean
'
```

The separate [prime lift example](PrimeLifts.lean) illustrates the triangular
induction inside the proof. It has [its own check](../VERIFICATION.md#prime-lifts-from-the-triangular-induction).
