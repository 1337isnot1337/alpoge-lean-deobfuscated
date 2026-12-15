# When does a zero recur at the same residue?

Write the recurrence index as $t=Lq+r$ with $0\le r<L$. The zero
criterion applies to the quotient $q$. For an integer recurrence with
nonzero last coefficient, this chapter proves that any two sufficiently
late terms in the same residue class vanish together. Their values may
differ when both are nonzero.

First read the bound on the field. The characteristic polynomial over
ℤ is monic of degree `N + 1`: each correction monomial has strictly
lower degree, so its coefficient at `N + 1` vanishes. Over the splitting field
there are `N + 1` roots **with multiplicity** for the expansion hypothesis.
For the field degree, use the possibly smaller set of distinct roots. Every
Galois automorphism permutes that set, and an automorphism fixing the roots is
the identity. The splitting field over $\mathbb Q$ is Galois because
the base has characteristic zero. Its degree equals the size of this
permutation group and is therefore at most $(N+1)!$.
An enumerated family containing all the roots still generates the splitting
field, as required by the residue-zero hypothesis.

The expansion gives $D\,u(t)=F(t)$ with $D\ne0$ in a field of
characteristic zero. Cancelling $D$ and using injectivity of the integer
cast gives $F(t)=0\iff u(t)=0$.

Let $B$ be the cutoff for the quotient. If $t>L(B+1)$ with $L>0$,
then $q=\lfloor t/L\rfloor>B$. The collapse hypothesis says that one
zero at such a quotient forces $F(Lq'+r)=0$ for **every** natural
$q'$. For another index $t'$ with the same remainder, take
$q'=\lfloor t'/L\rfloor$ to recover $u(t')=0$. The reverse direction
starts from $t'$, which explains why the equivalence asks for both
indices to exceed the cutoff.

| Exact project-03 location | Reading proof |
|---|---|
| P.M50225:9–18 | The characteristic polynomial is monic of the prescribed degree |
| P.M50225:20–36 | Pass to the splitting field, count roots with multiplicity, and apply the expansion hypothesis |
| P.M50225:37–58 | Faithful permutation action and generation by the enumerated roots |
| P.M50225:59–71 | Quotient/remainder transfer and reflection of an integer zero |
| P.M75280:59–68, 92–100, 106–114 | The expansion, the residue-collapse hypothesis, and the exact reduction/result types |
| P.M85133:27–60 | Five uses of the same original proof; the order-induction layer consumes this narrow nonzero-last output |

The source is Alpöge, Anonymous, and Claude’s
[project-03 P.M50225](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-03/src/P/M50225.lean#L20-L71)
in [official archive part 4](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part4of14.tar.gz).
The exact result is `w905623 : w729227`.
The teaching proof uses the statement vocabulary from the reversible edition
of P.M75280; it does not call the P.M50225 theorem or its private lemma. The
root expansion and the class-level collapse are premises. No grouping,
size induction, explicit arithmetic estimate, or unconditional zero theorem
is proved here.

```sh
lake env python3 scripts/check_examples.py Notes/SkolemResiduePeriodicity
```

The check compares the original theorem type and verifies the dependency and
axiom checks. Record only after a successful pinned run.
