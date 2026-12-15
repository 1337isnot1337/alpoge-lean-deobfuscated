# Which class group bound works for every field of a given degree?

Fix a degree $d$, an integer $\ell>0$ and $\varepsilon>0$. Write $D_K$ for
the absolute discriminant of a degree-$d$ number field and let $T_K$ consist
of the ideal classes satisfying $c^\ell=1$. Then

$$
\#T_K \le C(d,\ell,\varepsilon) D_K^{\varepsilon}.
$$

**Choose the constant before choosing the field.** The first half of the
[statement](../../Edition/Statements/ClassGroupsAndFields.lean) bounds the
count for exponents $1/(n+1)$. Pick $n$ with $1/(n+1)<\varepsilon$.
The same `fiveExponentialsConstant ((d + 1) * l) n` now works for every $K$.

Why is it legal to increase the exponent? The discriminant is a nonzero
integer, so its absolute value is at least one. [The proof](Proof.lean)
establishes this separately in `one_le_abs_discr`. The distinction matters
because powers with base strictly between zero and one go the other way.

## Check the argument

[Check.lean](Check.lean) applies the [reading edition](../../Edition/Statements/ClassGroupsAndFieldsProved.lean)
and audits the resulting theorems for extra axioms. After the
[setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/ClassTorsion
```

See the [proof guide](../../Guides/ClassGroupsAndFields.md) for the argument by Alpöge,
Anonymous and Claude in the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).
