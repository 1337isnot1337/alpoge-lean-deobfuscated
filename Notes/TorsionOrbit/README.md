# What does full Galois image tell us about a torsion point?

Let $T$ be a point on an elliptic curve with $pT=0$. Assume the
[number field hypotheses from part C](../../Edition/Statements/SerreUniformityQuestion.lean#L67-L77),
including the non-CM condition, the explicit lower bound on the prime
$p$ and the condition that $p$ does not divide the field discriminant.

1. Write $T=e(v)$ in the coordinates supplied by the theorem. Every
   invertible two-by-two matrix over $\mathbb F_p$ acts in these
   coordinates by some Galois automorphism.
2. For $a\ne0$ take the scalar matrix $aI$. It sends $v$ to $av$.
   The map $e$ is additive, so [the Lean proof](Proof.lean) uses
   the natural representative of $a$ to move multiplication through
   $e$. This puts $aT$ in the Galois orbit of $T$.
3. If every automorphism fixes $T$ and $p>2$, choose $a=2$. Then
   $T=T+T$, so cancellation gives $T=0$.

[Check.lean](Check.lean) supplies [the proved part C](../../Edition/Statements/SerreUniformityQuestionProvedWC.lean)
to the last two steps and checks all six declarations for extra axioms.
The [guide to Serre uniformity](../../Guides/SerreUniformityQuestion.md)
compares the four results from the [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)
by Alpöge, Anonymous and Claude.

After the [Lean setup](../../Edition/README.md#lean-build-records), run

```sh
lake env python3 scripts/check_examples.py Notes/TorsionOrbit
```
