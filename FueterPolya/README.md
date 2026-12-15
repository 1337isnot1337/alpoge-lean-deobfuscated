# A radical bound implies injectivity of weighted odd powers

This teaching adaptation covers the ten declarations of the Alpöge,
Anonymous and Claude [archive][]’s project-03 module `P.M15143`. It keeps
the [reversible reading edition][mirror] unchanged.

The conclusion is that `(x,y) ↦ x^n + 3*y^n` is injective on rational
pairs for odd `n > 24 + 2*A` **assuming** `PrimitiveSumRadicalBound A`.
This passage neither proves that bound nor specializes the result to
the later tower cutoff.

| Archive lines | Teaching module | Main idea |
| --- | --- | --- |
| 8–65 | `Valuations` | Rule out a nonzero power equaling three times another via the 3-adic valuation; a vanishing proper subsum and its complement would each need at least two terms. |
| 67–203 | `PrimitiveBound` | Normalize the weighted powers by a gcd dividing 3; bound the radical by three times the fourth power of the largest base. |
| 205–300 | `CollisionCases` | Treat all four zero-coordinate cases with one three-term argument; in the four-term case, rule out the three pairs containing the first term. |
| 302–360 | `RationalInjection` | First divide out the gcd of integer coordinates, then clear the four rational denominators; both passages use homogeneity. |

The only reading-edition import in the proof is `P.M89084`, which
supplies the predicates and facts they depend on. The checker imports
`P.M15143` separately to compare the original statements and proofs'
dependencies. Neither the checker nor the teaching modules replace the
archive.

[mirror]: https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/e8ce989f6900c425d5b8cb79a92552e5a9976729/Edition/P/Arithmetic/I/InjectivityFromRadicalBounds.lean
[archive]: https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html
