# Three algebraic steps after Noether normalization

A complex point of a finitely generated algebra is determined by its values
on finitely many generators. For points lying over the same base character,
integrality gives finitely many choices for each such value. Once the fibre
is finite, one element can distinguish a chosen point from all its rivals.
A separate integrality argument finds a nonzero base element whose image is
divisible by the given nonzero element.

**Count the possible lifts.** Choose finite $k$-algebra generators of $A$.
Assume $A$ is integral over $R$, so each generator satisfies a monic
polynomial over $R$. Apply the prescribed character $\varphi:R\to\mathbb C$
to the coefficients. The resulting polynomial remains monic, so it
has only finitely many complex roots. A lift is a $k$-algebra map
$w:A\to\mathbb C$ whose composite with $R\to A$ equals $\varphi$.
It sends each generator to one of these roots. The tuple of root choices
determines $w$ because two maps agreeing on all the generators
agree everywhere. The statement needs no assumption that the fibre is
nonempty or that the base character is injective.

**Choose a separator.** For any finite set of $k$-algebra maps
$A\to\mathbb C$, discard the chosen map if present and add the
remaining rivals one at a time. If $b$ already
separates the old rivals, choose a direction $v$ on which the new rival
differs from the chosen map. On $b+t v$ the difference between two maps is
affine in $t$. An old rival with equal slopes never meets the chosen map
on this line. Since $k\to\mathbb C$ is injective, a rival with a
different slope forbids at most one scalar in $k$.
There are finitely many rivals and $k$ is infinite, so choose a scalar
outside all their coincidence sets. This proves the separating-element
lemma without a separate finite-union-of-subspaces theorem.

**Find a nonzero element of the base.** Let $h\ne0$ be integral over $R$ in
the domain $A$. Start from a monic polynomial that vanishes at $h$.
Since $A$ is nontrivial, so is $R$. If the constant term vanishes,
factor out $X$. The quotient remains monic and its degree drops.
In $A$ we can cancel the nonzero factor $h$, so the quotient still
vanishes at $h$. Repeating leaves a polynomial
$q$ that still vanishes at $h$ and has $q(0)\ne0$. Since $q-q(0)$ is a
multiple of $X$, evaluating shows that $h$ divides the image of $q(0)$
in $A$. The nonzero assertion is for $q(0)$ in the base ring, not its image.
This does not claim that $h$ itself belongs to the base.

Alpöge, Anonymous, and Claude’s [P.M40572:8–70](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M40572.lean#L8-L70)
is byte-identical across projects 01, 02, 04, and 09. The reversible
[Edition module](../../Edition/P/Hyperbolicity/F/FiniteFibresOfIntegralAlgebras.lean)
has the same three statements. The proof of
[P.M21594:155–169](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-04/src/P/M21594.lean#L155-L169)
uses all three after choosing a Noether normalization. The subsequent
complex-point approximation is outside this chapter.

| Archive lines | Reading theorem |
| --- | --- |
| 8–26, `w511719` | `finiteFibreByGeneratorRoots` |
| 28–45, `w944110` | `separatingElementByAffineLine` |
| 47–70, `w079822` | `nonzeroBaseMultipleByCancelling` |

```sh
lake env python3 scripts/check_examples.py Notes/FiniteIntegralFibres
```

The check compares all three full theorem types and binder modes, audits the
axioms, and requires the teaching proof to import no reading-edition module.
