# Why a finite Witt grid controls all integer points

Read [the grid extension theorem](RecursiveGrid/Assembly.lean#L104) together with
[the property it proves](PreliminaryRules.lean#L118). This is the recursive grid
of Alpöge–Anonymous–Claude, project 11, P.M81580. The conclusion is an order
of vanishing at every integer point. Only an intermediate polynomial is
proved identically zero.

## The statement

Fix a prime p and an algebraically closed field K of characteristic p. Each
slot l has depth at most n. An integer polynomial Ξₗ of total degree at most
e₀ in d variables specifies where to evaluate that slot. At a point ω, form
the Witt vectors of the integers Ξₗ(ω), translate Q by these vectors and
look at the weights of the resulting monomials.

* Before translation, all monomials of Q have weight at most N, counting
  every slot. Assume θ > 0 and e₀ N ≤ M θ.
* On the box {0,…,B}ᵈ, every monomial after translation has weight **strictly
  greater than θ′ + θ**, counting only the slots in T.
* If B is the recursive cutoff below and B < p, the same restricted weights
  are **strictly greater than θ′** at every point of ℤᵈ.

The initial upper bound and the two lower bounds use different weights. In
particular, the result allows arbitrary T and does not require θ′ > 0.

## Where the cutoff comes from

The [recurrence](PreliminaryBounds.lean#L32) is

    R(0,M) = 0
    R(l + 1,M) = 2M + R(l,8(2M + 1)²)
    B = R(nd,M).

For d = n = M = 1 this gives B = 2. For d = 2 and n = M = 1 it gives
B = 2 + 2 × 72 = 146. The [factorial argument](Elimination/Assembly.lean#L80)
gives (n − 1)! (2ndM + 1)ⁿ, hence 3 and 5 in the two examples.
[Choosing the smaller cutoff](PreliminarySelection.lean#L167) can go either
way. That proof picks the theorem with the smaller bound before using the
strict inequality with p.

## How the proof reduces to a zero criterion

The [substitution argument](RecursiveGrid.lean#L220) tests the vanishing
conclusion using each Witt derivative indexed by I of T-weight at most θ′.
Differentiation leaves the upper weight at most N and leaves strict order
above θ on the box. Counting all slots can only increase the latter weights.
Pull back the derivative by Ξ. The substitution lemmas give an upper bound
e₀ N, strict order above θ and compatibility with evaluation. This reduces
the task to a [zero criterion at constant depth](RecursiveGrid/Assembly.lean#L93).

Why is the inequality strict? Forget the proof that each digit lies below
depth n and give digit (i,j) weight pʲ. This [rescales](RecursiveGrid.lean#L103)
all monomial weights by c = pⁿ/p. Writing A for the new polynomial's upper
bound before scaling, the integer thresholds are

    D = ⌊A c⌋₊,     s = ⌊θ c⌋₊ + 1,     D ≤ M s.

The subscript denotes the natural-number floor. Even when θ c is an integer,
the strict lower bound gives the additional unit. In particular s is positive.
[The proof](RecursiveGrid.lean#L175) applies this when A ≤ M θ.

## One nonzero witness for every translation

Assume the renamed polynomial P is nonzero. Each digit (i,j) has rank
jd + i, so all ranks are below nd. [Induct on the rank bound](RecursiveGrid/Assembly.lean#L33)
to produce a single nonzero H of weighted degree at most R(nd,M). Whenever
a suitable translation τ gives τP order at least s, the constant term of
τH vanishes. H is chosen before τ. This order of quantifiers is what makes
interpolation possible.

1. [Separate the large multiplicities](RecursiveGrid/Multiplicity.lean#L64).
   Write P = U P₁, extracting irreducible factors with multiplicity at least
   s/2. Retaining one copy of each extracted factor costs at most 2M in
   degree. The resulting H₁ satisfies U ∣ H₁ʳ for some r. If τU has zero
   constant term then so does τH₁. Otherwise cancellation preserves the
   lower order bound on τP₁.
2. [Find a coprime partner](RecursiveGrid/CoprimeShift.lean#L198). Put
   t = ⌊(s − 1)/2⌋. Each remaining factor has multiplicity a ≤ t. A suitable
   shift coefficient of order a avoids that factor. Over an infinite field
   the finitely many proper subspaces of combinations divisible by the
   individual factors cannot cover their span. One choice avoids every
   factor and retains order at least s − t. Since s ≤ 2(s − t), the
   degree-to-order ratio at most doubles.
3. [Remove the top rank](RecursiveGrid/EliminateRank.lean#L77). If P₁
   already omits that rank, use it directly. Otherwise take a resultant
   in the top variable, of weight W. For Sylvester matrix size δ, the
   [determinant bounds](RecursiveGrid/ResultantWeights.lean#L65) give upper
   weight δD and lower order ∑ᵢ max(0, s − t − iW) for 0 ≤ i < δ.
   Each determinant term uses each row once. The [ratio estimate](RecursiveGrid/ResultantRatio.lean#L19)
   uses δW ≤ 2D to give the next bound 8(2M + 1)². Multiply the witness
   from the smaller rank problem by H₁.

The [abstract shift laws](RecursiveGrid/ShiftData.lean#L98) include a detection
condition for every irreducible. To verify it for [Witt shifts](RecursiveGrid/WittShifts.lean#L261),
take the linear coefficient of the shift in each slot. It is a derivation.
The [Witt recurrence](RecursiveGrid/GhostRecurrence.lean#L96) and
[coefficient induction](RecursiveGrid/SlotDerivation.lean#L141) show that if
all these derivations kill a polynomial, all its ordinary partials vanish.
Over a perfect field of characteristic p the polynomial is then a p-th power,
which excludes irreducibility. Algebraic closure supplies both perfection
and the infinitude needed earlier.

## The two uses of B < p

[Witt translations](RecursiveGrid/Assembly.lean#L83) convert the constant term
test into evaluation of H on the box. All digits after digit zero cost at least
p, so [H uses only first digits](RecursiveGrid.lean#L134) and has ordinary total
degree at most B. The integers 0 through B also remain distinct in K.
[Interpolation](RecursiveGrid.lean#L154) now forces H = 0, a contradiction.
This kills the pulled-back derivative. Evaluating it at an arbitrary integer
point proves the desired order of vanishing for Q.
