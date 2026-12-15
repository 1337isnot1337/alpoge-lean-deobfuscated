# Checked teaching translations

A check applies to one complete project 11 module in the teaching collection.
It does not discharge hypotheses of the translated theorems or certify a
published conjecture. The [reversible edition](Edition/STATUS.md) has its
own coverage measure.

## Mordell arithmetic

The three Lean files below reorganize eight source modules. To locate any
private helper as well as each public result, follow the
[159 declaration mappings](data/mordell-arithmetic.tsv).

| Source | What to look for in the proof |
| --- | --- |
| P.M06486 | [Homogenization](MordellPlaneCurves/Arith/PolynomialHeights.lean#L47). At fixed total degree, one exponent determines the other. Setting the first variable to one therefore preserves the coefficients, which lets us recover a homogeneous factor from its one-variable version. |
| P.M10991 | [Witt carry terms](MordellPlaneCurves/Arith/WeightedHomogeneous.lean#L285). Derive the second-coordinate identities over the integers, where we can cancel the prime. Only then reduce modulo the prime, where its multiple in the product formula vanishes. |
| P.M20366 | [Differentiating the coefficients](MordellPlaneCurves/Arith/PolynomialHeights.lean#L372). One variable belongs to the coefficient ring. Differentiating there gives a derivation. Combining it with the outer derivative gives a derivation that kills the original polynomial. |
| P.M29764 | [Weighted differentiation](MordellPlaneCurves/Arith/WeightedHomogeneous.lean#L72). A surviving monomial loses one copy of the differentiated variable. Its degree drops by that variable’s weight. Integer weights let this subtraction be literal. |
| P.M36846 | [Homogeneous ideal membership](MordellPlaneCurves/Arith/WeightedHomogeneous.lean#L110). Project a representation onto the desired degree. For a homogeneous generator of degree d, keep only the component of its coefficient in degree e − d. When d exceeds e the contribution vanishes. |
| P.M51868 | [Sylvester rank](MordellPlaneCurves/Arith/PolynomialHeights.lean#L757). Dividing both polynomials by their gcd makes the quotients coprime. A degree bound then forces the auxiliary kernel element to vanish. The rank lower bound uses the exact degree of the nonzero polynomial δ. |
| P.M94190 | [Height and norm bounds](MordellPlaneCurves/Arith/NumberFieldHeights.lean#L37). Bound the determinant at each complex embedding by expanding over permutations, then take the maximum. For divisibility, the norm of the principal ideal gives the absolute norm of its generator. The last step handles its sign. |
| P.M98036 | [Splitting binary forms](MordellPlaneCurves/Arith/WeightedHomogeneous.lean#L217). The value of Δ at (0,1) is nonzero. This lets the proof trade a high power of the second variable for a multiple of a power of Δ plus a term with higher first-variable exponent. The degree hypothesis keeps the trade possible until the target exponent is reached. |

## Rational abc and local estimates

The [weighted-count table](data/weighted-count.tsv) maps all 460 declarations in the replay. [Gaussian slices](RationalAbc/LocalEstimate/FlatBoxes.lean) in P.M59107 remain a draft. Four modules with code in the optional integration still await a build with their own imports. The 42 below build as standalone translations.

### Witt coordinates and substitutions

| Source | What to look for in the proof |
| --- | --- |
| P.M14500 | [Coordinates and truncation](RationalAbc/Auxiliary/Calculus.lean#L68). The generic Witt vector has a different variable at each retained coordinate. Truncating compares precisely the coordinates below the chosen depth. |
| P.M09440 | [Evaluating a weighted monomial](RationalAbc/Weights/Frame.lean#L72). Constants have weight zero and multiplication adds the bounds. Apply this twice, first to powers of a coordinate and then to the product defining a monomial. |
| Q.M54411 | [Levels in a Witt vector](RationalAbc/Weights/LevelBound.lean#L201). A power of p shifts the digit positions in characteristic p. Tracking the initial zero coordinates explains why high powers do not affect a short truncation. |
| Q.M31110 | [Carries and degree](RationalAbc/Weights/DegreeBound.lean#L285). Multiplication by a Teichmüller vector scales coordinate j by the pʲ-th power of the multiplier. The weighted degree estimate therefore follows the levels through the carry terms. |
| P.M48633 | [Changing the frame](RationalAbc/Weights/Frame.lean#L121). Apply the filtration bound to a weight and its negative. The resulting inequalities in opposite directions force equality of the slot degrees. |
| P.M03202 | [Support after power substitution](RationalAbc/Weights/Substitution.lean#L145). In characteristic p, the first head exponent records the original first slot degree and the second slot retains its degree. Signed weights give these equalities. The bound for e = 1 is handled separately. |
| P.M21827 | [Lifting a monomial](RationalAbc/Certificates/Lift.lean#L114). When several variables map to powers of the same target variable, their scaled exponents add. A monomial in the output support must come from at least one such input. |
| P.M26744 | [Two sets of variables](RationalAbc/Certificates/Bidegree.lean#L132). Assign a level its p-power weight in either set of variables. The Witt addition polynomials respect the joint grading, so extracting a coefficient limits the weight left in the other variables. |
| P.M29515 | [Projecting ideal membership](RationalAbc/Certificates/Ideal.lean#L160). A weighted derivative lowers the degree by the weight of its index. Projecting the ideal identity onto one homogeneous component keeps just the complementary weights in the coefficients. |

### Counting and certificates

| Source | What to look for in the proof |
| --- | --- |
| P.M82031 | [The dimension criterion](RationalAbc/Weights/Basic.lean#L81). The definitions separate the available monomial count from the costs of low degree and excess. The implication records exactly which estimates still have to be supplied. |
| P.M60500 | [Factoring the weighted sum](RationalAbc/Weights/Geometric.lean#L41). The monomial weight is a product over coordinates. Positivity of the scale makes each geometric ratio less than one, so the product of the one-coordinate sums gives the total. |
| P.M96790 | [Mean weighted degree](RationalAbc/Weights/Mean.lean#L173). Insert one degree factor into the product of geometric series. Compute its contribution at each level and add the resulting lower bounds to obtain a harmonic sum. |
| P.M70114 | [Bounding the tail](RationalAbc/Weights/Tail.lean#L141). Replace the coefficient at level k by the one with k − 1 in its place. The factors k/(k − 1) telescope over levels starting at two. |
| P.M76242 | [Summing the excess](RationalAbc/Weights/Excess.lean#L138). For a fixed index, successive threshold bounds form a geometric series. Sum over the multiplier first, then over indices. |
| P.M74503 | [Strict dimension comparison](RationalAbc/Weights/Dimension.lean#L203). The mean controls the loss from the low degrees. The tail estimate controls the excess loss. The final inequality is strict, which leaves room for a nonzero vector. |
| Q.M49862 | [Finding a kernel](RationalAbc/Weights/Kernel.lean#L48). Multiplying by the geometric-series factor converts the weighted counts into cumulative counts. At some cutoff there are more columns than rows, so the restricted linear map has a nonzero kernel. |
| P.M66244 | [One polynomial for all frames](RationalAbc/Weights/Support.lean#L332). Stack the low-degree rows and the excess rows for all frames in a single matrix. A kernel vector gives one nonzero polynomial satisfying all the support constraints simultaneously. |
| P.M35664 | [Balancing the scale](RationalAbc/Weights/CertificateScale.lean#L70). For a dyadic choice of m, subtracting log m from the harmonic sum leaves a uniform positive margin. The logarithmic correction is bounded using log x ≤ x − 1. |
| P.M84377 | [From support to divisibility](RationalAbc/Auxiliary/Divisibility.lean#L389). Evaluate each supported monomial separately. Its exponent inequality supplies the required factor, which then divides their sum. |
| P.M68349 | [Derivatives of the substituted polynomial](RationalAbc/Auxiliary/Derivative.lean#L171). The left inverse of the frame lets a shift in its coordinates be realized by a substitution on the inputs. Extracting coefficients of the shift recovers the derivative divisibility bound. |
| P.M42692 | [Reading support as vanishing](RationalAbc/Auxiliary/Vanishing.lean#L199). The same polynomial satisfies support bounds in several frames. The identity and the swapped frame control opposite slots and the third frame supplies the remaining vanishing condition. |
| P.M58921 | [Building a certificate](RationalAbc/Certificates/Construction.lean#L119). The elimination assumption produces a nonzero form in a span of products involving derivatives of the chosen polynomial. The derivative and multiplier bounds put each product in the certificate space. |
| P.M55483 | [The family of certificates](RationalAbc/Certificates/Family.lean#L114). For the two smallest positive indices the vanishing threshold is nonpositive, so the constant polynomial works. The higher indices use the elimination argument. |
| P.M53904 | [Assembling the counting argument](RationalAbc/Certificates.lean#L31). The hypotheses feed the mean and tail estimates into a dimension comparison. The kernel and frame arguments then turn the comparison into a polynomial with the required support gaps. |
| P.M29792 | [Certificates given elimination](RationalAbc/Certificates.lean#L50). The two projections separate production of an auxiliary polynomial from its use with elimination. The final certificate family still takes the elimination result as a hypothesis. |

### From an integer triple to membership

| Source | What to look for in the proof |
| --- | --- |
| P.M63695 | [Grouping prime powers](RationalAbc/Factorization.lean#L65). For a prime exponent v and a positive parameter r, set q = ⌈v/r⌉ and k = ⌊v/q⌋. The group receives p raised to q, leaving exponent v − qk. Each prime belongs to one group. |
| P.M53227 | [A point with controlled weights](RationalAbc/WeightedPoint/PointWeights.lean#L61). Given the factorization of a, b and c, use the three remainders and their power bases as coordinates. The relations vanish at this point. Dividing the logarithmic heights by 4 log c gives the normalized weights. |
| P.M94397 | [Polynomial size](RationalAbc/WeightedPoint/PolynomialBounds.lean#L90). Each stage factor is a variable or a simple polynomial. Bound its total degree before multiplying, since the product degree is at most the sum of the individual bounds. |
| P.M65465 | [Embedding two variables](RationalAbc/Membership/WeightTransfer.lean#L86). Each source slot and the corresponding target slot have the same depth. Renaming the variables therefore preserves the level weights and transfers the weight bound. |
| P.M77618 | [The three substitution coordinates](RationalAbc/Membership/CoordinateSubstitution.lean#L57). The middle coordinate is the base of the chosen power. The last is the remainder times all the other powered factors. Multiplying by the required power of the middle coordinate restores the product. |
| P.M41035 | [Weights of the substituted coordinates](RationalAbc/Membership/SubstitutionWeights.lean#L101). Give each input variable weight one. The product of a power of exponent e with one more variable costs e + 1. This bound also covers the linear terms of the relation. |
| P.M12917 | [Taylor expansion and membership](RationalAbc/Membership/FactorMembership.lean#L119). Assume the substitution and evaluation bounds. For a positive Taylor weight, a relation factor is already present. At weight zero the vanishing estimate provides the needed power of the chosen factor. |
| P.M10113 | [First membership step](RationalAbc/Membership/FirstStage.lean#L49). The degree bound N ≤ k places the embedded polynomial in the allowed degree space. The separate weighted estimate controls how far it lies in the vanishing filtration. |
| P.M42316 | [Decomposing a binary form](RationalAbc/Membership/BinaryForms.lean#L156). Use the degree inequalities to express a power of the product of two linear factors as a multiple of the given nonzero form plus a multiple of the chosen high power. Swapping the factors gives the other case. |
| P.M34862 | [Second membership step](RationalAbc/Membership/SecondStage.lean#L48). The degree bound on the auxiliary form permits both binary decompositions. Lift the identities and place their summands in the corresponding submodule products. |
| P.M03901 | [Contradiction for an ordered triple](RationalAbc/WeightedPoint.lean#L71). Under the prime-selection and membership hypotheses, a small radical would give a prime avoiding bc and forcing vanishing. Evaluating the lifted form contradicts the nonvanishing condition. The selection step is in [its own file](RationalAbc/WeightedPoint/Selection.lean#L19). |

### Gaussian estimates and lattice counts

| Source | What to look for in the proof |
| --- | --- |
| P.M04207 | [Gaussian regression](RationalAbc/LocalEstimate/GaussianRegression.lean#L122). Under the stated joint Gaussian law, subtract the linear predictor from the last coordinate. The mixed covariance terms cancel, leaving the product law for the first coordinates and the residual. |
| P.M13835 | [A slab probability](RationalAbc/LocalEstimate/Slab.lean#L85). A nonempty set of coordinates supplies a positive lower bound for the variance. The maximum of the Gaussian density times the interval width bounds the probability of the slab. |
| P.M32309 | [Density and tails](RationalAbc/LocalEstimate/Density.lean#L160). First identify the product density on rectangular sets. The density estimate controls the error in measure, and the one-coordinate tail bounds control the exceptional set. |
| P.M48219 | [Local polynomial division](RationalAbc/LocalEstimate/Division.lean#L78). Translate the chosen point to zero. A polynomial nonzero there has invertible constant term. Truncate the geometric-series inverse so the discarded terms have sufficiently high weight. |
| P.M84465 | [The explicit height](RationalAbc/LocalEstimate/Height.lean#L95). At most c slots of depth at most n give at most cn coordinates. The same height bound absorbs the box widths and the sum of the tail errors. |
| P.M89446 | [A box with small growth](RationalAbc/LocalEstimate/BoxGrowth.lean#L339). If every enlargement multiplied the count by more than 1 + η, it would grow exponentially. The coordinate degree bounds give a polynomial upper bound instead. This argument is independent of the simplex volume comparisons. |

## Reproduce the checks

Use the pinned Lean toolchain and Mathlib dependency. With parts 10 and 11
of the [Arithmetic archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html)
in one directory, run

```sh
python3 scripts/verification.py mordell-arithmetic ARCHIVE_DIR
python3 scripts/verification.py weighted-count ARCHIVE_DIR
```

Each command builds the translated Lean modules and replays the source
declarations from the archives in Lean. It compares every mapped type and
checks definitional equality of each definition and abbreviation. It also
collects the transitive axioms of every mapped translation. The only allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The reading notes above record the separate mathematical review, assisted by
AI. They explain the main step and call out hypotheses that affect its use.
This review does not constitute independent peer review of the original work.
