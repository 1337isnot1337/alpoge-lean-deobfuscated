# Checked teaching translations

Each row marked checked covers a complete teaching translation. Short labels
such as `P.M51584` refer to project 11. Other labels include the project
because upstream projects can reuse the same module number.
[Entry checks](EntryPoints/README.md#results) cover the final proof steps separately.
A source comparison alone leaves the hypotheses of a translated result in place. The [reversible edition](Edition/STATUS.md) has its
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

The [weighted-count table](data/weighted-count.tsv) maps all 460 declarations in the replay. The 43 below build as standalone translations. Four more have [separate standalone comparisons](#standalone-local-estimates). Their integration wrappers still await a build with their original imports.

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
| P.M59107 | [Uniform mass in Gaussian boxes](RationalAbc/LocalEstimate/FlatBoxes.lean#L208). Two measure-preserving changes of variables give identical strip-volume factors. Fix the width ratio before increasing the scale. The reference mass times the simplex volume then has a positive lower bound independent of the scale. |

## Rational abc cutoffs and final reductions

The [32 theorem mappings](data/abc-endpoints.tsv) include the private estimates
in seven complete source modules. A [second table](data/abc-endpoint-definitions.tsv)
compares all 38 definitions used to state or prove them, including the radical,
power tower, size formulas and cutoff hypotheses. The modules supplying those
definitions are only excerpted. The two final reductions still require
logarithmic radical bounds for all sufficiently large inputs.

| Source | What to look for in the proof |
| --- | --- |
| P.M06157 | [Height bound](RationalAbc/Height.lean#L104). Write $n$ for the depth plus one. The growth hypothesis on $L(n,m)$ applies only for $m\ge2^{n^2}$, so the proof needs a lower bound on the auxiliary height as well as the upper bound on the eventual cutoff. |
| P.M12122 | [Harmonic balance](RationalAbc/Harmonic.lean#L85). An exact estimate at $63$ gives $H_m\ge\log m+0.5693$ for positive $m$ through the two Euler–Mascheroni sequences. At $m=2^h$ the factor $2^h$ cancels the power $y^{4h}$ because $y=2^{-1/4}$, leaving $y^{10}$ in the exponential tail. |
| P.M58480 | [Certificate degree](RationalAbc/Size.lean#L66). For depth $m=2^L$, bound $(2m)!$ by $(2m)^{2m}$ and the ambient degree by $2^{3L+16}$. Adding binary exponents bounds the certificate degree by $2^{(4L+19)(2m+1)}$ before the other terms of the instance size are included. |
| P.M59357 | [Admissible parameters](RationalAbc/Parameters.lean#L37). With $s$ the square of one plus the depth, the degree comparison contains $(77\cdot40+12)s=3092s$. The lower bound on the depth exponent covers this term and the extra unit, while the cubic factor in the instance size covers the rank requirement. |
| P.M74499 | [Explicit cutoff](RationalAbc/Cutoff.lean#L38). For depth $d$ the growth exponent may be taken as $2^{26}(d+1)$. The cost $3\lfloor j/11\rfloor$ in the bound for $j^2(j+300)$ cancels the same saving in three times the depth exponent, yielding a double exponential with top exponent $12j+65$ for $j\ge2$. |
| P.M77181 | [Triple logarithm](RationalAbc/LogGap.lean#L68). For the third iterated base-two logarithm $x>A+C+1$, choose $j=\lfloor(x-C-1)/A\rfloor$. If $j<2$ the nonnegative logarithm of the radical suffices, and otherwise $Aj+C+1\le x$ places $\log c$ above the chosen cutoff. |
| P.M86911 | [Removing the cutoff](RationalAbc/Reduction.lean#L60). Below the threshold $B$, the estimate $c<e^B\le4^B$ lets the tower constant cover $c$. At and above the threshold, $j=n+2$ makes the logarithmic exponent $1-1/j$ reciprocal to $1+1/(n+1)$, so the radical power suffices on its own. |

## Prime selection

The [110 declaration mappings](data/prime-selection.tsv) cover the prime window,
sampling laws, the exchange of weights and quadratic mass.

| Source | What to look for in the proof |
| --- | --- |
| P.M17207 | [Rank error](RationalAbc/SelectionErrors.lean#L87). After taking out a factor of $1/(120m)$, the two contributions are at most $49$ and $28$. This uses $mN\ge1$, $1\le k\le m$, $0\le C\le k^2$ and $0\le\gamma\le k$. |
| P.M20129 | [Grid recurrence](RationalAbc/PreliminaryBounds.lean#L120). The induction allows the input $M$ to change because the recursive call uses $8(2M+1)^2$. Bounding the new base together with the additive cost by $(8M+8)^3$ gives the exponent $3^\ell$ after $\ell$ steps. |
| P.M20664 | [Exact grid order](RationalAbc/PreliminaryBounds.lean#L136). For $k\ge1$ the slack is the reciprocal of a positive integer, so the ceiling of $k$ divided by the slack is exact. The exponent uses natural subtraction, giving the same factor at $s=0$ and $s=1$. |
| P.M23878 | [Dyadic prime count](RationalAbc/PrimeWindow.lean#L115). Set $u=(2n)^{1/20}$. If $361^2\le y$ and $y^{10}\le 2n$, fewer than $y^9$ primes in $(n,2n]$ would force $u\le360$ by the central binomial estimate, contradicting $u\ge361$. |
| P.M66599 | [Independence of one coordinate](RationalAbc/SampleBox.lean#L46). The chosen coordinate must lie outside the image of the tuple’s index map. The tuple may repeat indices because the proof first establishes independence for two disjoint sets of coordinates. |
| P.M70215 | [Removing exceptional primes](RationalAbc/PrimeWindow.lean#L193). For $J\ge361^2$, the lower bound $J^9$ on the prime count leaves room to discard a fiftieth of the count plus $J^5$ and retain at least $J^9/2$. The size and logarithm bounds apply to every prime in the original window. |
| P.M72296 | [Interlaced tails](RationalAbc/ExchangeWeights.lean#L139). The gap between staggered tails gives a nonnegative common row. The gap at equal indices is at most one and supplies the coefficients of the two shifted rows, with the last missing entry accounted for by the zero tail. |
| P.M74467 | [An aligned interval](RationalAbc/UniformRemainders.lean#L203). For $u\ge1$, adjust the integer box to include a complete block of $u$ residues for each quotient. At most $u$ points are lost and at most $u$ are gained, giving a total variation bound of $2u/e^z$ for the joint law and hence for either marginal. |
| P.M83340 | [Quadratic mass](RationalAbc/SizeMass.lean#L139). Squaring the geometric ratio doubles its logarithm. Applying the geometric sum estimates with that squared ratio accounts for the factor $1/2$ in $(1-θ^2)L^2/2$ and bounds the error by $3ηL^2$ when $1/2\le θ<1$, $0<η<1/4$ and $L>0$. |

## Rule selection

The [37 theorem mappings](data/selection-rules.tsv) include the private
helpers in five modules. The replay uses the teaching edition’s input
structures and translates references to imported operations, fields and
constructors. It reconstructs the four rule propositions from P.M66795.

| Source | What to look for in the proof |
| --- | --- |
| P.M01451 | [Counting leaves](RationalAbc/SelectionLeaves.lean#L121). Each expanded atom costs at most $5\max(d,1)+2$ leaves, where $d$ counts Witt coordinates. The slot and depth bounds give $d\le m^2$. Since $m\ge1$, expansion multiplies the leaf count by at most $7m^2$. |
| P.M02721 | [Bounding a point test](RationalAbc/SelectionBounds.lean#L88). A nonempty slot set supplies a coordinate of weight one because each slot has positive depth. The count is at most $m^2$, so multiplying by $A\le m$ costs at most $m^3$. The term subtracted is between zero and $m$, giving the required absolute bound $2m^3$. |
| P.M58663 | [Counting the prescribed sizes](RationalAbc/RuleSizes.lean#L87). The largest index is $Q^{13}+1$. Inserting $t^2$ adds at most one value, so the count is at most $Q^{13}+3$ even with repetitions. For $100\le Q$, $n\le Q$ and $Q^{200}\le t$, multiplying by $100n$ costs at most $400Q^{14}\le t^3$. |
| P.M62161 | [Reading the rule target](RationalAbc/SelectionOrder.lean#L89). The target is a join. The cutoff lies below it, as does the meet of each factor expression with its origin test at threshold $g+\theta$. The proof uses only lattice order, so it applies before a rank function is chosen. |
| P.M72925 | [Normalizing a factor height](RationalAbc/SelectionErrors.lean#L109). The factor condition gives $2h\le(\tau-1/k)J$, and well-formedness gives $\tau\le2-1/k$. Thus $h\le J$. The logarithm uses a maximum with one, so $h\ge0$, and $J>0$ permits division. |

## Gaussian estimates for rational abc

The [13 declaration mappings](data/gaussian-height.tsv) cover two complete
modules. The replay also compares the tail probability from P.M89238 and
the first two numerical lemmas of P.M61322. Bounding the Gaussian term by
2000 leaves the arithmetic height laws to be supplied.

| Source | What to look for in the proof |
| --- | --- |
| P.M11322 | [Normal moments](RationalAbc/GaussianHeight.lean#L27). Integration by parts lowers the exponent by two. Check integrability before passing from the exponential kernel to the Gaussian measure. At exponent four, the even-moment recurrence gives 3. |
| P.M36161 | [Tail entropy](RationalAbc/GaussianHeight.lean#L119). When the threshold is negative use the complementary event, which has the same binary entropy. A fourth-moment bound controls the tail. Moving the threshold by at most δ gives an integrable majorant of width σ + δ, with δ positive and σ nonnegative. |

## Effective Roth

The [declaration table](data/effective-roth.tsv) covers 240 declarations across
24 source modules. Two pairs of source lemmas share implementations. In
P.M79108 two theorem types require transport through a seven-field record,
including the witness that refers to it. The other 238 pairs use direct
type comparisons, with a value comparison for each of the 75 definitions and abbreviations.
The [final reduction](EffectiveRoth.lean#L168-L177) still assumes elimination
and uniform prime selection.

### Exponents, computability and coordinates

| Source | What to look for in the proof |
| --- | --- |
| P.M21204 | [Two admissibility tests](EffectiveRoth/Computability.lean#L141). The binomial test sums the probability of at least n successes in 2n − 1 trials when n is positive. For degree 3 and κ = 11/4, the example uses n = 2. The [simpler test](EffectiveRoth/Basic.lean#L45) uses n = 15 in its example. The existence of computable cutoffs here is a specification. |
| P.M19983 | [Arithmetic on computable inputs](EffectiveRoth/Computability.lean#L51). Compose the primitive recursive operations with the given functions. For exponentiation, first turn the paired primitive recursive function into its two-argument form. |
| P.M45235 | [Computable cutoffs](EffectiveRoth/Computability.lean#L17). The binary logarithm increases by one precisely when the successor reaches the next power of two. Primitive recursion implements that test. The final composition still requires a computable input function B. |
| P.M13979 | [Liouville’s bound](EffectiveRoth/Approximation.lean#L42). Irreducibility over the rationals and degree at least two prevent a rational zero. The nonzero homogenized value has absolute value at least one. The upper estimate in terms of the approximation error then gives a lower bound on that error. |
| P.M40701 | [Homogenization](EffectiveRoth/Homogenize.lean#L84) preserves the coefficient norm, and evaluation introduces a factor of yᵈ. The [alternative implication](EffectiveRoth/AlternativeBounds.lean#L128) uses the extra cutoff to absorb the remaining coefficient factor into yᵝ. It assumes a binary form estimate and gives the approximation exponent √(2d) + 2β. |
| P.M16800 | [Approximation exponents](EffectiveRoth/Exponents.lean#L169). The bound for nearby coprime fractions uses the chosen admissibility predicate at one exponent. If reducing the fraction makes its denominator too small, use the Liouville bound instead. The final assembly specializes the predicate and assumes a family of binary form bounds. |
| P.M94612 | [Norm of a nonzero form](EffectiveRoth/Basic.lean#L104). A single nonzero integer coefficient contributes at least one. All other summands in the coefficient norm are nonnegative. |
| P.M69746 | [Linear substitutions](EffectiveRoth/CoordChange.lean#L213). A homogeneous monomial of degree d contributes d factors. A bound M on the absolute row sums therefore costs at most Mᵈ in the norm. Preserving squarefreeness uses invertibility, a separate step. |
| P.M38082 | [Choice of shear](EffectiveRoth/ShearChoice.lean#L88). Specializing the second variable to one preserves enough information to recover the homogeneous form. The nonzero polynomial of degree at most d cannot vanish at all d + 1 candidate negative integers. |
| P.M11173 | [Positive inputs](EffectiveRoth/PositiveReduction.lean#L82). After ordering the absolute coordinates as u ≤ v, evaluate the transformed form at (v, u + jv). Both inputs are positive, their minimum is v, and the new cutoff accounts for coefficient growth. The positive-input estimate is a hypothesis. |

### Reduction and lifting

| Source | What to look for in the proof |
| --- | --- |
| P.M29167 | [Dehomogenization](EffectiveRoth/Dehomogenize.lean#L128). A repeated nonconstant factor after setting the second variable to one would homogenize to a repeated factor of the original form. Any spare degree is assigned to the remaining factor. |
| P.M30137 | [Nonzero resultant](EffectiveRoth/Resultant.lean#L283). Over the fraction field, a common factor would give a polynomial relation of unexpectedly low degree. Clear denominators and use the absence of a common prime of positive degree to contradict that bound. |
| P.M85093 | [Exceptional primes](EffectiveRoth/GoodReduction.lean#L316). Exclude primes dividing the leading value F(1,0) or the distinguished coefficient of the resultant with the derivative. This preserves both degree and squarefreeness after reduction. The determinant estimate controls the cost of these exclusions. |
| P.M95651 | [Witt completeness](EffectiveRoth/WittHensel.lean#L124). Over a perfect field, agreement of the first n coordinates means congruence modulo pⁿ. Compatible truncations therefore supply a limit. A unit leading coefficient allows scaling to monic before lifting a simple root. |
| P.M42982 | [Linear factors](EffectiveRoth/WittFactorization.lean#L36). A nonzero leading coefficient and squarefree reduction give d distinct roots over the residue field’s algebraic closure. Lift them separately and homogenize. Distinct reductions keep the pairwise determinants nonzero modulo p. |
| P.M74519 | [Two monomial decompositions](EffectiveRoth/BinaryForms.lean#L96). Choose a support term minimizing one coordinate. Homogeneity makes the opposite exponent strictly smaller in every other term. Induct on that opposite exponent and repeat with the coordinates exchanged. |

### Witnesses and prime selection

| Source | What to look for in the proof |
| --- | --- |
| P.M10391 | [An alternative elimination schedule](EffectiveRoth/AlternativeBounds.lean#L19) uses exponent $2^S$ at depth S. The same level controls both occurrences of the selector bound in the scaled cutoff. Keep this schedule separate from the one used for the public Roth bound. |
| P.M74725 | [Witness level](EffectiveRoth/WitnessParameters.lean#L32). Compute the elimination bound first, then the auxiliary height and the level. The [existence predicate](EffectiveRoth/ExplicitCutoff.lean#L87) asks for both acceptable parameters and a nonvanishing witness. Defining these quantities alone does not supply such a witness. |
| P.M75506 | [Two witness assemblies](EffectiveRoth/AlternativeBounds.lean#L69) share the same eight arithmetic and Witt inputs. The binomial route assumes an additional scaling law. The other route uses a real weight λ and a strict power inequality. Both implications leave the component proofs explicit. |
| P.M33124 | [Parameter choice](EffectiveRoth/WitnessParameters.lean#L159). The margin 1/(t + 1) ≤ d − κ leaves room to round an auxiliary parameter. Taking λ = κ − 2 converts the simple admissibility estimate into the strict growth inequality needed by the witness construction. |
| P.M02479 | [Encoded point](EffectiveRoth/PointWeights.lean#L63). The third coordinate equals the form value, so the relation vanishes. Evaluating the stage factors gives (y, 1) at stage zero and (x, y) at the next stage. |
| P.M71398 | [Logarithmic weights](EffectiveRoth/PointWeights.lean#L115). Normalize by J = 4(d + 2) log H, with log H positive. The parameter inequalities leave room for 1/k in both stage bounds. The second bound uses the lower estimate for each coordinate separately. |
| P.M07083 | [Positive-input contradiction](EffectiveRoth/PrimeContradiction.lean#L85). Apply the assumed two-stage selection away from the product xyD. At the resulting prime, vanishing of every member of the filtration contradicts the assumed nonvanishing witness. |
| P.M79108 | [Weighted lower bound](EffectiveRoth/ValueBounds.lean#L552). Deal with a zero coordinate by divisibility. Otherwise use the coordinate realizing the weighted maximum and choose its sign to make the factor positive. This argument assumes a witness and one-stage prime selection. |

## Effective Subspace

Across 88 modules, Lean compared 983 declaration types and 398 definition
values. The twelve additional groups trace [frame estimates](#integral-approximation-norms-and-heights),
[successive minima](#successive-minima-and-local-lattices) and
[Witt reductions](#witt-polynomial-reductions) through to
[specialization](#multivariate-specialization). Two short proofs in the
teaching text take different routes. [Direct estimates](EffectiveSubspace/DirectEstimates.lean)
also gives the archived power and substitution arguments. The checks use
those direct proofs.

The [declaration map](data/effective-subspace.tsv) covers 336 source
declarations across 36 modules, including 216 definitions and abbreviations.
The replay uses one specialization of a polymorphic sum and two changes
of argument order. Five inequalities in P.M30612 and P.M19065 hold
without the source’s number field instance. The checker applies them
with that hypothesis back in scope to match the original types.

The [first reduction](EffectiveSubspace/Reduction.lean#L121) isolates the
implication from the auxiliary and power-series estimates to the core bound.
The [assembly](EffectiveSubspace/Assembly.lean#L569-L603) proves that implication
using elimination and uniform prime selection. The [teaching theorem](EffectiveSubspace.lean#L79-L85)
supplies elimination, leaving only uniform prime selection as a hypothesis.
The [combined proof](Notes/SharedSelection/Check.lean#L49-L77) supplies that
hypothesis from the renamed library. Lean checked all three published
statements and [audited the axioms](Notes/SharedSelection/Check.lean#L81-L92).

The implementation build and axiom audit cover the new branches. The
[comparison script](scripts/check_subspace.py) also checks 130 selected types
and 94 definition values against project 11. Those comparisons overlap the
whole-module checks above. A successful build alone adds no whole-module
comparisons to the ledger.

| Source | What to look for in the proof |
| --- | --- |
| P.M03347 | [`unit_sum_overhead`](EffectiveSubspace/SubspaceSeparation.lean#L1082) — The unit-sum forms have only zero and one as entries. Adjoining one forces their local maxima to one, so the list height vanishes. |
| P.M08104 | [`unit_sum_tail_height`](EffectiveSubspace/SubspaceSeparation.lean#L784) — No vanishing subsum ensures a nonzero tail. Bound the missing coordinate by the tail at each place, using a maximum at finite places. |
| P.M09344 | [`auxUnitPower_le_auxTotalShiftBound`](EffectiveSubspace/SubspaceWittSetup.lean#L286) — The auxiliary parameters include the stage exponents and prime cutoff. The unit power fits the shift allowance as soon as the dimension is positive. |
| P.M10590 | [`truncated_proximity_nonneg`](EffectiveSubspace/SubspaceSeparation.lean#L1036) — The finite-place dot product estimate makes the truncated logarithmic sum nonnegative. Its first helper reuses the finite norm lemma with the dimension argument moved. |
| P.M17137 | [`MultiUnitElimVar`](EffectiveSubspace/SubspaceWittSetup.lean#L33) — The disjoint summands distinguish coordinates, denominator variables, coprimality witnesses and eight auxiliary slots for the multi-unit equations. |
| P.M17711 | [`partition_series_bound`](EffectiveSubspace/SeriesBounds.lean#L72) — Factor the series into geometric sums and compare its value at positive c to the value at one, with factor exp(2c/θ) divided by c to the power m+1. The tuple sum uses the natural-number specialization of the shared lemma. |
| P.M19065 | [`sum_posLog_det_inv_le`](EffectiveSubspace/SubspaceFiltrationCore.lean#L578) — The product formula exchanges positive and negative logarithmic contributions. The determinant estimate then controls exceptional places. |
| P.M21713 | [`placeRescalingSpec`](EffectiveSubspace/SpineA.lean#L143) — Keep the weights when their maximum is at most r². Otherwise divide by the quotient of that maximum by r. The proof bounds each new weight and the loss in their sum. |
| P.M23324 | [`witt_power_truncation_spec`](EffectiveSubspace/Reduction.lean#L51) — At length m+1 the difference from the Teichmüller lift has vanishing (m+1)st power. The binomial sum therefore stops at m for exponents at least m. |
| P.M24328 | [`unit_sum_reduction`](EffectiveSubspace/SubspaceSeparation.lean#L528) — Deleting one unit-sum form at a time gives independent frames. Their dot products on the tail recover the coordinates needed for the reduction. |
| P.M29253 | [`volumeFilteredExcessReduction`](EffectiveSubspace/SubspaceBranchA.lean#L134) — Expand the logarithm of the product of ideal norms, bound the finite-place excess, then feed the resulting inequality to the assumed volume bound. |
| P.M30612 | [`overhead_nonneg_spec`](EffectiveSubspace/SubspaceFiltrationCore.lean#L751) — Adjoining a leading one controls each local norm from below. Finite multiplicative support justifies passing to the finite-place product. |
| P.M39043 | [`unitFormElimEquations`](EffectiveSubspace/SubspaceWittSetup.lean#L121) — The single-unit equations distinguish the product of all forms from the product that omits the selected form. |
| P.M41196 | [`subspaceLogDefect`](EffectiveSubspace/SubspaceFiltrationCore.lean#L44) — The defect sums weighted logarithmic ratios over infinite places and the chosen finite set, divided by the field degree. The archimedean overhead is shared with the basic definitions after reordering parameters. |
| P.M41242 | [`galoisDiscrConst`](EffectiveSubspace/SpineB.lean#L367) — These are the numerical functions used in the later gap, perturbation and Galois bounds. The discriminant allowance uses both the field degree and its factorial. |
| P.M42929 | [`PartitionSeriesBoundSpec`](EffectiveSubspace/Basic.lean#L402) — The two routes to the core inputs go from a partition sum through a counting margin to the auxiliary polynomial, and from Witt truncation to a power-series estimate. |
| P.M43398 | [`general_position_proximity_of_subspace_log`](EffectiveSubspace/SubspaceSeparation.lean#L875) — Combine the assumed logarithmic bound, proximity reduction and side conditions. The resulting parameter must cover both the subspace threshold and the reduction cost. |
| P.M45749 | [`ElimVar`](EffectiveSubspace/Basic.lean#L206) — The variable and equation indices are separate finite sums. Their injections locate matrix coordinates, scales and witnesses inside the polynomial equations. |
| P.M47247 | [`SubspaceBoundAt`](EffectiveSubspace/Basic.lean#L94) — The local norms and heights define the common inequality. Tracking the quantifier order separates an existential bound from an explicit function or a computable choice. |
| P.M50334 | [`PlaceRescalingSpec`](EffectiveSubspace/SubspaceWittSetup.lean#L355) — Rescaling imposes a uniform cap on each exponent while allowing an explicit error in their total. The next specification aggregates these errors over places. |
| P.M51821 | [`IntegralOrthogonalVectorBound`](EffectiveSubspace/Basic.lean#L171) — The integral form bound keeps a family of matrices. The single-matrix version fixes an embedding and uses its own overhead. |
| P.M53338 | [`general_position_nonzero`](EffectiveSubspace/SubspaceSeparation.lean#L1095) — Swap a chosen row into an injective frame. Its linear independence rules out a zero row. |
| P.M55144 | [`SubspaceCoreBound`](EffectiveSubspace/Basic.lean#L131) — The first bound is a power of two with an explicit dimension-dependent exponent. The second is 4ⁿ(n+1)². Both enter the decoupled specification. |
| P.M56208 | [`unit_sum_height_of_unit_sum_log`](EffectiveSubspace/SubspaceSeparation.lean#L935) — Transfer the supplied logarithmic bound to a height estimate using the tail, reduction and overhead hypotheses. The parameter changes along the way. |
| P.M56745 | [`counting_margin_of_partition_series`](EffectiveSubspace/SeriesBounds.lean#L458) — Weight degree classes by exponentials and estimate low and high tails separately. If the bad classes covered all tuples, the partition sum would be strictly smaller than itself. |
| P.M64674 | [`general_position_proximity_reduction`](EffectiveSubspace/SubspaceSeparation.lean#L103) — Local frame selection and determinant estimates yield a reduction with overhead 2(n+1)! q^(n+2). |
| P.M65151 | [`VolumeFilteredExcessReduction`](EffectiveSubspace/SubspaceWittSetup.lean#L428) — The volume-filtered and normalized excess bounds have distinct hypotheses. The reduction specifies the shift needed for an integral orthogonal vector. |
| P.M76977 | [`witt_pseudo_inv_spec`](EffectiveSubspace/Basic.lean#L511) — A finite geometric sum leaves an error with its first n Witt coefficients zero. The product agrees with the nth power of the Teichmüller lift through index n−1. |
| P.M78864 | [`FrameDerivativeSpec`](EffectiveSubspace/Basic.lean#L383) — The frame and monomial-shift derivative conditions track different exponents after substituting Witt polynomial families. |
| P.M79881 | [`frameStageTargetWeight`](EffectiveSubspace/SubspaceWittSetup.lean#L205) — The frame construction fixes the Witt depth, degree allowances and exponent recursion before assigning a target weight to each stage. |
| P.M82554 | [`volumeFilteredNormalizedReduction`](EffectiveSubspace/SubspaceBranchB.lean#L406) — A vanishing row evaluation gives a direct height estimate. The other cases update the place weights to use the assumed normalized bound. |
| P.M84579 | [`local_proximity_sum_le_frame`](EffectiveSubspace/SubspaceFiltrationCore.lean#L297) — Sort the evaluations, extract distinct indices, and use the determinant and matrix-vector estimates to control the local sum by a frame. |
| P.M86354 | [`WittPseudoInvSpec`](EffectiveSubspace/Basic.lean#L292) — The pseudo-inverse condition asks for agreement of coefficients below n. The same module also fixes the degree and weight costs of the minor ideal. |
| P.M93886 | [`generalPositionParam`](EffectiveSubspace/SubspaceFiltrationCore.lean#L217) — Take the maximum of the bound at 2t+1 and the explicit overhead term 2(t+1)C(n,q)+1. |
| P.M96122 | [`unitSumBoundParam`](EffectiveSubspace/SubspaceFiltrationCore.lean#L196) — The unit-sum transfer evaluates the supplied parameter at (t+1)(binom(n,2)+1) and adds 2n². |
| P.M96138 | [`frameTransferConst_pow_le_exp`](EffectiveSubspace/SubspaceBranchB.lean#L241) — The product formula bounds local evaluations. Raising the resulting transfer constant to the field degree d costs at most exp(6d²N²(1+log H)) for N≥2, d≥1 and H≥1. |

## Evaluation and nonvanishing

The [11 mappings](data/terminal-inputs.tsv) include five private helpers
from the two modules. The replay reconstructs the polynomial height test
and uses the teaching edition’s Witt operations and stage definitions.
The seven stage theorems in P.M43231 have an unused parameter instance.
The replay places each stronger reading theorem under that extra binder
before comparing types. The axiom audit uses the stronger theorems.

| Source | What to look for in the proof |
| --- | --- |
| P.M35500 | [Evaluating an integer polynomial](RationalAbc/Fixed/Data.lean#L196). With at most $k$ variables and total degree at most $k$, there are at most $(k+1)^k$ possible exponent vectors. For $Q>0$ the coefficient bound gives a factor $e^{J/Q}$. Evaluating at natural coordinates at most $B$ costs at most $(B+1)^k$ per monomial. A final enlargement makes the bound at least one before taking the logarithm. |
| P.M43231 | [Locating a nonzero stage](RationalAbc/TerminalReduction.lean#L76). Split a member of the next filtration space as an old term plus a new one. If the new term evaluates to zero, the old one still evaluates nontrivially. Descending must stop before the zero space. Congruence modulo $p^n$ then preserves every Witt digit used by the embedding. |

## Stage parameters and grid tests

The [25 mappings](data/stage-slots.tsv) include a named decidable equality
instance on slots. The original registers it globally at high priority.
The teaching edition registers it locally and enables it where needed.
The comparison checks the instance’s type and value. Registration scope
is a separate choice about typeclass search in importing files.

| Source | What to look for in the proof |
| --- | --- |
| P.M09895 | [Slots and depths](RationalAbc/PreliminaryBounds.lean#L68). The five summands represent the original variables, relations, factors, staged copies and one extra slot. Only the factor slots have depth one, with all other depths set to $n$. At stage $i$ the active set includes copies through $i$. On a grid vertex the later copies are set to zero, and evaluating the defining polynomials supplies the relation and factor coordinates. |

## Fixed-system inputs

The [14 mappings](data/fixed-inputs.tsv) follow the estimates at the
original slots and the passage to the larger coordinate system.

| Source | What to look for in the proof |
| --- | --- |
| P.M14468 | [Evaluation height](RationalAbc/Fixed/Data.lean#L273). The estimate $a\le J/Q'+L$ has two costs. From $Q'\ge(Q+1)R$ and $R\ge24$ one obtains $QJ/Q'\le J/24$. Also $L\le R/12$, so $Q L\le J/12$ by the lower bound on $J$. |
| P.M56978 | [Clearing denominators](RationalAbc/Fixed/Data.lean#L96). For each exponent vector $d$ in the support take the weighted degree $\sum_i e_i d_i$ and let $D$ be their supremum. Multiplying by $q^D$ clears every denominator. The relation gives zero over the integers, and $p\nmid q$ permits cancellation of $q^D$ modulo $p^n$. |
| P.M58491 | [Numerators and exponents](RationalAbc/Fixed/Data.lean#L57). At a stage vertex, a factor slot gets the factor value and the exponent of its selected variable. At a grid vertex all denominator exponents are zero. The numerator there evaluates the relation polynomials and the selected variables on the grid. |
| P.M59922 | [Loss allowance](RationalAbc/Fixed/Data.lean#L302). For $k\ge1$ the loss divided by $k$ equals $1/(12k^3)$. The size lower bound implies $24k^3\le R$, which puts $2/R$ within that allowance. The logarithmic grid estimate comes directly from the local bounds. |
| P.M65367 | [Weights are at most one](RationalAbc/Fixed/WellFormed.lean#L533). Each variable gets the larger of two and its finite index, divided by the size. Both candidates are at most the size. Copies inherit this weight, and the remaining slots get one. |

## Discretization and admissibility

The [eight theorem mappings](data/fixed-admissibility.tsv) preserve
the implicit parameter instance even in the private inequalities that
use only real arithmetic. This keeps their types comparable with the
archive. The replay reconstructs the four input and output predicates
from P.M65210.

| Source | What to look for in the proof |
| --- | --- |
| P.M07410 | [Rounding the weights](RationalAbc/Fixed/Choices.lean#L239). Keep a factor exactly when its exponent is positive and its normalized height is at least $1/R$. There are at most $k$ discarded terms with exponents at most $k$, so the lost weighted height is at most $k^2/R$. The size bound $R\ge100k^3$ keeps this loss small compared with the $1/k$ margin. |
| P.M40343 | [Admissibility on the expanded system](RationalAbc/Fixed/Data.lean#L351). The penalty multiplies a difference of logarithms that can be negative. Lowering the penalty preserves the upper bound for a nonnegative difference. In the negative case use nonnegativity of the new penalty and of $J$. The proof then treats original, stage and grid data separately, using the polynomial evaluation bound at grid vertices. |

## Parameters and stage systems

The [14 mappings](data/stage-system.tsv) record the comparison for
each declaration. The archive and the teaching edition each define a
parameter class and a proposition giving local bounds. The replay converts
the four class fields in both directions and proves both round trips.
It checks the seven fields of the bounds proposition in both directions.
The remaining twelve values are compared after converting the parameter
instance. The class and proposition are distinct Lean records.

| Source | What to look for in the proof |
| --- | --- |
| P.M71072 | [Local bounds](RationalAbc/PreliminaryBounds.lean#L92). The parameter class gives a lower bound on size and an upper bound on the chosen grid. This allows a chosen grid point to be included in the full grid without changing its coordinates. The logarithmic estimate uses the full grid, while the complexity bound only counts the chosen one. The replay checks the class round trips and the equivalence of the two local bounds records before comparing the stage construction under that conversion. |

## A strict upper bound for rule lengths

The [eight mappings](data/rule-length.tsv) include the threshold
function and its bounds. The grid extension is an explicit hypothesis
of both the grid estimate and the final inequality.

| Source | What to look for in the proof |
| --- | --- |
| P.M67705 | [Strictness from the accumulated bound](RationalAbc/Terminal/Upper.lean#L110). Add $\eta=1/R>0$ to each length, where $R$ is the size parameter. The grid, base and earlier-stage estimates bound the next adjusted term by $8k^4$ times the preceding sum plus $(32k^4+1+1/\theta)\eta$, with $\theta$ the slack. The cost assumption then bounds the sum through all $s$ stages by one. Each adjusted term is nonnegative, so removing $\eta$ gives a strict upper bound for the original length. |

## Products and powers

The [36 mappings](data/product-powers.tsv) include two stronger reading
lemmas. The replay applies [the slack identity](RationalAbc/Product/Budget.lean#L88)
under the archive’s extra assumption $1\le k$ and
[monotonicity of the weight bound](RationalAbc/Product/Powers.lean#L71)
under its extra primality assumption. Lean checks these two specializations
against the source types. The axiom audit uses the stronger lemmas themselves.

| Source | What to look for in the proof |
| --- | --- |
| P.M33131 | [Summing the scales](RationalAbc/Product/Budget.lean#L68). For $k\ge1$ each successive scale through the final stage is at least twelve times the previous one. Hence the sum through any stage is at most twice its last term. Multiplying a single scale by the stage cost uses at most a quarter, leaving enough room to bound the cumulative weight by two thirds when there is at least one stage. |
| P.M42359 | [Powers of the filtration](RationalAbc/Product/Powers.lean#L138). Split off the newest summand and apply the two-space power bound. With $1+\sum_{j<i}m_j$ factors from the accumulated space, some earlier stage supplies its required $m_j$ factors. The other factors contribute to a multiplier whose weight is bounded using the common limit $k$. |
| P.M65920 | [Powers of a sum](RationalAbc/Product/Powers.lean#L30). When $S$ and $S'$ lie in $W$, expand a product of $a+b$ factors from their sum. Each term contains at least $a$ factors from $S$ or at least $b$ from $S'$. Double induction puts the remaining factors in $W$ without choosing a basis. |

## Induction for the product

The [four mappings](data/product-reduction.tsv) include the
[embedding equivalence](RationalAbc/ProductWeights.lean#L44). The replay
specializes this theorem to the parameter instance and binder order of
the source. It also reconstructs the generic coordinate renaming from
P.M81211. The product theorem still requires the cutoff, weight and
transfer inputs listed in its statement.

| Source | What to look for in the proof |
| --- | --- |
| P.M13230 | [Splitting the multiplicity](RationalAbc/ProductExtension.lean#L78). At stage $i$, use $b=\lfloor3\theta N\rfloor+1$ for the relation space and $c=1+\sum_{j<i}m_j$ for the old filtration, with $\theta$ the slack and $m_j$ the earlier multiplicities. The scale bounds leave a nonnegative remainder for the selected factor. The factor and relation branches use their transfer estimates directly. The old-space branch moves to an earlier stage via the copy transfer and invokes the induction hypothesis there. |

## Full-grid definitions

The [14 definition mappings](data/full-grid.tsv) use
`GridExtension recursiveGridBound` and apply each of `RelationTransfer`,
`FactorTransfer` and `CopyTransfer` to `fullTests`. The replay compares
the values at those arguments. These checks identify the propositions
that the subsequent proofs must establish.

| Source | What to look for in the proof |
| --- | --- |
| P.M87160 | [Expansion about a copied variable](RationalAbc/Product/GridTransfers.lean#L65). Subtract the stage copy from the original variable in the Witt ring. The copy transfer asks for a finite expansion in this difference. Its retained terms satisfy a total weight bound and an additional bound on the active slots at every earlier stage. The remainder must meet the full-grid test. |

## Chosen-grid definitions

The [13 definition mappings](data/chosen-grid.tsv) use `ChosenGridExtension`
and apply each of `RelationTransfer`, `FactorTransfer` and `CopyTransfer`
to `chosenTests`. The replay compares these specialized values for every
parameter instance. The transfer predicates are shared with the full-grid
formulation, where their test argument is different.

| Source | What to look for in the proof |
| --- | --- |
| P.M65210 | [Choosing the grid](RationalAbc/PreliminarySelection.lean#L163). The bound in the extension predicate is supplied by the parameter instance. Tests run on that chosen grid, while the ambient vertices retain the full grid. The product reduction combines the three specialized transfers with congruence monotonicity, the cutoff estimate and product weights. |

## Comparing grid and stage coordinates

The [17 mappings](data/grid-coordinates.tsv) cover both grid definitions
and all 15 theorems. The replay compares the two definitions directly.
Each theorem recovers the unused parameter instance in the archive.
The slot depth and evaluation lemmas also recover three finiteness instances.
The grid equality and the two congruences recover the two unused finiteness
instances, and the congruences also recover the primality hypothesis.
Lean checks these applications in the replay. The axiom audit uses the
teaching declarations themselves.

| Source | What to look for in the proof |
| --- | --- |
| P.M97954 | [Coordinate substitutions](RationalAbc/Terminal/Grid.lean#L54). A copy indexed by $j$ takes the value of its original variable once $j\le i$. Factor slots are active at every stage. Evaluation at a grid vertex agrees exactly with the substitution. At a stage vertex the relation slots are zero, so agreement modulo $p^n$ uses divisibility of the relations. Since slot depth is at most $n$ when $n>0$, agreement descends to the slot modulus. [Two sum identities](RationalAbc/Terminal/Upper.lean#L29) turn filtered lists into finite sums. The [scale estimate](RationalAbc/Terminal/Upper.lean#L62) uses a geometric ratio in $[0,1]$ to compare stage one with any positive stage. |

## Weight bounds for the lifted inputs

The [four mappings](data/lift-weights.tsv) include three private source
lemmas. The replay reconstructs the change of coordinates in P.M81211
and applies the [weight embedding](RationalAbc/ProductCutoff.lean#L136)
with constant weight one, without any finiteness assumption on the
slot types.

| Source | What to look for in the proof |
| --- | --- |
| P.M99057 | [The two degree estimates](RationalAbc/ProductWeights.lean#L90). Each homogeneous component of degree $d$ lifts to exact weight $d$, so degree at most $k$ gives weight at most $k$ after summing. For a monomial of weight $w$ in the relations, substitute degree-$k$ bounds in the filtration of Witt digits through index $n-1$. Normalizing the resulting bound gives weight at most $kw$. Embedding preserves both bounds because the original slots retain their digit depths. |

## Powers of a lifted factor

The [eight mappings](data/factor-transfer.tsv) include the first-digit
definition and seven theorems. The transfer predicate uses the full grid
of P.M87160. Write $\epsilon$ for the slack and $g$ for the additional
vanishing order.

| Source | What to look for in the proof |
| --- | --- |
| P.M28573 | [Binomial expansion](RationalAbc/Transfers/Factor.lean#L143). Write the lift as $U=\pi+(U-\pi)$ using the first digit of the factor slot. If $j>(g+\epsilon)N$, the factor $\pi^j$ passes the test at zero. Otherwise $E>(g+3\epsilon)N$ gives $E-j>2\epsilon N$. At every grid point the translation of $U-\pi$ has weight at least one, so that power passes the grid test. The separate bound $kE+w_A<N$ keeps every product with the multiplier in the truncated space. |

## Expansion at a coordinate copy

The [18 mappings](data/copy-transfer.tsv) include two Witt families.
The replay restores the unused primality instance on the monomial
filtration lemma. It calls the strict lower-bound lemma in the argument
order of P.M81211 line 71, which reverses P.M67784 line 28.
The transfer uses the full grid of P.M87160.

| Source | What to look for in the proof |
| --- | --- |
| P.M53202 | [Choosing the retained indices](RationalAbc/Transfers/Copy.lean#L218). Write the original Witt family as the stage copy plus their difference. Expand $C$ at the copy and keep all indices of weight at most $2\epsilon N$, including equality, with $\epsilon$ the slack. At each earlier stage the copy has weight zero in the active slots. At each current grid vertex the copy agrees with the original modulo $p^n$, so translating the difference gives the strict lower bound for the discarded terms. The total weight bound $w_C+w_A<N$ still holds after multiplication. |

## Separating the relation and its error

The [28 mappings](data/relation-transfer.tsv) include five definitions.
The replay applies the [shared join lemma](RationalAbc/Transfers/Copy.lean#L96)
in the argument order of P.M73078 line 309. The two private source versions
of this lemma have the same name and are replayed separately.
The transfer uses the full grid of P.M87160.

| Source | What to look for in the proof |
| --- | --- |
| P.M73078 | [Splitting the support](RationalAbc/Transfers/Relation.lean#L345). Substitute $Y+(\rho(X)-Y)$ for each relation in the Witt ring. Every monomial in the expansion retains the original weight $w_B>3\epsilon N$, with $\epsilon$ the slack. Its two sides have weights summing to $w_B$. If the $Y$ side exceeds $\epsilon N$, the base test applies. Otherwise the error side exceeds $2\epsilon N$ and passes the test at every grid point. Both sums fit below $N$ since substitution costs at most $k w_B$ and $k w_B+w_A<N$. |

## Errors in relative ranks

The [six mappings](data/rank-errors.tsv) include one private sum bound.
The replay reconstructs the original lattice rank class from P.M01175
and applies the [real inequality](RationalAbc/SelectionErrors.lean#L38)
to the ranks of $a$, $a\wedge b$ and their primed counterparts. This
uses the original definition of relative rank, with no identification of
the two lattices.

| Source | What to look for in the proof |
| --- | --- |
| P.M21395 | [Transferring a scaled inequality](RationalAbc/SelectionErrors.lean#L56). Let $C$ be the sum of the nonnegative coefficients. Comparing two terms per coefficient costs $2C\eta$. The coefficient of the rank on the other side can have either sign and costs $\lvert C-\gamma\rvert\eta$. Dividing by the positive scale $\ell_0$ turns the independent error $e$ into $e/\ell_0$. The final two lemmas bound $C$ and rule out scale $J=0$ in the presence of a prime $q\le 2J^{10}$. |

## Metric ingredients for the lift estimates

The [14 mappings](data/metric-lifts.tsv) cover three whole modules.
The existing metric replay constructs the Hadamard space class in
both directions. It also compares supporting parts of the cone library
without crediting the files that supply them. P.M75696 is replayed
over any Hadamard metric cone. The archived predicate specializes the
same inequality to a filtration space. Its construction and instances
lie outside this check.

| Source | What to look for in the proof |
| --- | --- |
| P.M44698 | [The midpoint condition](RationalAbc/Lifts/MetricCone.lean#L46). A Hadamard space here includes completeness. Its midpoint inequality bounds the squared distance from every test point, with a correction of one quarter of the squared distance between the endpoints. |
| P.M27586 | [From midpoints to segments](RationalAbc/Lifts/MetricCone.lean#L130). The distance formula turns convergence of the parameters into a Cauchy sequence of points. Completeness gives closedness, and midpoint closure then rules out any gap between zero and one. |
| P.M75696 | [Halving one point](RationalAbc/Lifts/HalfScaleDistance.lean#L45). The exact squared distance to the half-scaled point gives an error of at most e²/c in the radial bound. The condition c/2 + e ≤ ‖x‖ supplies the positive margin needed to pass from squares to distances. |

## Polynomial elimination

The [112 mappings](data/abc-polynomial.tsv) include private helpers and one
operator predicate. The replay shares that predicate only after comparing
its three fields against the source with the record name changed. It also
checks [14 definitions](data/abc-polynomial-definitions.tsv) from P.M90124.
These lemmas supply parts of the elimination argument. The final assembly
has separate inputs.

| Source | What to look for in the proof |
| --- | --- |
| P.M13026 | [Algebraic dependence](RationalAbc/Elimination/PolynomialDependence.lean#L31). Adjoining one polynomial variable gives a polynomial ring indexed by $\operatorname{Option}(\sigma)$. Its transcendence degree is $\#\sigma+1$, so a family of $\#\sigma+2$ elements is dependent. |
| P.M19226 | [Iterate determinant](RationalAbc/Elimination/SaturatedIterateDeterminant.lean#L226). In characteristic $p$, the first $d+1$ ordinary derivatives starting at order zero are independent for a nonzero polynomial of degree $d<p$. If $T^p$ is differentiation, an early dependence among the $T$-iterates would trap those derivatives in the saturation of a span of rank at most $d$. |
| P.M20280 | [Dimension reduction](RationalAbc/Elimination/SubspaceReduction.lean#L204). When the subspace is too large, a nonzero kernel vector of the given map allows a hyperplane cut preserving the image. Algebraic dependence controls powers of the old span in terms of the smaller one. |
| P.M31342 | [Unique remainder](RationalAbc/Elimination/BoxRemainder.lean#L264). Dividing each exponent by the power in the corresponding leading monomial gives a quotient and a remainder. A triangular basis indexed by these pairs separates the ideal from the span of the monomials in the box. |
| P.M37136 | [Remainder weight](RationalAbc/Elimination/WeightedRemainder.lean#L125). Reduction strictly lowers the weight of the outer monomial. The inner coefficient weight can grow, but their sum stays within the original bound. |
| P.M39999 | [Eliminating a variable](RationalAbc/Elimination/EliminateVariable.lean#L84). Modulo the irreducible $F$, the image of $G$ is nonzero because $F$ does not divide $G$. The argument produces a nonzero element of $(F,G)$ supported on the original variables with the chosen one removed. |
| P.M55705 | [Reducing ideal powers](RationalAbc/Elimination/IdealPowerReduction.lean#L86). Given the dependence and subspace lemmas, homogenizing and extracting the top coefficient produces $\#\sigma+1$ elements of $J$. For some fixed $s$ their generated ideal $I$ satisfies $J^{s+j}\subseteq I^j$ for every $j$. |
| P.M66337 | [Weighted simplex count](RationalAbc/Elimination/WeightedSimplexCount.lean#L147). Splitting off points with a positive exponent in one coordinate lowers the threshold by that coordinate’s weight. The lower bound counts the strict sublevel for $T>0$, while the upper bound counts the closed sublevel for $T\ge0$ and shifts $T$ by the sum of the active weights. |
| P.M72643 | [Monic relation](RationalAbc/Elimination/WeightedFiltration.lean#L266). A power containment lets strong induction reduce arbitrarily large weights modulo the ideal. Finite generation of the resulting quotient as a module supplies a monic polynomial relation. |
| P.M85644 | [Divisor support](RationalAbc/Elimination/Support.lean#L27). A missing variable has degree zero in the product. Nonvanishing of the product allows additivity of degree in that variable, forcing its degree in each divisor to vanish too. |
| P.M90617 | [Descent from an ideal power](RationalAbc/Elimination/IdealPowerDescent.lean#L185). In characteristic $p$, use a power $q$ of $p$ and select one nonzero class of exponents modulo $q$ after applying inverse Frobenius to coefficients. From a nonzero element in $J^\rho$ of weight at most $c\rho$, this produces one in $J$ of weight at most $(\#\sigma+2)c$ supported on the same allowed variables. |

## Witt support and grid slices

The [33 mappings](data/abc-witt-support.tsv) cover six files including
their private definitions and proofs. Alongside these declarations, the
replay compares [nine definitions](data/abc-witt-predicates.tsv) from P.M00775.
The prelude supplies the original Witt polynomial operations and a carry
lemma. Only selected statements from those source files are needed here.

| Source | What to look for in the proof |
| --- | --- |
| P.M30838 | [Irreducible factor](RationalAbc/Elimination/IrreducibleFactor.lean#L57). Reduce the coefficients of the Witt expansion modulo the prime ideal. If each irreducible divisor had a small nonvanishing derivative, the product weight bounds would propagate such a witness to the whole polynomial and contradict its derivative bound. |
| P.M36259 | [Extracting a slice](RationalAbc/Elimination/SlotSlice.lean#L161). Fix all exponents outside one slot, then read the remaining coefficients as a polynomial on that slot. Translation in the chosen slot fixes each outside monomial, so extraction commutes with this translation. |
| P.M44334 | [Closed support](RationalAbc/Elimination/ClosedSupportDerivative.lean#L123). If the allowed coordinates include all earlier levels of each allowed slot, expansion at a sum has every inner coefficient supported there. Extracting an outer coefficient gives the desired Witt derivative. |
| P.M59446 | [Carry terms](RationalAbc/Elimination/ClosedSupportDerivative.lean#L44). Subtract the two original coordinates from their Witt sum. Only earlier coordinates in the same slot can contribute to the residual term. |
| P.M62557 | [Counting roots](RationalAbc/Elimination/OneSlotGrid.lean#L61). At level zero, weight scales the usual degree by $p^{-m}$. If $B<p$, the integers $0,\ldots,B$ give distinct field elements. Multiplicity at least $\lfloor p^m\theta\rfloor+1$ at each exceeds the degree budget $p^mB\theta$ when summed. |
| P.M86852 | [Product weights](RationalAbc/Elimination/ProductWeights.lean#L85). Over a domain the product of the components of minimum weight is nonzero. Its coefficients give a lower extreme in the support of the product, and negating the weights gives the upper extreme. |

## Grid reductions

The [13 mappings](data/abc-grid.tsv) include every declaration of four source
files. Their proof bodies are replayed. Twelve supporting lemmas outside
the four files are supplied by the reading at the archived headers, including
evaluation, weight and vanishing after grid substitution. The checker compares
[12 predicate and parameter definitions](data/abc-grid-predicates.tsv).
The one-slot reduction retains its geometric level-zero hypothesis.

| Source | What to look for in the proof |
| --- | --- |
| P.M17311 | [Powers of a derivative ideal](RationalAbc/Elimination/IdealPowerDerivative.lean#L68). In the product rule, a derivative of weight at most $s+t$ must put weight at most $s$ on one factor or at most $t$ on the other. Iterating this gives the threshold $\rho\delta$ for the $\rho$th ideal power. |
| P.M93701 | [One slot](RationalAbc/Elimination/OneSlotCriterion.lean#L89). Taking a sufficiently large power makes the integer rounding errors affordable. Given the level-zero reduction, the derivative bound and the level-zero grid criterion turn a hypothetical nonzero polynomial into a contradiction. The proof handles depth zero and weight budget zero separately. |
| P.M58460 | [Multiple slots](RationalAbc/Elimination/MultislotCriterion.lean#L68). For $d>0$, slice one slot at a time with vanishing threshold $\theta/d$ and size $dM$. Their product is $M\theta$ and the one-slot grid bound at $dM$ equals the $d$-slot bound at $M$. The empty sum handles $d=0$. |
| P.M78561 | [Grid extension](RationalAbc/Elimination/GridExtensionCore.lean#L76). Apply the zero criterion to substituted derivatives of weight at most $\theta'$ for the indicated slots. Vanishing above $\theta'+\theta$ on the grid leaves the strict $\theta$ margin needed by that criterion and gives vanishing above $\theta'$ at every integer input. |

## Eliminating levels

The [21 declarations](data/abc-level.tsv) cover three full source modules.
The checker replays their archived proofs and compares both [input
predicates](data/abc-level-predicates.tsv). One helper in P.M82888 groups
its field and variable type parameters differently. The comparison checks
both orders by applying each proof at the other declaration's type.
Six earlier derivative lemmas are supplied at their archived signatures.

| Source | What to look for in the proof |
| --- | --- |
| P.M26972 | [The maximal residue](RationalAbc/Elimination/HomogeneousLiftLevelZero.lean#L178). Reduce the exponent vectors modulo pᵐ and choose a maximal remainder in the coordinatewise order. The corresponding coefficient derivative isolates a nonzero block whose residual exponents are divisible by pᵐ, so it comes from an ordinary homogeneous form. |
| P.M82888 | [The last nonzero iterate](RationalAbc/Elimination/LevelZeroStrict.lean#L39). Omission of the top variable forces a power of the level-zero derivative to vanish. The last surviving iterate is killed by all first derivatives in the slot, and the weight spent on it is at most one. |
| P.M55106 | [Recovering a Frobenius root](RationalAbc/Elimination/FrobeniusObstruction.lean#L37). If all level-zero derivatives vanish, the shift law forces the ordinary partials to vanish. Each exponent is then divisible by p, and perfection supplies coefficient roots. The resulting p-th power contradicts irreducibility. |

## Removing a top coordinate by a determinant

The [34 mappings](data/abc-determinant.tsv) include all three modules.
P.M64897:99 retains a primality assumption that the reading proves unnecessary.
For that row the checker specializes the translated theorem at the archived
signature and audits the stronger theorem itself. The operator predicate from
P.M19226 is shared after a check of its three fields.

| Source | What to look for in the proof |
| --- | --- |
| P.M64897 | [One coordinate as a polynomial variable](RationalAbc/Elimination/UnivariateCoordinate.lean#L179). Extracting the coefficient of degree k subtracts k times the variable's weight. In a determinant, the row and column weights then give the same total for every permutation. |
| P.M53441 | [Moving the derivative to one variable](RationalAbc/Elimination/ConjugatedCoordinateOperator.lean#L90). The coefficient ring omits the top coordinate and is stable under first Witt derivatives. The conjugated derivative sends constants to constants and the variable to a constant. For a positive top level, the preceding derivative raised to p acts as ordinary differentiation. |
| P.M28689 | [The determinant witness](RationalAbc/Elimination/TopCoordinateDeterminant.lean#L26). For a nonzero polynomial of exact weight γ below p, the chosen top variable has degree below p. A determinant of successive iterates gives a nonzero polynomial omitting that variable. Its weight is at most (γ + 1)γ and the adjugate identity places it in the derivative ideal of budget one. |

## Integer coefficients and one-coordinate Witt families

The [21 mappings](data/abc-character.tsv) include two full source modules.
The readings group some implicit parameters in a different order. The
checker restores their order at the original signatures. Of the 21 rows,
20 use declaration comparison. For P.M42112:29 the checker proves equality
of the two functions by comparing every Witt coefficient, then transports
the five statements that mention these functions along that equality.

| Source | What to look for in the proof |
| --- | --- |
| P.M81871 | [Integer structure constants](RationalAbc/Elimination/WittRepresentationConvolution.lean#L72). Differentiate a monomial over the integers and then change the coefficient ring. The resulting integer coefficients are symmetric in the two derivative indices, and the slot degree restricts which terms can survive. |
| P.M42112 | [A single nonzero coordinate](RationalAbc/Elimination/SingleCoordinateWitt.lean#L48). A shifted Teichmüller vector and the vector written down by its coefficients coincide. In characteristic p, multiplying that family by p advances the level and raises the entry to its p-th power. At the depth cutoff the evaluation sees only the constant coefficient. |

## From finite derivative families to a prime shift

The [31 mappings](data/abc-operators.tsv) cover both modules. The checker
transports the two multiplicativity records in both directions, including
the operator record from P.M62496. For P.M62172:106 the archive assumes
an infinite coefficient field. The reading proves the span inclusion
without that assumption. The replay specializes it to the archived
signature and the axiom audit checks the stronger result.

| Source | What to look for in the proof |
| --- | --- |
| P.M21505 | [Strict weight sublevels](RationalAbc/Elimination/StrictRegularRepresentation.lean#L83). A derivative of weight greater than N annihilates polynomials of weight strictly below N. The remaining indices lie in a finite set, so the restricted derivatives form a finitely supported family whose evaluation represents translation. |
| P.M62172 | [Prime shift for derivatives](RationalAbc/Elimination/WittRepresentationPrimeShift.lean#L130). Work in a strict sublevel containing the test polynomial. The operator coefficients commute, so they can be lifted to a commutative coefficient algebra where the single-coordinate Frobenius identity applies. Restricting back gives the shift by one level. |

## Substitution on the integer grid

For [P.M04901](data/abc-substitution.tsv) the checker compares the actual
substitution map and all fourteen theorem signatures. It replays the
archived proofs at lines 56–79 and 97–128. The six other theorems use
translated proofs at the archived signatures. The filtration record is
shared after a field check and the digit bound is compared by value.

| Source | What to look for in the proof |
| --- | --- |
| P.M04901 | [Vanishing after substitution](RationalAbc/Elimination/GridVanishingTransport.lean#L32). A slot of depth d in a grid of depth n receives n − d Frobenius iterations. These preserve integer points while correcting the digit weights. For strict vanishing the integer filtration starts one unit beyond the floor of the rescaled threshold. |

## Translation on the complement

The [ten declarations](data/abc-complement.tsv) include a result stated
using a distinct record in each version. The checker transports all
three fields in both directions, then proves an equivalence between the
full existential statements before applying the translated proof.

| Source | What to look for in the proof |
| --- | --- |
| P.M36572 | [Restriction to the complementary coordinates](RationalAbc/Elimination/ComplementTranslation.lean#L126). Retain only the outer variables outside a downward-closed set. Variables inside it give constant polynomials in the outer variables. For an outside variable, subtracting its linear term leaves only terms of strictly smaller outer weight. |

## Partial comparisons for the level and exchange arguments

These checks cover selected declarations. They leave the whole-module counts
unchanged. Each command builds its teaching import, compares the declarations
against the archive and audits the axioms of the translated proofs.

```sh
python3 scripts/check_exchange.py level ARCHIVE_DIR
python3 scripts/check_exchange.py shear ARCHIVE_DIR
```

### Levels

The [37 mappings](data/level-identities.tsv) replay the source declarations
without any name substitution. This includes 14 definition and abbreviation
values. They use the original endpoints $\ell=x(1-\eta/4)$ and
$u=x(1+\eta/2)$.

- P.M68397 lines 15–17 and P.M36592 lines 14–45 give the
  [window estimates](RationalAbc/SizeMass.lean#L173). For $x>0$ and
  $0<\eta<1/4$, $u-\ell$ is bounded above by
  $(1+\eta)\ell\log(u/\ell)$.
- P.M11504 lines 21–22 and P.M06879 lines 14–49 compare the sums of
  $\ell\log(u/\ell)$ and $\ell^2\log(u/\ell)$ with the exact linear and
  quadratic masses. The [upper factors](RationalAbc/SizeMass.lean#L220)
  are respectively $1+\eta$ and $(1+\eta)^2$.
- P.M27798 lines 14–20 and 36–37 set $\eta=t^{-2}$ and round up $t^b$.
  P.M78325 lines 9–12 give the [scalar rounding bound](RationalAbc/SizeMass.lean#L243)
  for $0\le\eta\le1/400$.
- P.M68977 lines 29–30, 33 and 35–37 define the row kernel, the first
  moment and interlacing using tail sums. P.M36592 lines 65–114
  [multiply every weight by the lower endpoint](RationalAbc/ExchangeWeights.lean#L35).
  The first moment gains one factor of $\ell$ and the Gram form gains two.
- P.M87647 lines 94–111 [bound the total exchange error](RationalAbc/ExchangeSum.lean#L221).
  With $m$ levels, the proof assumes only $0\le mL$ when replacing
  the interpolation norm by its upper bound. This covers the empty set.

### Residues and shears

The [ten mappings](data/shear-identities.tsv) compare four definition values
and six theorem types. The three row operations and two double-shear lemmas
use the original sample space from P.M64137 lines 13–15 and 21–27 and
P.M27058 line 13. The residue and label comparisons restore the source's prime
modulus or nonzero instances where needed.

- P.M46990 line 32 and P.M54853 lines 35–61
  [lift residue labels](RationalAbc/ExchangeSum.lean#L35) and show
  that two distinct labels give a unit difference modulo $p^n$.
- P.M54853 lines 66–70 and 79–93 give the
  [two row updates and their swap](RationalAbc/SingleExchange.lean#L92).
  Their algebra holds for every sample and has no independence assumption.
- P.M78494 lines 135–156 prove the
  [scalar rearrangement](RationalAbc/SingleExchange.lean#L236) using the
  squared norm identity and the upper bound $G\le k'q$. The proof divides
  by $k'>0$ and only assumes $0\le c\le1$.

### Scope exclusions

- P.M36592 lines 47–63 and 118–146 use the source filtration distance
  formula and concrete family laws. The reading supplies an abstract
  distance identity and a separate level system.
- P.M54853 lines 18–32 and 100–138 use the archived joint uniform law.
  The [sampling argument](RationalAbc/ExchangeUniformity.lean#L119-L134)
  supplies the two-row marginal and local composition separately. It
  [derives the single shear law](RationalAbc/ExchangeUniformity.lean#L140-L145)
  by postcomposition. These steps are outside the ten comparisons.
- P.M78494 lines 18–132 and 158–256 use geometric interpolation.
  The [projective construction](RationalAbc/ProjectiveExchange.md)
  proves the test and the restriction to finite nodes at lines 115–125,
  assuming the projective laws, the pair identity from P.M89833 lines
  71–79 and compatibility with the cone operations. The [window
  calculation](RationalAbc/WindowMoments.md) proves the scalar moment
  identities and derives the segment estimates from a geometric decomposition. The separate
  `single_exchange_comparisons` check in [the abc verifier](scripts/check_abc.py)
  tests the restriction with both sets of quantifiers. The
  [Hadamard argument](RationalAbc/SingleExchange.lean#L494) supplies
  the four-point estimate.
- P.M87647 lines 17–90 and P.M22662 use that original geometry. The
  [sum over pairs](RationalAbc/ExchangeSum.lean#L160) in the teaching
  edition uses an abstract interpolation and an elementary exchange bound.
- P.M27798, P.M06879 and P.M78325 retain additional level and size
  constructions beyond the numerical statements listed here. P.M11504,
  P.M46990, P.M68397 and P.M68977 also contain substantial unrelated
  declarations beyond their selected definitions.

## Uniform transfer

The ten modules have 144 mapped declarations. Five small replays keep
the memory cost down and isolate repeated private names. The two
support tables check [heights](data/abc-transfer-heights.tsv) and
[Witt coordinates](data/abc-transfer-coordinates.tsv) separately.
Follow the maps for [input bounds](data/abc-transfer.tsv),
[point estimates](data/abc-transfer-point.tsv),
[Witt products](data/abc-transfer-witt.tsv),
[descent](data/abc-transfer-descent.tsv) and
[inverse specialization](data/abc-transfer-inverse.tsv).

The descent and inverse comparisons keep the archived definitions and
apply the translated proofs to the original theorem statements. This
checks that the new proofs have the required types without rerunning the
archived tactics. The same method covers the stage and Bézout comparisons.

In P.M69338, lines 82–85 set one coordinate to one by polynomial
evaluation. The comparison uses the reading names of the polynomial
type, extended variables and homogenizing coordinate in that definition.
It checks the types and values of all three dependencies before checking
[the substitution itself](RationalAbc/UniformTransfer/Descent.lean#L132).
The inverse and Bézout statements then use the checked substitution
directly. This avoids expanding two copies of the same algebra map.
In P.M46574 the verifier uses the archived polynomial type for the
result of the substitution. This lets Lean resolve multiplication
by the existentially quantified polynomial factor.

| Source | What to look for in the proof |
| --- | --- |
| P.M44798 | [Extended point](RationalAbc/UniformTransfer/ExtendedSystem.lean#L130). A positive factor value $v$ gets four coordinates. For $b=\lfloor\log_q v\rfloor$ with $q\ge2$ and common exponent $I$, they store $v$, $q^b$, and the remainder and quotient of $q^{I+b+1}$ divided by $v$. |
| P.M14996 | [Input bounds](RationalAbc/UniformTransfer/InputBounds.lean#L106). Multiplying the modulus by every active factor value makes each value divide it. The logarithmic height cost is bounded by summing at most $k^2$ contributions of at most $J/4$ apiece, in addition to the original $kJ$ bound. |
| P.M21381 | [Division relation](RationalAbc/UniformTransfer/Relations.lean#L184). The quotient times the value plus the remainder equals the power of $q$ being divided. After rescaling, the homogenizing coordinate puts the two products over this same denominator, so their sum is one. |
| P.M65297 | [Coordinate estimates](RationalAbc/UniformTransfer/PointAdmissible.lean#L327). At height $4kJ$, each coordinate needs two estimates. The exponent times $\log q$ must fit the weight budget, and the residual height times $Q$ must fit the height budget. |
| P.M51259 | [Truncation and inversion](RationalAbc/UniformTransfer/SubstitutionDescent.lean#L71). In characteristic $p$, the $n$th power of a Verschiebung vanishes after truncation to length $n$. A separate finite binomial identity inverts $(1+m)^k$ whenever $m^n=0$. |
| P.M93719 | [Weights of a Witt product](RationalAbc/UniformTransfer/ProductWeights.lean#L91). In every monomial of the $j$th multiplication polynomial, each input separately contributes weight $p^j$ when coordinate $i$ gets weight $p^i$. No coordinate above $j$ occurs. |
| P.M69338 | [Substitution](RationalAbc/UniformTransfer/Descent.lean#L83). Give the homogenizing variable weight one, the old variables their rounded weights and the factor variables weight zero. The substitution multiplies each old Witt variable by a truncated power series for $(1+T)^{-m}$, where $T$ is the homogenizing tail and $m$ is the rounded weight. |
| P.M05615 | [Dehomogenization](RationalAbc/UniformTransfer/Homogenization.lean#L243). Once the total weighted degree is fixed at $N$, the exponent of the weight-one homogenizing coordinate is determined by all other exponents. Thus setting the coordinate to one and homogenizing back to $N$ recovers the original polynomial. |
| P.M35618 | [Stage parameters](RationalAbc/UniformTransfer/CertificateParameters.lean#L60). At stage $i<s$, the height and multiplicity bounds on at most $k$ factors give $\gamma_i\le k^2/4$. This bounds the rounding cost in $E_i=\lceil D\gamma_i\rceil+nk$, where $D=4(n+1)k^2$, and gives $nk+E_i\le3Dk^3$. |
| P.M76538 | [Specializing the inverse](RationalAbc/UniformTransfer/InverseSpecialization.lean#L201). For $j<n$, the $j$th coefficient of the substituted relation is that of a product of the inverse series and the specialized homogenized relation. The product is Witt multiplication, so this equality concerns a coefficient of the whole product. |

## Substitution and lifting through the stages

The four ledgers cover eight files and 96 declarations, including nine
definitions and abbreviations. The verifier keeps the source definitions
and checks the translated proofs against the original theorem headers,
including the private lemmas. The shared filtration record uses the three
fields in Q.M32042. The final vanishing implication in P.M20350 requires
both the stage lift and the substitution descent. The comparison supplies
both [proved inputs](RationalAbc/UniformTransfer/Assembly.lean#L28-L29)
before checking it against the source statement. The separate P.M00169
comparison supplies [pointwise transfer](RationalAbc/UniformTransfer/Assembly.lean#L32-L34)
to the uniform selection theorem.

The exact-degree spaces in P.M35661 form a grading. The general
`Filtration` interface here does not require them to grow with the index.
A variable of assigned degree d has a Witt coordinate of weight d pʲ at
level j. Homogenizing a monomial uses the difference between the maximum
weight and its own weight. This subtraction in the natural numbers is exact
because the monomial belongs to the support and hence satisfies the maximum
bound.

| Source | What to look for in the proof |
| --- | --- |
| P.M35661 | [Two filtrations](RationalAbc/UniformTransfer/WeightFiltrations.lean#L125). At level j below n the inverse power series uses only positive levels of the homogenizing variable and has degree ≤ (n−1)pʲ. The lifted original relation instead has an exact degree, its rounded degree multiplied by pʲ. |
| P.M51915 | [How substitution changes two bounds](RationalAbc/UniformTransfer/SubstitutionDegrees.lean#L261). If d bounds the ordinary weight and e bounds the rounded weight, the image has coordinate weight ≤ e + (n−1)d and ordinary weight ≤ nd. The level-zero homogenizing variable has exponent zero throughout the image. |
| P.M86572 | [The auxiliary Bézout identity](RationalAbc/UniformTransfer/BezoutIdentities.lean#L181). Split a power of ST + CV between multiples of Tᵃ and Vᴳ. The correction term is a multiple of the lifted relation ST + CV − 1, and all three multipliers have ordinary weight at most 2(a + G). |
| P.M46574 | [A relation times a multiplier](RationalAbc/UniformTransfer/RelationProducts.lean#L302). After substitution and homogenization to budget D = 12(n+1)k⁵, this product lies in the extended relation space multiplied by the weight-≤2D space. The paired product keeps track of which factors carry the relation. |
| P.M67371 | [A lifted factor times a multiplier](RationalAbc/UniformTransfer/FrobeniusLifts.lean#L202). For j < s, the homogenized product lies in the sum of the distinguished factor span and extended relation space, multiplied by the weight-≤2D space. Here D = 12(n+1)k⁵ as for the relation term. |
| P.M69435 | [Descent at one representative](RationalAbc/UniformTransfer/SubstitutionDescent.lean#L273). The congruence at the homogenizer gives a unit modulo p. Scaling cancels the homogenizing power, and equality of the truncated Witt coordinates transfers vanishing back to the original point. |
| P.M39741 | [Lifting an increment](RationalAbc/UniformTransfer/StageLift.lean#L82). For i < s, a polynomial in the new part of stage i + 1 passes the substitution bound. Its homogenization at the stage budget lies in stage i + 1 of the enlarged system. |
| P.M20350 | [Inducting on stages](RationalAbc/UniformTransfer/Descent.lean#L216). Choose a compatible representative modulo pⁿ using p ∤ q. The old summand vanishes by induction, while the new summand is lifted into the extended terminal space and descends from its vanishing there. |
| P.M00169 | [Uniform thresholds](RationalAbc/UniformTransfer.lean#L109). The enlarged cardinality bound is (4s + 2)a. With b the preliminary bound at this cardinality and size 1000k⁸, the square (10⁴k⁸(b + 1))² dominates both thresholds. The replay supplies the proved pointwise implication to the uniform theorem. |

## Witt polynomial calculus

The [42 mappings](data/abc-calculus.tsv) include the private evaluation
map in P.M44118. At line 55, evaluation at zero is the constant
coefficient. The comparison takes the target algebra to be the base ring
in the more general [zero-evaluation theorem](RationalAbc/Elimination/WittRepresentationConvolution.lean#L134).
At lines 75 and 272 the comparison restores the archive’s binder order.

| Source | What to look for in the proof |
| --- | --- |
| P.M44118 | [Composing Witt derivatives](RationalAbc/Certificates/Derivative.lean#L119). Extracting two coefficients in sequence amounts to expanding once in the sum of the two increments. Only indices whose slot degrees add correctly can contribute, giving a finite operator identity independent of the input polynomial. |

## Shearing a pair of labels

The [three source mappings](data/abc-shear.tsv) use the same shear over a commutative ring.

| Source | What to look for in the proof |
| --- | --- |
| P.M17587 | [Shearing the frame](RationalAbc/RankShear.lean#L43). The second entry of each pair stays fixed, so subtracting the same multiple gives a preimage. The last lemma places the coordinate’s level strictly below the common depth bound. |

## Restricting transfers to selected points

The [five source mappings](data/abc-restriction.tsv) cover the full-grid tests and restrictions.
The two helper proofs for [membership in a join](RationalAbc/Product/GridTransfers.lean#L140)
and [the inclusion](RationalAbc/Product/GridTransfers.lean#L154) correspond to
P.M18003 lines 12–24 and 26–38. The three applications on lines 40–63
supply the full-grid proofs to the restriction lemmas.

| Source | What to look for in the proof |
| --- | --- |
| P.M18003 | [Restricting the transfer proofs](RationalAbc/ChosenTransfers.lean#L22). A join of tests gives an intersection of spaces, so removing points weakens membership requirements. The three full-grid proofs now supply the chosen-grid statements, still conditional on congruence monotonicity. |

## Selection predicates

The [ten source mappings](data/abc-predicates.tsv) describe vanishing and prime selection.

| Source | What to look for in the proof |
| --- | --- |
| P.M35199 | [Terminal vanishing](RationalAbc/SelectionPredicates.lean#L23) asks for zero evaluation on the final null space. The module also defines a recursive grid bound, size and relation conditions on the input, and a lattice interpretation in which a join imposes both tests. |
| P.M44363 | [Preliminary selection](RationalAbc/UniformTransfer.lean#L36) chooses q before the numerators and relations, then p before the compatible representatives. The comparison also checks the one-variable squared threshold and transports the five admissibility fields both ways. |

## Witt coordinates

The [coordinate ledger](data/abc-coordinates.tsv) pairs all 29 named declarations of P.M36453 with their standalone translations across the weights, auxiliary, local estimate, weighted point and elimination files. The replay also compares the two anonymous instances for decidable equality and finite enumeration by reflexivity. Seven assignments put the teaching definitions back in the original parameter order for the value checks. No property of the prime, field or depths is added.

| Source | What to look for in the proof |
| --- | --- |
| P.M36453 | [Coordinate weights](RationalAbc/Weights/Coordinates.lean#L53), [Witt addition](RationalAbc/Auxiliary/Calculus.lean#L35) and [seven slots](RationalAbc/Weights/SevenSlots.lean#L15) — A depth d retains indices j < d with weight p^(j+1) / p^d. Extracting a coefficient in the second summand defines the derivative. Depths n,n,n,n,n,n,1 give 6n + 1 coordinates, including one when n = 0. |

## Plane-curve geometry

The [geometry ledger](data/mordell-geometry.tsv) pairs all 67 declarations, including 56 private lemmas and eight definitions or abbreviations. The replay checks the original curve, integral model and polynomial records in both directions before using common carriers for dependent statements. It imports only the mapped teaching modules so that the private lemma `val_aeval_le_one` resolves to the pole-clearing proof. The model construction and pole-clearing results retain their hypotheses.

| Source | What to look for in the proof |
| --- | --- |
| P.M10993 | [`PlaneCurveHeightBound`](MordellPlaneCurves/Basic.lean#L82) — The high-genus condition uses a function field generated by two coordinates over the algebraic closure of ℚ. The bound controls each coordinate separately and includes the field discriminant. |
| P.M57201 | [`pole_clearing_of_local_derivative`](MordellPlaneCurves/PoleClearing.lean#L208) — Factor the polynomial at a simple root. The assumed local derivative estimate controls cancellation at a matching pole order as the fold descends through the exponents. |
| P.M09888 | [`data_of_norm_denominator_bound`](MordellPlaneCurves/ModelAssembly.lean#L362) — Identify the specialized monic equation with the minimal polynomial, compute norms by determinants and use the derivative chain rule. The hypothesis requires each nonzero norm denominator to have degree strictly greater than twice the chart degree. |
| P.M96308 | [`weighted_model_of_auxiliary_results`](MordellPlaneCurves/BranchLocus.lean#L166) — The roots of the auxiliary polynomial Δ bound the finite branch set by 2δ³, giving a shift at most 2δ⁴. The six input estimates yield a model of weight 28δ⁹. |

## Integral approximation, norms and heights

The [ledger](data/subspace-fields.tsv) covers 76 declarations in 6 source modules.
Witness records used as prerequisites are checked by two-way constructor maps before substituting the reading type. The nonnegativity estimate at P.M26910 line 95 shares its reading with P.M52899.

For powers, [P.M26910 line 85](EffectiveSubspace/DirectEstimates.lean#L22) uses `house_pow`, bounds the maximum with one and takes logarithms.
[P.M52899 line 221](EffectiveSubspace/SpineA.lean#L1047) instead iterates the multiplication bound. Both proofs have their own ledger entries.

| Source | What to look for in the proof |
| --- | --- |
| P.M54084 | [`NormAndPlaceLowerBoundsSpec`](EffectiveSubspace/SpineA.lean#L91) — The height of the algebraic norm is bounded by the degree times the logarithmic house. This file states the required estimates. |
| P.M71112 | [`normAndPlaceLowerBoundsSpec`](EffectiveSubspace/SpineA.lean#L186) — Pass from the absolute norm to a lower bound at one infinite place by estimating the other factors by the house. |
| P.M13706 | [`smallIdealElementSpec`](EffectiveSubspace/SpineA.lean#L281) — Find a nonzero element of a nonzero ideal with an infinite-place bound proportional to the absolute ideal norm raised to 1/d. |
| P.M46933 | [`integerApproxRealPlacesSpec`](EffectiveSubspace/SpineA.lean#L489) — Approximate nonnegative target values at the infinite places. The error bound is exponential in the prescribed discriminant term. |
| P.M26910 | [`frameLargeWeightBound_ineqs`](EffectiveSubspace/SpineA.lean#L1247) — Check that the large weight parameter dominates the two explicit shift and exponent costs for N ≥ 2 and q,d ≥ 1. |
| P.M52899 | [`integerLogHeight_prod_le`](EffectiveSubspace/SpineA.lean#L1090) — Bound the logarithmic height of a finite product by the sum of heights, using the maximum with one to include zero. |

## Witness records and the volume reduction

The [ledger](data/subspace-forms.tsv) covers 48 declarations in 6 source modules.
Eight propositions use records. The checker elaborates each original structure, maps all fields in both directions, then replays dependent statements using the reading record. In P.M28830 it updates five projection names on the witness. This verifies the conditional implication, leaving its premises explicit.

| Source | What to look for in the proof |
| --- | --- |
| P.M97191 | [`MultiUnitIntegralWitness`](EffectiveSubspace/SubspaceBranchA.lean#L262) — The eleven fields include the polynomial relations, coefficient and variable bounds, norm targets and nonvanishing constraints. |
| P.M42423 | [`UnitFormParamBounds`](EffectiveSubspace/SubspaceBranchA.lean#L416) — The single-unit cutoff bounds the number of variables and equations and the length d + 1 of the norm constraints. |
| P.M78830 | [`minorCutoff`](EffectiveSubspace/SpineA.lean#L679) — The minor cutoff is 2N! + 64(d + 1)³(u + 1)N. Its value is independent of q and t. |
| P.M04381 | [`UnitFormWitnessAssemblySpec`](EffectiveSubspace/SpineA.lean#L816) — The assembly specification connects the single-unit archimedean, finite-place and minor data to the witness. |
| P.M73054 | [`UniformNFPrimeSelectionReduction`](EffectiveSubspace/SubspaceBranchA.lean#L209) — The prime-selection interface combines a bound B and a degree shift S using (B(S(k)) + 1)(S(k) + 1). |
| P.M28830 | [`volumeFilteredNormalized_of_unitForm_specs`](EffectiveSubspace/SubspaceBranchA.lean#L430) — Given the selection, relaxation, parameter, overhead, witness and ideal membership inputs, the proof contradicts vanishing by checking the zeroth Witt coefficients. |

## Adelic frames and transfer specifications

The [ledger](data/subspace-frames.tsv) covers 77 declarations in 7 source modules.
For the frame parameter, the checker constructs an equivalence of the two three-field records with both inverses by reflexivity. It then uses the reading carrier throughout the dependent statements.

| Source | What to look for in the proof |
| --- | --- |
| P.M77914 | [`AdelicFrame`](EffectiveSubspace/SpineB.lean#L46) — A finite set of finite places and two families of matrices determine the local constraints. This file also defines the Plücker line criterion for exceptionality. |
| P.M30141 | [`ArchimedeanExplicitReduction`](EffectiveSubspace/SpineB.lean#L318) — The descent interface still requires a Galois closure bound, invariance under embeddings and automorphisms, and rational descent. |
| P.M92319 | [`HeightAndMinimaProperties`](EffectiveSubspace/SpineB.lean#L327) — The conjunction includes invariance under nonzero scaling and the height inequality for a nonzero restriction to selected coordinates. |
| P.M07678 | [`archimedean_explicit_bound_of_specs`](EffectiveSubspace/SpineB.lean#L394) — Compose the gap, orthogonality, subspace and descent inputs. The bound is conditional on the individual specifications. |
| P.M70091 | [`archimedean_computable_bound_of_specs`](EffectiveSubspace/SpineB.lean#L628) — Propagate computability of the input functions through the composition. This does not supply the inputs themselves. |
| P.M16428 | [`subspace_decoupled_computable_bound_of_specs`](EffectiveSubspace/SpineB.lean#L730) — The decoupled version also requires computable parameters for its alternative. |
| P.M05519 | [`integral_approximation_bound`](EffectiveSubspace/SpineB.lean#L886) — Approximate simultaneously at the infinite places using the real span of the mixed embedding. |

## Compound matrices, gaps and descent

The [ledger](data/subspace-gaps.tsv) covers 119 declarations in 9 source modules.
For the frame parameter, the checker constructs an equivalence of the two three-field records with both inverses by reflexivity. It then uses the reading carrier throughout the dependent statements.

| Source | What to look for in the proof |
| --- | --- |
| P.M80769 | [`compound_matrix_action_laws`](EffectiveSubspace/BranchB1Helpers.lean#L1513) — Cauchy–Binet gives the compound matrix multiplication law and its action on Plücker coordinates. |
| P.M46662 | [`exists_bounded_nonzero_annihilator`](EffectiveSubspace/BranchB1Helpers.lean#L1836) — Produce a nonzero annihilator when the given rows fail to span the ambient space. |
| P.M76405 | [`weighted_wedge_coordinate_bound`](EffectiveSubspace/BranchB1Helpers.lean#L2056) — Control a weighted wedge coordinate at an absolute value using a finite sum bound and a nonzero frame determinant. |
| P.M23981 | [`filtration_log_terms_le`](EffectiveSubspace/BranchB1Helpers.lean#L2340) — Estimate the logarithmic contribution of the binomial coefficients, factorials and form height. |
| P.M66031 | [`exp_filtration_eq_place_product`](EffectiveSubspace/BranchB1Helpers.lean#L2467) — Identify the exponential of the filtration expression with a product over places. |
| P.M18636 | [`exists_bounded_triangular_correction`](EffectiveSubspace/BranchB1Helpers.lean#L2696) — Construct a bounded triangular correction using the bounds on prefix spans. |
| P.M71222 | [`perturbed_basis_bound`](EffectiveSubspace/BranchB1.lean#L551) — Perturb the basis given a triangular permutation and integral approximation bound. |
| P.M19507 | [`exceptional_gap_criterion`](EffectiveSubspace/BranchB1.lean#L599) — Deduce the gap criterion from the successive minima product estimate with an enlarged constant. |
| P.M63685 | [`galois_closure_bound`](EffectiveSubspace/BranchB1.lean#L1237) — Use bounded monomials in roots to control the field generated by those roots in the Galois closure argument. |

## Successive minima and local lattices

The [ledger](data/subspace-lattices.tsv) covers 81 declarations in 6 source modules.
For the frame parameter, the checker constructs an equivalence of the two three-field records with both inverses by reflexivity. It then uses the reading carrier throughout the dependent statements.

| Source | What to look for in the proof |
| --- | --- |
| P.M99340 | [`exists_successive_minima_family`](EffectiveSubspace/BranchB1Helpers.lean#L212) — Choose a family of successive minima and identify its successive spans with the prefix spans. |
| P.M01130 | [`one_le_scaled_frame_det_prod`](EffectiveSubspace/BranchB1Helpers.lean#L485) — The scaled determinant product is at least one under the integral bounded forms and frame hypotheses. |
| P.M18701 | [`prod_le_det_mul_covolume`](EffectiveSubspace/BranchB1Helpers.lean#L590) — When the transformed open box excludes nonzero lattice points, bound the product of its radii by the absolute determinant times the covolume. |
| P.M43837 | [`exists_local_lattice_covolume_le`](EffectiveSubspace/BranchB1Helpers.lean#L879) — Control the kernel index of the finite-place congruences to obtain a lattice with bounded covolume. |
| P.M89326 | [`successive_minima_product_bound_aux`](EffectiveSubspace/BranchB1Helpers.lean#L1306) — Use a triangular permutation and the local lattice bound to estimate the product of successive minima. |
| P.M52152 | [`successive_minima_product_bound`](EffectiveSubspace/BranchB1.lean#L93) — Absorb the factorial and coefficient estimates into the explicit gap constant. The triangular permutation bound remains an input. |

## Witt polynomial reductions

The [ledger](data/subspace-auxiliary.tsv) covers 29 declarations in 2 source modules.

The ledger checks [the direct substitution proof at P.M51462 line 56](EffectiveSubspace/DirectEstimates.lean#L43).
It bounds each monomial's digit weight by ⌊γpᵐ⌋ before multiplying by c, then converts the filtration level c⌊γpᵐ⌋ back to normalized weight.
The [shorter proof used in the power series reduction](EffectiveSubspace/WittAuxiliary.lean#L303) applies [a general substitution lemma](RationalAbc/Membership/Evaluation.lean#L144) with level ⌊cγpᵐ⌋. Both give the bound cγ.

The auxiliary, minors, linear and shifts checks use the same filtration as the reading.
Lean verifies a two-way conversion with the archived structure in Q.M32042, preserving its family of additive subgroups, the unit at level zero and the multiplication law. This prerequisite earns no extra module credit.

For five private helpers the reading drops an unused primality instance. Two further helpers drop unused finiteness and decidable equality instances. The comparison checks the remaining binders and conclusion.

| Source | What to look for in the proof |
| --- | --- |
| P.M44981 | [`auxiliary_of_counting_margin`](EffectiveSubspace/WittAuxiliary.lean#L160) — Convert index weight to digit-weighted degree to apply the counting margin. The implication assumes that margin. |
| P.M51462 | [`power_series_of_witt_truncation`](EffectiveSubspace/WittAuxiliary.lean#L452) — Reduce the power series assertion to the supplied Witt truncation identity by controlling the degree of the substitution. |

## Loss of weight under differentiation

The [ledger](data/subspace-derivatives.tsv) covers 19 declarations in 2 source modules.
Prerequisite files replayed for these checks receive no extra credit.

| Source | What to look for in the proof |
| --- | --- |
| P.M94782 | [`monomialShiftDerivativeSpec`](EffectiveSubspace/LinearFormReduction.lean#L251) — For a derivative of index weight at most c, the shifted head exponent drops by at most (m + 1)(r₁ + 1)c. |
| P.M44472 | [`frameDerivativeSpec`](EffectiveSubspace/LinearFormReduction.lean#L437) — For a frame with nonzero zeroth determinant coefficient, the lower bound in each individual coordinate drops from δ to δ − c. |

## Auxiliary polynomial in a frame

The [ledger](data/subspace-linear.tsv) covers 35 declarations in one source module.

The checker proves the six conditions on an auxiliary polynomial equivalent to the fields of `AuxSlotProp`.
It applies the reading at the archived signatures in P.M89810, converting the output at line 12 and the hypotheses at lines 187 and 291.
It restores binder order for the grading definition at line 83 and the support lemma at line 340. Lean also compares the grading definition's value.
The axiom audit uses the translated declarations themselves.

| Source | What to look for in the proof |
| --- | --- |
| P.M89810 | [`frameAuxiliaryPolySpec`](EffectiveSubspace/LinearFormReduction.lean#L2588) — Apply the counting margin with q + 1 frames, including the identity. Transfer the integer weight estimates back to normalized Witt coordinate weights. |

## Elimination through two selected coordinates

The [ledger](data/subspace-minors.tsv) covers 96 declarations in 6 source modules.
The two private injectivity lemmas in P.M92045 and P.M98171 share a source name. The checker renames the second inside the replay and compares both to the same reading. Three private helpers omit unused primality instances.

| Source | What to look for in the proof |
| --- | --- |
| P.M41134 | [`TwoSlotWeightBoundSpec`](EffectiveSubspace/EliminationWittLift.lean#L142) — After fixing two distinct slots, taking a coefficient in the other variables subtracts its scaled complementary weight. |
| P.M53107 | [`minorAdjugateSystemSpec`](EffectiveSubspace/EliminationWittLift.lean#L397) — Use the adjugate system for the array of distinct Witt variables to obtain the signed minor relations. |
| P.M56317 | [`idealMembershipTransferSpec`](EffectiveSubspace/EliminationWittLift.lean#L613) — Transfer membership at all specializations over an infinite field to the universal evaluation, controlling the weights of the coefficients. |
| P.M92045 | [`twoSlotWeightBoundSpec`](EffectiveSubspace/EliminationWittLift.lean#L922) — For a nonzero polynomial choose a nonzero two-slot coefficient minimizing the complementary weight. |
| P.M98171 | [`complementCoeffExtractionSpec`](EffectiveSubspace/EliminationWittLift.lean#L1312) — Extract the complementary coefficient after shifting. The factor in front of the two-slot evaluation has exponent (m + 1) times the complementary weight. |
| P.M06270 | [`minorEliminationIdeal_of_specs`](EffectiveSubspace/EliminationWittLift.lean#L1460) — The final implication still takes two-variable elimination as input, alongside the four specifications proved in the preceding modules. |

## Weighted series and counting

The [ledger](data/subspace-series.tsv) covers 15 declarations in 2 source modules.
Prerequisite files replayed for these checks receive no extra credit.

| Source | What to look for in the proof |
| --- | --- |
| Q.M56457 | [`pole_series_bound`](EffectiveSubspace/LinearFormReduction.lean#L1269) — The pole estimate uses a parameter z with z^(2T) = 1/2 and a truncation depth satisfying m + 1 ≤ 4^h. |
| P.M89119 | [`multiSlotMargin`](EffectiveSubspace/LinearFormReduction.lean#L1428) — With the two powers-of-two bounds on the number of constraints, use b + 1 + 2c′ for the margin parameter and 4^⌊(l+b+1)/2⌋ − 1 for the depth. |

## Shifts in a local filtration

The [ledger](data/subspace-shifts.tsv) covers 9 declarations in 2 source modules.

Lean checks the five fields of the local filtration predicate in both directions.
The checker uses this equivalence at Q.M43683 line 41 and Q.M63779 line 39, along with the auxiliary polynomial equivalence for the latter.
Three weight identities in Q.M63779 (lines 20, 30 and 33) omit an unused primality instance in the reading. The comparison retains every other binder.
The axiom audit uses the translated declarations themselves.

| Source | What to look for in the proof |
| --- | --- |
| Q.M43683 | [`exists_shiftProdVec_decomposition`](EffectiveSubspace/LinearFormReduction.lean#L2020) — Separate a distinguished coordinate with exponent prime to p, assuming E bounds every eᵢ + m + 1. |
| Q.M63779 | [`evSlots_pole_filtration`](EffectiveSubspace/LinearFormReduction.lean#L2194) — Move the shifted pole estimate through evaluation, assuming the coefficients from the base field lie in filtration level zero. |

## Multivariate specialization

The [ledger](data/subspace-specialization.tsv) covers 43 declarations in 3 source modules.
The comparison checks the two strengthened weight lemmas after removing the unused primality instance from their source signatures.

| Source | What to look for in the proof |
| --- | --- |
| P.M88377 | [`MultivariateSpecializationSpec`](EffectiveSubspace/MultivariateSpecialization.lean#L45) — The target replaces the binary forms by pure powers in the second variable and raises the index of the null filtration from 1 to d + 1. |
| P.M33011 | [`nullFiltration_chain`](EffectiveSubspace/MultivariateSpecialization.lean#L219) — Iterate filtration membership under the budget 2kStep ≤ k. The first two weight helpers discard an unused primality assumption in the reading. |
| P.M20152 | [`multivariateSpecializationSpec`](EffectiveSubspace/MultivariateSpecialization.lean#L736) — Use the step ideal identity to specialize the individual binary forms and the filtration chain to combine the steps. |

## Counting number fields

The [twelve-module map](data/classgroups.tsv) covers 58 named declarations
including 39 definitions and abbreviations. The replay separately checks
the anonymous number field instance from P.M51584, the export in P.M26212
as a dependency and the 20 declarations of the [published statement](ClassGroupsAndFields/Statement.lean).
Only the twelve complete proof modules enter the ledger. The last proof
in [the overview](ClassGroupsAndFields.lean) composes the two reductions.
The counting bound for fields unramified outside m remains a hypothesis.

| Source | What to look for in the proof |
| --- | --- |
| P.M51584 | [Embedded fields](ClassGroupsAndFields/Basic.lean#L27) are finite-dimensional subfields of one algebraic closure. Distinct conjugates count separately. Each qualitative bound allows every positive ε and requires a finite set. |
| P.M78240 | [Adding a cutoff](ClassGroupsAndFields/Basic.lean#L65) introduces a second parameter M with m ≤ M. The constant must work for every such pair. |
| P.M41859 | [Discriminants and inertia](ClassGroupsAndFields/Basic.lean#L77) are linked by propositions. One combines the existence of an inertia element with divisibility controlled by its permutation index. These are definitions of the inputs to later proofs. |
| P.M23269 | [Explicit bounds](ClassGroupsAndFields/Basic.lean#L131) take ε = 1/(g+1). A separate transformation of the constant accounts for the extra power parameter in the torsion estimate. |
| P.M47634 | [Implications between counts](ClassGroupsAndFields/Basic.lean#L184) identify where a change of constant or a discriminant hypothesis enters. Multiplicity and the nearly linear bound both use the original constant. |
| P.M50657 | [A fixed absolute discriminant](ClassGroupsAndFields/FixedDiscriminant.lean#L16) D forces every prime divisor of the discriminant to divide D. Apply the bound with m = D for D positive and pass finiteness and the cardinality bound to the subset. |
| P.M58567 | [Grouping by absolute discriminant](ClassGroupsAndFields/NearlyLinear.lean#L23) gives at most ⌊X⌋ finite families because the discriminant is nonzero. For 1 ≤ X each contributes at most C d g times X^ε, giving exponent 1 + ε after summation. |
| P.M09632 | [Removing the discriminant cutoff](ClassGroupsAndFields/RemoveCutoff.lean#L49). Assume the discriminant divisibility law and the cutoff count. For a degree $d$ field with discriminant primes dividing $m$, use the cutoff $m^{d^2+1}$. Taking the saving parameter $(d^2+1)(g+1)-1$ cancels $d^2+1$ in the exponent and leaves $m^{1/(g+1)}$. |
| P.M14822 | [Bounding the radical](ClassGroupsAndFields/MalleUpper.lean#L20-L62). Suppose each ramified prime contributes a nonzero index whose prime power divides the discriminant. If every nonzero index is at least a, pairwise coprimality lets us multiply the divisibilities and bound the a-th power of the radical by the absolute discriminant. |
| P.M64306 | [Counting possible radicals](ClassGroupsAndFields/MalleUpper.lean#L65-L115). For positive a and an absolute discriminant at most X, take the union over integers from 1 through ⌊X^(1/a)⌋. Applying the count for fields unramified outside each integer contributes the other exponent, 1/(g+1). Both that count and the index divisibility law remain hypotheses. |
| P.M99130 | [Separate the generators of torsion classes](ClassGroupsAndFields/TorsionClasses.lean#L25-L98). The ideal of each generator is an ℓth power, so all its prime exponents are multiples of ℓ. If two generators differ by an ℓth power in the field, clearing its denominator gives equal ℓth powers of ideals. Positivity of ℓ permits cancellation, so the original classes coincide. |
| P.M04926 | [Apply the power-class count](ClassGroupsAndFields/TorsionClasses.lean#L105-L118) with the absolute discriminant as the exceptional modulus. Nonvanishing of the discriminant gives a positive modulus, and every prime dividing the discriminant divides that modulus. The family of distinct power classes then bounds the cardinality of the ℓ-torsion subgroup. |

## Stage predicates

The [stage ledger](data/abc-stage-predicates.tsv) compares all 32 definitions and abbreviations in P.M41697, including their values.
At line 52 the reading abbreviates the balance condition specialized to the homogeneous certificate. Lines 107 and 115 also fix prime selection with terminal vanishing.
The [balance and cutoff definitions](RationalAbc/LargeCase.lean#L45-L54) retain the positivity and degree hypotheses. The cutoff uses two stages and the same bound B twice.
[Certificate construction](RationalAbc/Certificates/Construction.lean#L69-L74) takes [auxiliary polynomial existence](RationalAbc/Auxiliary/Basic.lean#L116) and [elimination](RationalAbc/Certificates/Construction.lean#L30-L37) as inputs.
In the weight transfer statement the [lift](RationalAbc/Certificates/Lift.lean#L148-L155) fixes coefficients and sends each variable to the pᵐ-th power of its zeroth digit at depth m + 1. This substitution makes sense over any field.

| Source | What to look for in the proof |
| --- | --- |
| P.M41697 | [The two stages](RationalAbc/WeightedPoint/StagePredicates.lean#L22). Stage zero uses the bases in the factorizations. The next stage uses Y and X + Y. The second membership condition singles out the lift of (Y(X + Y))^(2κ + 1) for the vanishing test. |

## Standalone local estimates

The [scale](data/abc-scale.tsv), [box mass](data/abc-box-mass.tsv), [duality](data/abc-duality.tsv) and [congruence](data/abc-congruence.tsv) comparisons cover 17 theorem statements, including 13 private helpers. Lean applies the standalone proofs at the archived headers. The checks share the box and scale records, the two inductive types for constraints and their lattice expressions, and the recursive substitution and map after checking the corresponding source declarations under renaming. A separate equivalence transfers the translated-span hypothesis in both directions using all five fields of the duality record. These checks do not certify the optional integration files with their original imports.

| Source | What to look for in the proof |
| --- | --- |
| P.M50915 | [Eight scale inequalities](RationalAbc/LocalEstimate/Scale.lean#L68) — For b coordinates set N = eσ/(2bna) and Δ = eN/(2b). The large-scale hypothesis σ ≥ 320b³na/e² forces Δ ≥ 80b. Together with e ≤ 1/4 and a ≥ 3 it controls the truncation and shift costs. |
| P.M38660 | [Gaussian box masses](RationalAbc/LocalEstimate/Boxes.lean#L268) — Under the scale inequalities, bound the shifted-to-reference mass ratio by exp(1/(2b)) in each of b independent pairs. Their product stays below 3. The same statement bounds the probability of a large second coordinate by 1/σ. |
| P.M30284 | [Common vanishing](RationalAbc/LocalEstimate/TranslatedSpan.lean#L59) — Assume the five duality laws and 0 < N ≤ p. The vanishing premise places the image of the point representative in the image of a sum of translated spaces. Lifting back costs a kernel term of dual weight at least N. |
| P.M13441 | [Congruent points](RationalAbc/LocalEstimate/Transfer.lean#L29) — In slot l the two integer assignments agree modulo p raised to the slot depth. Opposite threshold shifts cancel at each leaf, and the induction transports membership through the reversed joins and meets. |

## Constraint spaces and prime selection

The [ledger](data/abc-constraints.tsv) covers 17 declarations. The zero exponent condition for small vertices enters with [admissible data](RationalAbc/PreliminaryRules.lean#L128). The replay compares twelve definition values, maps both constructors of the constraint type, checks three records in both directions and proves equivalence of the seven rule conditions. Dependent definitions then use the corresponding shared carriers. The expression tree and its imported operations are checked against their renamed source text.

| Source | What to look for in the proof |
| --- | --- |
| P.M56484 | [Constraint spaces](RationalAbc/LocalEstimate/ConstraintSpaces.lean#L37). The dimension gained by adjoining the first dual subspace to the second is directional. For [rational selection](RationalAbc/PrimeSelection.lean#L42) the evaluations must be positive and pairwise coprime at each step. The test uses the [final vanishing space](RationalAbc/WeightedPoint/Vanishing.lean#L59). The [number field version](EffectiveSubspace/SubspaceBranchA.lean#L44) additionally requires a product of Witt-valued maps realizing the norm. Both are propositions. |

## Rigidity and orthogonal products

The [22 mappings](data/abc-orthogonal.tsv) cover three modules.
The replay shares the metric and geodesic operations and checks
the three cone fields before identifying their type. Its geodesic
composition helper specializes the initial parameter to zero, the only
case used by the archived proofs.

| Source | What to look for in the proof |
| --- | --- |
| P.M16536 | [Flat triangle rigidity](RationalAbc/Lifts/FlatTriangle.lean#L82). Equality at an interior point propagates to both ends of the parameter interval. The one-third point on a median forces equality with the next vertex distinguished. Apply this rotation to a subtriangle to recover the distance between two side points. |
| P.M67763 | [A box translation](RationalAbc/Lifts/BoxTranslation.lean#L40). Polarization expresses the midpoint pairing and norm in terms of the box sum. Additivity with the translating vector makes the midpoint inequality sharp. The two translated points are twice the midpoints in that flat triangle. |
| P.M39748 | [Orthogonal products](RationalAbc/Lifts/OrthogonalCones.lean#L124). Orthogonality gives an upper bound for both squared diagonals. Translations preserve side lengths and carry the midpoint to the midpoint. The resulting common diagonal midpoint gives a matching lower bound for their sum, forcing the product identities for distance, pairing and box addition. |

## Concrete lift estimates

The [five comparisons](data/abc-geometry-lifts.tsv) include the three private distance lemmas. The checker reconstructs the support blocks from project 11, checks their [name substitutions](data/local-geometry-names.tsv) and replays the two complete archived arguments at the common concrete types. The [Gaussian cells, projections, polynomial actions and lifts](RationalAbc/LocalEstimate/GeometryModel.lean#L173) retain their original laws. The claims concern any setup satisfying those laws. Existence of a suitable setup is a separate step.

| Source | What to look for in the proof |
| --- | --- |
| P.M45432 | [Length comparison](RationalAbc/LocalEstimate/GeometryLifts.lean#L32) — Apply the [lattice argument](RationalAbc/LocalEstimate/LiftLength.lean#L20) to the [concrete lift](RationalAbc/LocalEstimate/GeometryModel.lean#L508). Two one-sided errors in [0, η] differ by at most η. Modularity bounds the join defect by 2η. |
| P.M83716 | [Propagation through a word](RationalAbc/LocalEstimate/GeometryLifts.lean#L60) — Each node reserves 2η. At a join the two child reserves pay for the defect and the parent reserve. Meets lift exactly on the interval. With η = 1/(4σ) the error is at most 5b/σ per leaf. [The statement](RationalAbc/LocalEstimate/GeometryModel.lean#L529) retains the scale, length, weight and threshold inputs even though the induction does not use the scale estimate. |

## Subspaces and lattice valuations

The [lattice ledger](data/abc-lattice-model.tsv) maps 469 declarations across 17 complete modules. The [support replay](scripts/check_geometry_support.py) elaborates the renamed archive blocks in a second namespace. It aligns the namespace of each local reference and structure projection before asking Lean's kernel to compare declaration types and all 65 definition values. It checks the 20 constructors of 15 inductive types, structures and classes separately. The three anonymous instances are identified by source line and generated Lean name. Both modularity instances are proofs, so neither is counted as a definition value.

The [source adapter](scripts/check_local_geometry.py) retains the finite-index hypotheses explicitly in seven statements, labels an unused idempotence assumption and simplifies three tactic lines. The descent of a morphism to a subquotient has a local 600,000 heartbeat budget. These edits leave the mathematical requirements unchanged.

| Source | What to look for in the proof |
| --- | --- |
| P.M64373 | [Matrix actions](RationalAbc/LocalEstimate/GeometryLattices.lean#L37) — Rows index the output coordinates. A row of the selection matrix has a single 1, so the induced linear map simply reindexes the tuple. |
| P.M52415 | [Admissible subspaces](RationalAbc/LocalEstimate/GeometryLattices.lean#L132) — A model selects submodules of each finite power. Closure under finite meets, joins, matrix images and inverse images makes it possible to express a simultaneous system of linear constraints. |
| P.M80787 | [Morphisms on generators](RationalAbc/LocalEstimate/GeometryLattices.lean#L409) — A morphism preserves the two lattice operations and commutes with matrix images and inverse images. Induction on generated subspaces extends agreement on the generators. |
| P.M03434 | [Relative length](RationalAbc/LocalEstimate/GeometryLattices.lean#L468) — The relative size takes values in the extended nonnegative reals. Additivity is imposed on nested subspaces. Strictness detects inclusion from zero relative size, while finiteness bounds the length of the one-coordinate space. |
| P.M63154 | [Submodule transport](RationalAbc/LocalEstimate/GeometryLattices.lean#L528) — Pull a submodule back through a quotient and then push it forward along an inclusion. Surjectivity and injectivity make this operation reflect the order. |
| P.M31575 | [Subquotients and morphisms](RationalAbc/LocalEstimate/GeometryLattices.lean#L854) — Subspaces of a subquotient correspond to subspaces between the row products of the lower and upper bounds. A model morphism carrying those bounds to the target bounds therefore induces a morphism on the quotients. The same construction descends a group action preserving both endpoints. |
| P.M06216 | [Linear maps via their graphs](RationalAbc/LocalEstimate/GeometryLattices.lean#L900) — The first coordinate of the graph takes every value, and only the zero pair has first coordinate zero there. These properties let one transport linear maps along a morphism of subspace models. |
| P.M19394 | [Endomorphism algebra](RationalAbc/LocalEstimate/GeometryLattices.lean#L1097) — Addition and composition preserve admissibility of graphs. The resulting algebra acts on admissible subspaces by image and inverse image. |
| P.M56427 | [Finite systems of equations](RationalAbc/LocalEstimate/GeometryLattices.lean#L1249) — Express membership in a generated subspace by introducing a finite tuple x satisfying coordinate conditions and kx = 0, then projecting it via p. Additional coordinates encode the witnesses for sums. |
| P.M84607 | [Matrix presentation and descent](RationalAbc/LocalEstimate/GeometryLattices.lean#L1350) — Index the auxiliary variables and equations by finite ordinals. A second argument factors a morphism through a surjective one when it is constant on each fiber. |
| P.M47759 | [Coordinate selection](RationalAbc/LocalEstimate/GeometryLattices.lean#L1388) — A matrix whose chosen entry in each row is 1 and whose other entries vanish acts by extracting the chosen coordinates. The membership descriptions of images and preimages give their order adjunction. |
| P.M60539 | [Splitting a projection](RationalAbc/LocalEstimate/GeometryLattices.lean#L1453) — For an injective choice of coordinates, the selection matrix times its transpose is the identity. The transpose supplies a right inverse for the action. |
| P.M51352 | [Relative lengths of stacks](RationalAbc/LocalEstimate/GeometryLattices.lean#L1690) — Intersect one coordinate at a time and use additivity along the intermediate subspaces. The relative length of a stack becomes a sum over its coordinates. |
| P.M01175 | [Distance on a valued lattice](RationalAbc/LocalEstimate/GeometryLattices.lean#L1777) — Relative length subtracts the value of the meet from the value of the first element. The symmetric distance subtracts the value of the meet from the value of the join. |
| P.M54777 | [Meets of two decreasing families](RationalAbc/LocalEstimate/GeometryLattices.lean#L1836) — Induct on the combined number of pairs in two finite sets. A common upper bound on the cross-meets also bounds the meet of the two finite joins. |
| P.M49428 | [Contraction under a common join or meet](RationalAbc/LocalEstimate/GeometryLattices.lean#L1972) — The two relative lengths sum to the lattice distance. Applying the same join or meet on both sides contracts that distance, and the relative triangle inequality gives the symmetric one. |
| P.M96151 | [Real-valued length](RationalAbc/LocalEstimate/GeometryLattices.lean#L2282) — Bound the length of the full space using its finite coordinate count. After ruling out infinity one can pass to real values, prove strict monotonicity and obtain the valuation needed for a lifted space. |

## Coordinate removal and elimination over the base field

The [four proofs](data/abc-removal.tsv) use [ten further predicates](data/abc-removal-predicates.tsv). The replay reads all four files and supplies shared derivative lemmas at their original statements. Each result has exactly its archived inputs.

| Source | What to look for in the proof |
| --- | --- |
| P.M81542 | [Removing a higher coordinate](RationalAbc/Elimination/CoordinateRemoval.lean#L86). A prime ideal disjoint from the smaller support gives a contradiction. An irreducible factor in the prime must use the chosen coordinate. The gap in weights puts a nonzero level-zero derivative in the same prime. Elimination from this pair gives a nonzero element of the smaller support. |
| P.M21694 | [Iterating removal](RationalAbc/Elimination/LevelZeroInduction.lean#L108). Choosing a maximal positive level preserves downward closure. There are $rm$ deletions, each costing $2δ$. The last ideal-power estimate costs another $δ$. |
| P.M04806 | [Algebraically closed fields](RationalAbc/Elimination/ClosedFieldElimination.lean#L50). Clear the normalized weights by multiplying by $p^m$ and descend from the ideal power to the ideal. Choosing a nonzero homogeneous component preserves the support and ideal conditions. Its lift needs at most $r$ more units of derivative weight. |
| P.M63074 | [Descent to the base field](RationalAbc/Elimination/BaseFieldElimination.lean#L127). Choose a linear functional detecting a nonzero coefficient. It commutes with lifting and with multiplication by the original derivative generators, which suffices to descend the certificate. |

## Opposite points and box translations

The [19 opposite-point mappings](data/abc-opposite.tsv) replay P.M19375 with its own predicate for cancellation of the two pairings.
Five comparisons apply the reading theorems under the original binders.
Symmetry, the zero test and closedness omit an unused Hadamard hypothesis.
The two scaling lemmas introduce that hypothesis after the three points.

| Source | What to look for in the proof |
| --- | --- |
| P.M19375 | [Opposite points](RationalAbc/Lifts/OppositePoints.lean#L85). Superadditivity gives a nonpositive sum of the two pairings. Where it vanishes, the inequalities for the two signs force additivity. Adding one sign and then the other recovers the point. Translation in either direction cannot increase distances, so each translation is an isometry on this set. |

## Completing measured systems

The [completion ledger](data/abc-measured-completion.tsv) covers 182 declarations in nine modules. The [replay](scripts/check_measured_completion.py) reconstructs the archived proofs in a second namespace with the same 17 concrete [lattice prerequisites](data/abc-lattice-model.tsv). It compares 182 declaration types, 37 definition values and three constructor types after aligning the namespaces. Three explicit namespace resets are preserved, including the dense image predicate and its extension theorem in P.M76425. The lattice prerequisites earn no extra credit in this suite.

| Source | What to look for in the proof |
| --- | --- |
| P.M72098 | [Forgetting fresh coordinates](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L159) — A compatible preorder extends to submodules given by finitely many coordinates. If the conclusion and the remaining constraints avoid a fresh injective family, project that family out of the extra constraint. |
| P.M11853 | [Eliminating formal witnesses](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L341) — Every generator requires its inputs to satisfy a condition implied by generators at smaller depth. Removing a maximal generator preserves each consequence supported away from its outputs. Iterate this step over a finite set. |
| P.M12098 | [Presenting the quotient model](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L535) — The proposed image of the bottom submodule may be nonzero. Quotient the coefficient module by its one-coordinate null space. The resulting map preserves joins, meets and matrix operations and reflects inclusion of the proposed images. |
| P.M16174 | [Realizing the compatible order](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L606) — Take tuples of finite linear combinations of formal coordinates whose membership is derivable. To reflect the preorder, introduce a nullary generator and eliminate other witnesses. This gives the surjective morphism via the quotient presentation. |
| P.M93497 | [Surjectivity on every finite power](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L635) — Expose the realization theorem on submodule models. For each finite index type the map is surjective on admissible submodules, and the given preorder is exactly the pullback of inclusion. |
| P.M71159 | [Relative length and Cauchy sequences](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L785) — The two directed lengths sum to an extended pseudometric. Order completeness gives convergence for sequences with finite total step length and then completeness for the pseudometric. Conversely, bounded monotone and antitone sequences satisfy the needed Cauchy bounds. |
| P.M54279 | [The quotient by zero relative length](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L889) — If the model is complete, realize zero directed length as inclusion and descend the lengths along the surjection. Separately, two morphisms to strict complete models admit a unique comparison when the first has dense image and the second rescales lengths by a fixed nonnegative factor. |
| P.M68011 | [Dense extension by ultralimits](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L1137) — Take the diagonal morphism into a constant ultraproduct along an ultrafilter refining the tail filter on the naturals. Every Cauchy sequence from the original system has a limit there. Pass to the image closure and then the strict quotient. |
| P.M76425 | [Completion and dense morphisms](RationalAbc/LocalEstimate/MeasuredCompletion.lean#L1198) — The public theorem gives a morphism with dense image into a strict complete model, preserving all relative lengths. A second statement forgets density. The unique extension theorem requires the scaling identity on every finite power. |

## The determinant and the closed support bound

The [box ledger](data/abc-box-norm.tsv) covers the two records and their surrounding definitions as well as the determinant proof. The replay transports the three shift fields and the six elimination fields in both directions, then uses their shared forms in later declarations. The [power ledger](data/abc-support-power.tsv) covers the subsequent application.

| Source | What to look for in the proof |
| --- | --- |
| P.M90124 | [Elimination data](RationalAbc/Elimination/EliminationData.lean#L29). The outer variables label the coordinates to eliminate. Their box exponents have a common weighted degree $g$, strictly above the degree bound on the generating subspace. A nonzero witness supported on the remaining variables is assumed. |
| P.M78287 | [Taking the norm](RationalAbc/Elimination/DeterminantPower.lean#L225). The relation makes the norm divide a power of the auxiliary polynomial. This preserves support of the leading coefficient. In the determinant expansion, each permutation uses every low-weight row once, and the sums of row and column weights cancel. |
| P.M71548 | [Power bound](RationalAbc/Elimination/ClosedSupportPower.lean#L62). The exponent of the ideal counts a closed simplex. The smaller open simplex gives a volume lower bound. This absorbs the product of the box widths at a cost of $k!e^k$ per unit of exponent, with $k$ the number of excluded coordinates. |

## Constructing the leading coefficient relation

The [ledger](data/abc-leading-coefficient.tsv) covers three source modules. The replay includes the weighted filtration from P.M72643, already counted in the polynomial suite.

| Source | What to look for in the proof |
| --- | --- |
| P.M07592 | [Choosing the parameter relations](RationalAbc/Elimination/ParameterSpace.lean#L94). The projection onto constant coefficients has one independent pure power per outer variable. Preserving that image in a space with at most one additional dimension leaves a kernel generated by at most one element. |
| P.M90908 | [Clearing denominators](RationalAbc/Elimination/ComplementField.lean#L262). Invert the nonzero polynomials in the retained variables. Clearing the denominators in the ideal membership produces a polynomial whose leading coefficient is the common denominator, since the localized relation was monic. |
| P.M79590 | [Leading coefficient relation](RationalAbc/Elimination/LeadingCoefficient.lean#L390). The given witness becomes a unit over the fraction field. The strict drop in weight modulo the chosen generators then gives a finite module and a monic relation. Clearing denominators returns to the original ring. |

## Assembly of grid extension and elimination

The [ledger](data/abc-elimination.tsv) covers both files. The replay supplies each of the 27 imported theorem statements with the corresponding standalone proof, then replays the archived assembly and both projections. The grid here has the factorial bound from P.M18430. The other grid, with the recursive bound, needs a separate argument.

| Source | What to look for in the proof |
| --- | --- |
| P.M00775 | [The two branches](RationalAbc/Elimination/Assembly.lean#L43). The determinant and complement translation give the supported power bound. Removing higher coordinates then gives the level-zero reduction used in both branches. The grid proof proceeds by dimension and the certificate proof by descent to the base field. |
| P.M85002 | [Supplying all 27 inputs](RationalAbc/Elimination/Assembly.lean#L66). The first projection extends vanishing from the factorial grid to all integer points. The second produces a homogeneous certificate over any field of characteristic $p$ under the size and polynomial hypotheses of P.M18430. |

## The polynomial score on the projective line

The [13 mappings](data/abc-projective-score.tsv) compare every definition,
including its value. This file poses the extremal problem. Existence of
a maximizing pair and the limit of its normalized score are separate results.\nThe [21 bounds and identities](data/abc-score-bounds.tsv) replay the\noriginal proofs with those same score definitions.

| Source | What to look for in the proof |
| --- | --- |
| P.M64412 | [Polynomial pairs and weights](RationalAbc/ProjectiveScore.lean#L27-L81). The quotient is g/f. Test the equation g − vf at a finite target v and f at infinity. At an infinite input the order is the degree deficit. A zero equation earns full weight, and the total subtracts twice the larger degree. The diagonal problem takes each input as its own target. |
| P.M64846 | [Bounds for constant weights](RationalAbc/ProjectiveScoreBounds.lean#L135-L187). For a constant coprime pair at most one target equation vanishes, so at most one node earns the positive weight. In positive degree D each order is at most D, which bounds each score by min(a, 2D − a) ≤ D. With two nodes the penalty of 2D absorbs their combined score in either case. |

## Real filtrations of a valued lattice

The [filtration ledger](data/abc-lattice-filtrations.tsv) maps 114 declarations in six modules. The [replay](scripts/check_filtrations.py) rebuilds the three required lattice modules in a separate namespace before elaborating the renamed archive blocks. It compares all 114 types, 19 definition values and four constructors. The anonymous lattice instance is identified by its source line and given an explicit name in both versions. The expression for the distance is defined here. The metric axioms occur later in P.M53332.

| Source | What to look for in the proof |
| --- | --- |
| P.M50206 | [Variation under joins and meets](RationalAbc/LocalEstimate/LatticeFiltrations.lean#L60) — Joining two inputs and meeting them produce two distances whose sum is bounded by the sum of the original distances. Use the valuation identity for a common second argument, then the triangle inequality. |
| P.M81685 | [The candidate distance](RationalAbc/LocalEstimate/LatticeFiltrations.lean#L131) — A filtration is a decreasing family indexed by the reals with a left limit condition and integrable weighted tails. Integrate relative length against a shifted filtration, add the two directions, then integrate over positive shifts, multiply by two and take the square root. |
| P.M29834 | [Tail criteria](RationalAbc/LocalEstimate/LatticeFiltrations.lean#L220) — Estimate the valuation at positive indices and the valuation deficit at negative indices by functions tending to zero with integrable first moments near positive infinity. These bounds also force the supremum and infimum of the family. |
| P.M39137 | [Closure under transformations](RationalAbc/LocalEstimate/LatticeFiltrations.lean#L434) — For a monotone function of at most linear growth, take the join of steps whose transformed index exceeds or equals the requested level. Establish the left limit and control both tails by rescaled originals. |
| P.M92571 | [Finite-range filtrations](RationalAbc/LocalEstimate/LatticeFiltrations.lean#L503) — For a finite range, choose a level attaining the top and include the last supporting level of each nonbottom value. Sorting these finitely many indices gives a strictly increasing list whose upper tails recover every step by a join. |
| P.M59505 | [Constructing and restricting filtrations](RationalAbc/LocalEstimate/LatticeFiltrations.lean#L603) — The pointwise lattice structure follows from the closure lemmas. To restrict to a closed interval with ordered endpoints, meet with the upper endpoint and join with the lower endpoint. This operation cannot increase valuation differences on comparable elements. |

## The joint measure of two filtrations

The [joint measure ledger](data/abc-joint-measure.tsv) records 57 declarations in four modules. The [replay](scripts/check_filtrations.py) compares each type and eight definition values, including the chosen measures, against a separate reconstruction. Four anonymous finiteness instances are proofs and are checked as such. Neither the earlier lattice nor the earlier filtration constructions count twice.

| Source | What to look for in the proof |
| --- | --- |
| P.M96915 | [Rational cuts of a family of measures](RationalAbc/LocalEstimate/FiltrationMeasures.lean#L117) — A decreasing family dominated by a finite measure can be represented by upper tails on the product, up to left limits. The masses must have supremum equal to the dominating mass and infimum zero. Realize rational levels by subgraphs of Radon–Nikodym derivatives and push forward using the measurable cut. |
| P.M74361 | [A measure with prescribed tails](RationalAbc/LocalEstimate/FiltrationMeasures.lean#L247) — Use Stieltjes measures to represent the valuation of a meet as a tail. The measure assigned to a smaller lattice element is dominated by the one for a larger element. Left continuity then identifies the joint mass of every product of two closed upper rays. |
| P.M49636 | [Choosing the measure and its first marginal](RationalAbc/LocalEstimate/FiltrationMeasures.lean#L282) — The upper quadrant at a and b has mass equal to the value of the meet of the two steps. Choose the corresponding measure, define a distribution using the first marginal in the diagonal case, and integrate the identity function without normalizing by the mass. |
| P.M81603 | [Uniqueness, marginals and second moments](RationalAbc/LocalEstimate/FiltrationMeasures.lean#L421) — Upper quadrants determine the finite measure. Both marginals are the expected distributions. Apply the layer cake formula separately to the positive and negative parts of the identity and use the two filtration tail conditions for square integrability. |

## Joint laws and the mixed moment

The [pairing ledger](data/abc-filtration-pairing.tsv) adds 94 declarations in seven modules. The [replay](scripts/check_filtrations.py) compares the 94 types, nine definition values and one constructor. The countability instance is a proof. The earlier lattice, filtration and measure constructions supply concrete prerequisites in both copies.

| Source | What to look for in the proof |
| --- | --- |
| P.M64343 | [A signed threshold integral](RationalAbc/LocalEstimate/FiltrationPairing.lean#L97) — Subtract the indicator of the ray ending at zero from the indicator of the ray ending at s. Its signed and absolute integrals are s and |s|. Fubini then recovers the integral of a product from weighted threshold integrals. |
| P.M20270 | [Supermodularity on upper sets](RationalAbc/LocalEstimate/FiltrationPairing.lean#L209) — Insert a least remaining level and assign the change of the set function as its weight. For two monotone functions with strictly monotone sum, weights exact on the levels of the sum give upper bounds for the two separate integrals. |
| P.M87619 | [Adding a finite-range filtration](RationalAbc/LocalEstimate/FiltrationPairing.lean#L292) — The first filtration has finitely many ordered levels. Reduce its sum with a second filtration to a finite join of meets with shifted second steps. A sublattice containing both ranges contains this result. |
| P.M02502 | [The distribution of the sum](RationalAbc/LocalEstimate/FiltrationPairing.lean#L460) — Use countably many rational upper quadrants to describe the open region where the coordinate sum exceeds a threshold. Pass to the closed threshold by limits. The resulting law is the pushforward of the joint measure by ordinary addition. |
| P.M48127 | [Changing levels](RationalAbc/LocalEstimate/FiltrationPairing.lean#L496) — Products of upper sets give the same tail formula as upper quadrants. Composing each filtration with a monotone level change of at most linear growth pushes its joint measure forward by the two level changes. |
| P.M16947 | [Integrated degrees on a grid](RationalAbc/LocalEstimate/FiltrationPairing.lean#L637) — On a sublattice containing the two finite ranges, assume the degree vanishes at bottom and satisfies the supermodular inequality. Joins of meets indexed by upper sets of the finite grid let the threshold inequality control the integrated degree of the sum. |
| P.M16301 | [Superadditivity of the mixed moment](RationalAbc/LocalEstimate/FiltrationPairing.lean#L738) — Integrate the product of the two coordinates. With one filtration fixed, its pairing against indicators gives a supermodular degree. Apply the finite-range theorem to the two summands, leaving the fixed filtration unrestricted. |

## The filtration metric

The [metric ledger](data/abc-filtration-metric.tsv) adds 85 declarations from six modules. The [replay](scripts/check_filtrations.py) compares every type with the corresponding type in a separate namespace and checks the values of the clipping function, mixed moment and metric instance. P.M53332 states completeness as a theorem.

| Source | What to look for in the proof |
| --- | --- |
| P.M60512 | [The distance as a second moment](RationalAbc/LocalEstimate/FiltrationMetric.lean#L133) — The integral of relative length at shift r equals the integral of the positive part of the coordinate difference minus r. Integrating over positive shifts gives one half of the squared positive part. The reversed direction supplies the other sign. |
| P.M11502 | [Approximation by finite ranges](RationalAbc/LocalEstimate/FiltrationMetric.lean#L240) — Round levels down on a mesh of width 1/(n+1) and clip to the interval from −n to n. Dominated convergence for the squared rounding error yields a finite approximation within each positive tolerance. Every step is an original step, the top or the bottom. |
| P.M95757 | [The triangle inequality](RationalAbc/LocalEstimate/FiltrationMetric.lean#L299) — Split the shift in two positive proportions adding to one. After integration the two squared distances have the reciprocal proportions as coefficients. Choose proportions using distances enlarged by half a positive tolerance, then remove the tolerance. |
| P.M02727 | [The limit of a controlled sequence](RationalAbc/LocalEstimate/FiltrationMetric.lean#L552) — Tail bounds by powers of one half give summable successive distances. Almost every level has a lattice limit, and an antitone left-continuous representative satisfies the two tail conditions by the second moment bound. Integral estimates then give convergence in filtration distance. |
| P.M80258 | [The mixed moment and addition](RationalAbc/LocalEstimate/FiltrationMetric.lean#L609) — This interface collects the joint measure and sum identities. The mixed moment with one fixed filtration is superadditive when the other two filtrations both have finite range. The public shifted integral formula here asks for a nonnegative shift. |
| P.M53332 | [Density and completeness](RationalAbc/LocalEstimate/FiltrationMetric.lean#L644) — The distance identities and inequalities now define a metric. Apply the controlled sequence criterion for completeness. Finite-range filtrations are dense, and every convergent sequence admits a subsequence converging at almost every level in the lattice metric. |

## Weighted shifts and multiplicities

See the [declaration ledger](data/abc-shift-data.tsv). The comparison checks the three record declarations by their complete field lists under renaming. It shares the filtration with the weighted count proof and compares the existing frame operations and filtration lemmas there.

| Source | What to look for in the proof |
| --- | --- |
| Q.M94296 | [Comparing individual coefficients](RationalAbc/RecursiveGrid/ShiftData.lean#L29). The two identities turn equality of polynomials into coefficient equations, including when the right side vanishes. |
| Q.M32042 | [Shifts, triangular translations and weights](RationalAbc/RecursiveGrid/ShiftData.lean#L98). Shift coefficients lower the weight by exactly their order. The last field requires some shift to detect each irreducible at order one. |
| Q.M18194 | [Recording monomial weights in one variable](RationalAbc/RecursiveGrid/Grading.lean#L209). A factor of nonzero constant coefficient cannot supply a factor of the weight-recording variable. Thus it can be cancelled without losing the order bound. |
| Q.M28478 | [Removing high multiplicities](RationalAbc/RecursiveGrid/Multiplicity.lean#L64). Peel off powers with multiplicity at least half the required order. One copy of each extracted factor suffices in a witness of degree at most 2M. |

## The recursive resultant estimate

See the [declaration ledger](data/abc-shift-resultant.tsv). The comparison uses the same shift record after checking its six fields. No hypothesis about Witt shifts is built into the general resultant estimate.

| Source | What to look for in the proof |
| --- | --- |
| Q.M28248 | [Choosing a relatively prime partner](RationalAbc/RecursiveGrid/CoprimeShift.lean#L198). For each irreducible factor of multiplicity a, one shift coefficient of order a avoids that factor. A finite union of proper subspaces cannot cover their span over an infinite field. |
| Q.M11001 | [Separating one variable](RationalAbc/RecursiveGrid/SeparateVariable.lean#L43). Reading out coefficient i removes i copies of the chosen variable. If its rank is maximal, the remaining variables all have strictly smaller rank. |
| Q.M07981 | [Row orders in a Sylvester determinant](RationalAbc/RecursiveGrid/ResultantWeights.lean#L65). Each permutation uses every row exactly once, so the truncated row orders add. A separate upper bound gives the degree of the same resultant. |
| Q.M36501 | [Bounding the degree to order ratio](RationalAbc/RecursiveGrid/ResultantRatio.lean#L19). The first min(δ, ⌊s/(2W)⌋ + 1) rows each contribute at least half the order s. The bound δW ≤ 2N controls the case where these rows form only a short initial segment. |
| Q.M54146 | [Eliminating the largest rank by a resultant](RationalAbc/RecursiveGrid/EliminateRank.lean#L77). Triangular translation acts on the highest variable by Taylor translation, which preserves the resultant. If P already avoids that rank, use P itself. |
| Q.M77866 | [An existential bound for an elimination witness](RationalAbc/RecursiveGrid/UniformWitness.lean#L23). One induction combines the low-degree factor from the large multiplicities with the witness obtained after eliminating one rank. This theorem gives some bound. P.M81580 fixes its recurrence. |

## The Witt shift laws

See the [declaration ledger](data/abc-witt-shift.tsv). The replay imports the mathematics of Q.M31110, already counted under weighted count. The frame lemmas in the auxiliary construction supply seven of the thirteen Q.M97701 declarations.

| Source | What to look for in the proof |
| --- | --- |
| Q.M97701 | [Evaluating all Witt digits](RationalAbc/RecursiveGrid/Evaluation.lean#L26). The variables evaluate to the corresponding digits. The proof tracks this identity through coefficient maps and truncation. Seven frame identities are shared with the auxiliary polynomial proof. |
| Q.M19258 | [A chain rule with polynomial coefficients](RationalAbc/RecursiveGrid/CoefficientDerivation.lean#L130). Differentiate an evaluation by applying the derivation to each coefficient and adding the formal derivative times the derivative of the argument. |
| Q.M56470 | [Forcing every partial in one slot to vanish](RationalAbc/RecursiveGrid/SlotDerivation.lean#L141). The strengthened induction deals with a multiple of the next digit derivative. Comparing at exponents congruent to −1 modulo p lets the induction hypothesis eliminate the remaining coefficients of the multiplier. |
| Q.M90070 | [The linear term of a Teichmüller shift](RationalAbc/RecursiveGrid/GhostRecurrence.lean#L96). Differentiate a ghost equation over a characteristic-zero domain, where the common power of p can be cancelled. Evaluate the resulting universal identity over any commutative ring. |
| Q.M63624 | [Witt shifts detect irreducible polynomials](RationalAbc/RecursiveGrid/WittShifts.lean#L261). The linear coefficient is a derivation. If all such derivations vanish on a polynomial, every partial derivative vanishes. Perfection makes the polynomial a p-th power, contradicting irreducibility. |

## From the witness to the recursive grid

See the [declaration ledger](data/abc-recursive-grid.tsv). The replay reads the original recurrence and grid predicate, proves the recurrences equal by induction, and applies the [rounding and interpolation proof](RationalAbc/RecursiveGrid.lean#L175) to the [proved witness](RationalAbc/RecursiveGrid/Assembly.lean#L83) at the archived zero criterion. It replays the original final proof, including the derivative and evaluation steps in the [substitution argument](RationalAbc/RecursiveGrid.lean#L220).

| Source | What to look for in the proof |
| --- | --- |
| P.M81580 | [Extension from the recursive grid](RationalAbc/RecursiveGrid/Assembly.lean#L33). Splitting off large powers costs at most 2M in degree. Eliminating the highest rank leaves the next ratio at most 8(2M + 1)². The first three declarations [transfer vanishing under congruence](RationalAbc/LocalEstimate/Congruence.lean#L48), requiring congruence only on the smaller set. |

## Rounding the recursive grid weights

See the [declaration ledger](data/abc-grid-rounding.tsv). The replay retains the original proof with an unspecified degree from Q.M77866. The reading uses the proved explicit cutoff from P.M81580 to supply the same existential conclusion.

| Source | What to look for in the proof |
| --- | --- |
| Q.M62093 | [Recovering a polynomial in first digits](RationalAbc/RecursiveGrid.lean#L134). A noninitial digit costs at least p, so a weighted degree strictly below p permits only first digits. Their unit weights give the same upper bound on ordinary total degree. |
| P.M19792 | [A uniform existential cutoff for interpolation](RationalAbc/RecursiveGrid/Rounding.lean#L26). Scaling by pⁿ/p gives the ordinary natural floor for the upper test and its successor for the strict lower test. The cutoff depends only on d, n and M and precedes the choices of prime, field, thresholds and polynomial. |

## Geodesics, rays and cone operations

The [definition ledger](data/abc-cone-definitions.tsv) reuses thirteen declarations from the lift library and adds four [missing declarations](RationalAbc/Lifts/ConeDefinitions.lean). The [replay](scripts/check_cone_definitions.py) elaborates the two archived modules over the geodesic existence proof in a separate namespace. It compares all 17 types, twelve definition bodies and the three constructors. The pre-existing midpoint class and geodesic existence proof are prerequisites here.

| Source | What to look for in the proof |
| --- | --- |
| P.M08252 | [Geodesic averages and rays](RationalAbc/Lifts/ConeDefinitions.lean#L40) — The CAT(0) inequality determines the geodesic interpolation used in convexity, concavity and recursive averages. The archive’s squared-distance limit has no speed parameter. On a ray of speed c it equals −c times the distance-normalized Busemann function. |
| P.M70436 | [Metric cones and ordered sums](RationalAbc/Lifts/ConeDefinitions.lean#L51) — The nonnegative scalar action scales distances and parametrizes each ray. Its polar pairing gives the additional additivity condition in a flat cone. Iterate the doubled midpoint from zero to form the partial sum, without assuming associativity. |

## Geodesic inequalities, limits and isometries

The [ledger](data/abc-geodesic-inequalities.tsv) pairs 50 statements with the [geodesic proofs](RationalAbc/Lifts/GeodesicInequalities.lean) and ten existing public lemmas in the lift library. The [replay](scripts/check_geodesic_inequalities.py) elaborates all three archived modules and their geodesic prerequisites, including the flat triangle argument in P.M16536. It compares the types of 49 theorems and one proposition-valued instance, after aligning namespaces. Existing proofs of the same statement can use different arguments. For instance, the public Reshetnyak bound in [Projection](RationalAbc/Lifts/Projection.lean#L212) uses an iterative estimate.

| Source | What to look for in the proof |
| --- | --- |
| P.M77540 | [From CN to the four-point bound](RationalAbc/Lifts/GeodesicInequalities.lean#L183) — The CAT(0) inequality fixes distances on each segment and controls changes in its endpoints. Weight the four-point estimate by a/(a + b), where a and b are the two positive opposite side lengths. Coincident endpoints have separate proofs. |
| P.M08623 | [Passing to a dense subset’s completion](RationalAbc/Lifts/GeodesicInequalities.lean#L254) — A midpoint for endpoints in D only needs to satisfy the squared-distance inequality against test points in D. Extend that inequality by density, prove the approximating midpoints are Cauchy, and take their limit in the ambient complete space. |
| P.M03765 | [Isometries, convex subsets and Hilbert spaces](RationalAbc/Lifts/GeodesicInequalities.lean#L316) — Isometries preserve parametrized segments, so two isometries agreeing at the endpoints agree on the segment. Closed convex subsets inherit the Hadamard property. The low-priority instance for complete real inner product spaces uses the Euclidean midpoint identity. |

## Products, projections and barycenters

The [ledger](data/abc-geodesic-means.tsv) covers the complete [six modules](RationalAbc/Lifts/GeodesicMeans.lean). The [replay](scripts/check_geodesic_means.py) gives the three anonymous instances in P.M44549 explicit names. It compares 45 declaration types, five values including the rescaled metric, and the constructor of the family of sets. The two Hadamard instances prove propositions. The source defines projection by a choice with a conditional specification. The additional theorem [metricProjection_eq_proj](RationalAbc/Lifts/GeodesicMeans.lean#L455) identifies that choice with the lift library's projection under the closed, convex and nonempty hypotheses only.

| Source | What to look for in the proof |
| --- | --- |
| P.M08834 | [Identifying a geodesic point](RationalAbc/Lifts/GeodesicMeans.lean#L38) — Testing the CAT(0) bound at both endpoints gives the two distance bounds needed to identify the point. |
| P.M44549 | [Product and rescaled geodesics](RationalAbc/Lifts/GeodesicMeans.lean#L102) — Sum the CAT(0) bounds over the factors of a finite ℓ² product to compute each coordinate of its geodesic. Rescale distances by a positive constant and the same geodesic still works. |
| P.M17783 | [Minimization with quadratic growth](RationalAbc/Lifts/GeodesicMeans.lean#L181) — For a nonnegative function satisfying the specified strong convexity bound, near minimizers lie close together. Closed sublevel sets and completeness yield a minimizer on a nonempty closed convex set. A limit along a segment then gives quadratic growth. |
| P.M53316 | [Projection and barycenter choices](RationalAbc/Lifts/GeodesicMeans.lean#L248) — Each choice has an implication as its specification. The additional family condition asks for closed convex sets compatible with intersections and projection into the intersection. |
| P.M89110 | [Projection onto nested sets](RationalAbc/Lifts/GeodesicMeans.lean#L342) — The projection inequality controls squared distance between successive projections by a difference of squared distances. For decreasing families with nonempty intersection the limiting projection is onto that intersection. For increasing families it is onto the closure of the union. |
| P.M09709 | [Controlling barycenter displacement](RationalAbc/Lifts/GeodesicMeans.lean#L423) — For nonnegative weights summing to one, compare each barycenter with the other in the variance inequality. Summing the four-point bound gives the weighted sum of pairwise distances as an upper bound on displacement. |

## Invariant centers and averages over finite orbits

The [ledger](data/abc-geodesic-orbits.tsv) pairs all 36 declarations in the [three modules](RationalAbc/Lifts/GeodesicOrbits.lean), including the body of the recursive orbit average. The [replay](scripts/check_geodesic_orbits.py) uses the original strong convexity, projection and variance arguments. The estimates sum over the finite group, so distinct elements taking a point to the same image still count separately.

| Source | What to look for in the proof |
| --- | --- |
| P.M96164 | [A fixed point from a bounded orbit](RationalAbc/Lifts/GeodesicOrbits.lean#L40) — Minimize the supremum of squared distances to a bounded nonempty set. Every isometry preserving the set fixes its unique center. Applying this to a group orbit gives a fixed point even for infinite groups. |
| P.M64211 | [Averaging the finite orbit](RationalAbc/Lifts/GeodesicOrbits.lean#L215) — The uniform barycenter over a finite group is fixed by reindexing. Restricted to the fixed-point set, its objective is just squared distance to the starting point. Thus it equals the projection. |
| P.M86073 | [Averaging one step at a time](RationalAbc/Lifts/GeodesicOrbits.lean#L312) — For all group words of length n + 1, the average squared error of the recursive geodesic mean is at most the starting squared distance to the fixed-point set divided by n + 1. The proof splits off the final letter, then sums the CAT(0) inequality. |

## Ray limits, Boolean cubes and mean bounds

The [ledger](data/abc-geodesic-estimates.tsv) pairs all 41 declarations in the [four modules](RationalAbc/Lifts/GeodesicEstimates.lean). The [replay](scripts/check_geodesic_estimates.py) checks their types and the four definitions over the preceding geodesic proofs. The quotient is in the archive's squared-distance normalization, so the limiting function is geodesically concave.

| Source | What to look for in the proof |
| --- | --- |
| P.M98918 | [Correcting the ray quotient](RationalAbc/Lifts/GeodesicEstimates.lean#L104) — Add the squared distance to the initial point divided by 2t. On positive parameters this gives an antitone function bounded below. The correction tends to zero. Comparing two rays uses the four-point inequality together with the given bound on separation at equal times. |
| P.M14695 | [Concavity along geodesics](RationalAbc/Lifts/GeodesicEstimates.lean#L196) — For each fixed time, subtracting squared distance reverses the CAT(0) bound. Passing to the pointwise limit along a constant-speed ray preserves the concavity inequality. |
| P.M58648 | [Comparing cube diagonals and edges](RationalAbc/Lifts/GeodesicEstimates.lean#L262) — Split the Boolean cube into two faces and apply the quadrilateral inequality to corresponding antipodal pairs. Each sum is over all starting vertices, so both orientations count. |
| P.M29940 | [Deterministic and averaged errors](RationalAbc/Lifts/GeodesicEstimates.lean#L337) — A Pythagorean bound at each step and the radius bound r give squared error at most r²/(n + 1) after n + 1 points. The separate orbit estimate is an average over all finite group words of this length. |

## Cone pairing and doubled midpoints

The [ledger](data/abc-cone-pairing.tsv) covers 96 theorems. The [replay](scripts/check_cone_pairing.py) elaborates the four archived modules and their geometric inputs separately. Of the public statements in P.M10674, 24 reuse [MetricCone](RationalAbc/Lifts/MetricCone.lean) and [ConeAlgebra](RationalAbc/Lifts/ConeAlgebra.lean). The [remaining statements and intermediate proofs](RationalAbc/Lifts/ConePairing.lean) keep the archive's hypotheses, including the Hadamard assumption on its radial ray theorem. Scaling geodesics on a cone and acting on them by isometries are distinct lemmas.

| Source | What to look for in the proof |
| --- | --- |
| P.M50574 | [Scaling the polar pairing](RationalAbc/Lifts/ConePairing.lean#L147) — Use homogeneity in each input and test the CAT(0) bound at arbitrarily large multiples of a point. The pairing is concave along geodesics, and the squared norm along a geodesic has an exact quadratic formula. |
| P.M19347 | [Where associativity holds](RationalAbc/Lifts/ConePairing.lean#L301) — Doubled midpoints give a commutative operation. The flat cone hypothesis makes the pairing additive and permits reassociation for three points in that cone. Without it, translations in a common direction still compose and the partial sum uses a specified order. |
| P.M07101 | [Testing the projection inequality](RationalAbc/Lifts/ConePairing.lean#L326) — For a nonempty closed convex set stable under scaling, test against zero and twice the projection. The resulting opposite bounds force equality at the projection and an inequality at every other point of the set. |
| P.M10674 | [The radial ray limit](RationalAbc/Lifts/ConePairing.lean#L465) — Expanding the squared-distance difference along the ray t ↦ t • x gives the pairing with x minus a term tending to zero. The other exported laws include barycenter inequalities, commutation of dilations with geodesics and the relation between the recursive mean and the ordered partial sum. |

## The cone of real-indexed filtrations

The [ledger](data/abc-filtration-cone.tsv) maps all 35 declarations in the [two modules](RationalAbc/LocalEstimate/FiltrationCone.lean). The [replay](scripts/check_filtration_cone.py) re-elaborates the lattice and filtration inputs in isolation and uses the previously checked Hadamard and metric cone interfaces on both sides. It compares all types, the metric cone instance and three predicate definitions, plus the constructor of the family condition. The Hadamard instance is a proof.

| Source | What to look for in the proof |
| --- | --- |
| P.M68411 | [Quadratic moments and dense midpoints](RationalAbc/LocalEstimate/FiltrationCone.lean#L119) — Expanding the joint second moment gives squared distance. The mixed moment bound for sums shows that half the filtration sum satisfies the midpoint inequality for finite-step endpoints. Completeness and density give the Hadamard property on all filtrations. |
| P.M44585 | [Opposite filtrations and cancellation](RationalAbc/LocalEstimate/FiltrationCone.lean#L179) — The cone action scales the filtration levels. Opposite filtrations have doubled midpoint zero. The pair family also requires cancellation against the indicator of every step on each side of every pair. |

## Witt operator lift data

The [ledger](data/abc-witt-lift-data.tsv) covers all twelve declarations, five in [GeometryModel](RationalAbc/LocalEstimate/GeometryModel.lean#L339) and seven in [WittLiftData](RationalAbc/LocalEstimate/WittLiftData.lean). The [replay](scripts/check_witt_lift_data.py) checks the nine definitions and the types and constructors of all three records against the full source. Additional lemmas compare evaluation and degree spans with the elimination API and convert the representation law both ways. Neither the duality record nor the operator lift is constructed in this module.

| Source | What to look for in the proof |
| --- | --- |
| P.M62496 | [Four conditions on a Witt operator lift](RationalAbc/LocalEstimate/WittLiftData.lean#L59) — At a coordinate of level j the new depth is j + 1. The leading term condition uses each coordinate exactly once in any chosen order. The remaining terms have the same individual slot weights and a strictly larger level statistic. The two point conditions ask for corrections in specified degree spans. |

## Filtration sums and changes of level

The [ledger](data/abc-filtration-operations.tsv) maps all 69 theorems in [FiltrationOperations](RationalAbc/LocalEstimate/FiltrationOperations.lean). The [replay](scripts/check_filtration_operations.py) rebuilds the archived lattice, filtration and cone constructions under a separate namespace on the checked geodesic interfaces. It compares every declaration type after transporting the earlier constants.

| Source | What to look for in the proof |
| --- | --- |
| P.M79233 | [Sums after two changes of level](RationalAbc/LocalEstimate/FiltrationOperations.lean#L175) — For the same underlying filtration, summing two monotone changes of level agrees with changing levels by their pointwise sum. The proof gives the identity even with a third summand nested on the right. It derives an order bound and proves equality by integrating. |
| P.M72803 | [Closing conditions on the steps](RationalAbc/LocalEstimate/FiltrationOperations.lean#L217) — Almost everywhere convergence of a subsequence passes a closed step condition to a dense set of levels. Left continuity gives the condition at every level. A double subsequence also proves that the order relation is closed. |
| P.M06609 | [Truncation and discretization](RationalAbc/LocalEstimate/FiltrationOperations.lean#L339) — Truncating levels to [−A,A] costs the integral of the squared excess in squared distance. Domination by the second moment gives convergence. Rounding down on a mesh δ costs at most δ times the square root of the total value in distance. |
| P.M99878 | [From midpoint geometry to order](RationalAbc/LocalEstimate/FiltrationOperations.lean#L368) — Half the order-theoretic sum satisfies both midpoint bounds. Uniqueness identifies the doubled midpoint with the sum, giving its step and distribution formulas, and superadditivity of the integrated degree on finite-step inputs under the stated degree conditions. |

## Indicators and the greatest maximizing step

The [ledger](data/abc-filtration-indicators.tsv) maps 68 declarations in [FiltrationIndicators](RationalAbc/LocalEstimate/FiltrationIndicators.lean). The [replay](scripts/check_filtration_indicators.py) compares all types and the body of the private signed step function after transporting the isolated lattice and filtration constants.

| Source | What to look for in the proof |
| --- | --- |
| P.M71103 | [Indicators and a bounded integral](RationalAbc/LocalEstimate/FiltrationIndicators.lean#L210) — The joint measure computes the pairing of two indicators as the value of the meet. For a filtration constant at top by level −R and bottom above R, integrating the step indicator pairing on [−R,R] adds R times the other first moment to the original pairing. |
| P.M03773 | [From a pairing to a degree](RationalAbc/LocalEstimate/FiltrationIndicators.lean#L368) — Center the step pairing by subtracting the other first moment on nonpositive levels. Fubini turns its integral over the real line into the cone pairing, with no boundedness restriction. The degree on a lattice element is its indicator pairing. |
| P.M81167 | [Extremal characterization of each step](RationalAbc/LocalEstimate/FiltrationIndicators.lean#L441) — The step at level a is the greatest maximizer of the indicator pairing minus a times the lattice value. At zero, equality of integrals forces the competing element below almost every negative step. Left continuity gives inclusion in the zero step, and translation handles a. |

## Opposition, images and cancellation

The [ledger](data/abc-filtration-opposition.tsv) maps all 37 theorems in [FiltrationOpposition](RationalAbc/LocalEstimate/FiltrationOpposition.lean). The [replay](scripts/check_filtration_opposition.py) compares their types on the isolated lattice and filtration objects, including the private steps in the image and cancellation arguments.

| Source | What to look for in the proof |
| --- | --- |
| P.M83562 | [Complements at atoms](RationalAbc/LocalEstimate/FiltrationOpposition.lean#L93) — For opposite filtrations the joint measure is supported on pairs (s,−s). Matching steps at a and −a meet in the mass at a. Joining the second steps strictly above −a gives a complement even at atoms. |
| P.M20991 | [Equality after a map](RationalAbc/LocalEstimate/FiltrationOpposition.lean#L198) — A monotone map preserving value and top can only increase the pairing. If the pairing also does not increase, equality of the centered integrals and two applications of left continuity give the whole joint measure. The image description adds preservation of meets. |
| P.M66584 | [Splitting a lattice element](RationalAbc/LocalEstimate/FiltrationOpposition.lean#L330) — Cancellation of the two indicator pairings for S is equivalent to S being the join of its meets with the two corresponding steps at every level where the first distribution has no atom. The class of such elements is closed under meets, joins and limits in lattice distance. |
| P.M39259 | [First moment on an interval](RationalAbc/LocalEstimate/FiltrationOpposition.lean#L431) — The valuation on [b,a] subtracts the value at b. Integrating the corresponding identity for meets expresses the restricted first moment as the difference of the indicator pairings at a and b. |

## Ultraproducts for lattice distance

The [ledger](data/abc-lattice-ultraproduct.tsv) maps 57 declarations in [LatticeUltraproduct](RationalAbc/LocalEstimate/LatticeUltraproduct.lean). The [replay](scripts/check_lattice_ultraproduct.py) compares all types, 13 values and the constructor of the ultraproduct record. It assigns explicit names to the four anonymous instances. The internal quotient construction has its own namespace.

| Source | What to look for in the proof |
| --- | --- |
| P.M95557 | [Diagonal cutoffs](RationalAbc/LocalEstimate/LatticeUltraproduct.lean#L91) — For countably many eventual conditions choose an extended natural number at each index so that all earlier conditions hold there. Each fixed natural is eventually below the cutoff. Countable incompleteness allows a finite cutoff tending to infinity. |
| P.M62246 | [The metric quotient](RationalAbc/LocalEstimate/LatticeUltraproduct.lean#L272) — Identify families whose lattice distance tends to zero. Choose monotone representatives for increasing sequences, then take componentwise joins below diagonal cutoffs. Their class is an upper bound whose value is the limiting value. Decreasing sequences use meets. |
| P.M97898 | [Lifting maps between ultraproducts](RationalAbc/LocalEstimate/LatticeUltraproduct.lean#L373) — Under an eventual bound on total values the construction yields a surjective lattice homomorphism with the prescribed valuation. The relative value detects order. This lets eventually monotone maps satisfying a common bound on value differences descend to the quotients. |

## Cancellation and nonexpanding maps

The [ledger](data/abc-filtration-identities.tsv) maps all 55 named theorems and both anonymous Fact instances in [FiltrationIdentities](RationalAbc/LocalEstimate/FiltrationIdentities.lean). The [replay](scripts/check_filtration_identities.py) compares their types using the verified cone interfaces and the isolated filtration constructions. The imported ultraproduct file supplies no premise here. The replay names both endpoint instances explicitly, resolves the external undo lemma separately from the public cancellation lemma and uses the test-point specialization of scaling.

| Source | What to look for in the proof |
| --- | --- |
| P.M17602 | [Undoing a cone shift](RationalAbc/LocalEstimate/FiltrationIdentities.lean#L125) — For opposite n and n′, cancellation against each step of x is equivalent to a zero sum of the two pairings with x. Adding n and then n′ recovers x under this hypothesis. A separate argument proves that a monotone map preserving top and value gives a 1-Lipschitz map of filtrations, with equality for every pair if meets are preserved. |

## Finite approximations and addition

The [ledger](data/abc-filtration-approximation.tsv) covers 57 declarations in [FiltrationApproximation](RationalAbc/LocalEstimate/FiltrationApproximation.lean). The [replay](scripts/check_filtration_approximation.py) compares their types, the constructor of the cutoff predicate and the private signed step function. It distinguishes the private relative bound in P.M49428 from its public counterpart here.

| Source | What to look for in the proof |
| --- | --- |
| P.M26432 | [Approximating with prescribed steps](RationalAbc/LocalEstimate/FiltrationApproximation.lean#L232) — For two filtrations bounded at R ≥ 0, bounding both directed relative values by ε bounds distance by √(16 R² ε). This gives density of finite filtrations taking steps in a dense family containing the endpoints and closed under binary joins. |
| P.M65838 | [The area between the levels](RationalAbc/LocalEstimate/FiltrationApproximation.lean#L395) — Compute the product measure of the region between the second and first coordinates in two orders. The integral of the positive difference equals the integral of the relative value. Equal first moments convert it to half the integral of the absolute difference. |
| P.M20347 | [Detecting the sum distribution](RationalAbc/LocalEstimate/FiltrationApproximation.lean#L468) — A candidate sum whose steps dominate all required meets dominates the cone sum. The opposite first moment inequality forces equality of their distributions. |
| P.M95519 | [Recovering pairing equality level by level](RationalAbc/LocalEstimate/FiltrationApproximation.lean#L589) — The signed-step approach also appears in P.M03773. Here the nonnegative superadditivity gap integrates to zero, and left continuity turns almost everywhere equality into equality at every level. |
| P.M77897 | [A sufficient condition for associativity](RationalAbc/LocalEstimate/FiltrationApproximation.lean#L636) — The distributivity bound for meeting a particular finite join with a third step gives a step comparison. The first moments agree, proving the two parenthesizations equal under this hypothesis. |

## Subspace lengths and morphisms

The [ledger](data/abc-valued-subspaces.tsv) reuses 13 declarations in [GeometryModel](RationalAbc/LocalEstimate/GeometryModel.lean#L24) and adds the other 34 in [ValuedSubspaces](RationalAbc/LocalEstimate/ValuedSubspaces.lean). The [replay](scripts/check_valued_subspaces.py) elaborates the complete P.M96269 over isolated copies of the submodule model and the filtration definitions, so projections resolve against the replayed model. It compares 47 types and eight values, including the complete valued lattice instance used by both local lift proofs.

| Source | What to look for in the proof |
| --- | --- |
| P.M96269 | [From subspace length to filtrations](RationalAbc/LocalEstimate/ValuedSubspaces.lean#L44) — The matrix image and the intersection with the kernel split the length of a subspace. Length-preserving morphisms reflect order and commute with arbitrary joins and meets. Mapping filtrations on the unit coordinate only needs length preservation there. |

## Comparing relative lengths through the Gaussian grid

The [comparison ledger](data/abc-relative.tsv) uses the same measured model as the geometric lifts. These two implications take explicit geometric and polynomial hypotheses. The following ledgers check individual inputs. Source excerpts introducing the grid and the input predicates are regenerated under the geometry naming map.

| Source | What to look for in the proof |
| --- | --- |
| P.M68730 | [Lower comparison from surviving mass](RationalAbc/LocalEstimate/RelativeLower.lean#L47). The intersection of the box with the preimage of the lifted word has length at most that of the kernel inside the box. Subtracting this upper bound lets us use the surviving mass estimate. |
| P.M76110 | [Upper comparison from polynomial spans](RationalAbc/LocalEstimate/RelativeUpper.lean#L120). The high-weight remainder lies in the boundary space, and the translated summands land in the joined thresholds. The error does not grow with the number of points in the list. |

## Weights and thresholds after lifting

The [lift ledger](data/abc-relative-lifts.tsv) tracks the two implications from scale, length, shift and slab hypotheses. The coordinate estimates control where the lifted subspaces can sit in the grid.

| Source | What to look for in the proof |
| --- | --- |
| P.M83101 | [Locating the boundary by weight](RationalAbc/LocalEstimate/RelativeWeights.lean#L89). The scale inequality absorbs all coordinate errors into eN. The boundary contains every block of weight at least (1 + e)N and is contained in the span of those of weight at least (1 − e)N. |
| P.M16142 | [The slab cost of a shifted threshold](RationalAbc/LocalEstimate/RelativeThresholds.lean#L103). A margin of 9 per selected coordinate compensates for the grid error. The slab bound charges at most 18b/(5σ), with a further 3/(4σ) for the lifts. The scale premise remains in the statement. |

## Endomorphisms and the kernel of a box shift

The [image ledger](data/abc-relative-images.tsv) establishes the linear algebra used by the [kernel ledger](data/abc-relative-kernel.tsv). The latter keeps its scale, length and box-measure inputs explicit.

| Source | What to look for in the proof |
| --- | --- |
| P.M50951 | [Complementary images](RationalAbc/LocalEstimate/RelativeImages.lean#L82). The image of an idempotent is its fixed space. Multiplying commuting idempotents gives the intersection of their images, and the images of e and 1 − e split the full space. |
| P.M28370 | [One coordinate shift](RationalAbc/LocalEstimate/RelativeCoordinate.lean#L163). The power pᵏ⌈N⌉ at level k increases weight by ⌈N⌉. A Bézout identity recovers vectors killed by a power of the shift, bounding the loss by a discounted wider box, a tail and a lift error. |
| P.M43350 | [The product of coordinate shifts](RationalAbc/LocalEstimate/RelativeBox.lean#L97). Apply the single-coordinate estimate once per distinct coordinate. The box-measure inequalities bound total loss by v/2 + 3b/(2σ), where v is at least twice the target mass. |

## Monomial shifts and low-weight coefficients

The [duality ledger](data/abc-relative-duality.tsv) compares proofs in the measured model. The second proof uses a supplied coefficient projection. The next construction produces that projection for any graded Witt action.

| Source | What to look for in the proof |
| --- | --- |
| P.M76083 | [Shifts and units](RationalAbc/LocalEstimate/RelativeMonomials.lean#L229). A monomial shifts every weighted degree by its dual weight and raises the ordinary coordinate sum by at least its degree. Finite support gives nilpotence for zero constant term, hence invertibility for constant term one. |
| P.M79791 | [Vanishing of low-weight projections](RationalAbc/LocalEstimate/RelativeProjection.lean#L328). Test each projection by a linear functional and assemble the answers into a polynomial. Duality kills the pairings under the scale and lift-weight estimates. The lowest-weight coefficient argument cancels a factor of constant term one. |

## Constructing the coefficient projections

The [projection ledger](data/abc-relative-projections.tsv) checks the three proofs also presented in Integration, here on the standalone geometry model. The replay uses the same five tactic adjustments for ring instances. The two source roles of v121055 are the grid subspace and subtraction of operator polynomials.

| Source | What to look for in the proof |
| --- | --- |
| P.M10111 | [Adding bounds under convolution](RationalAbc/LocalEstimate/RelativeGridBlocks.lean#L189). Insert the sum of grid idempotents between two factors. The weight of the intermediate block cancels, so the separate lower bounds add. |
| P.M34782 | [Controlling the correction in an ordered product](RationalAbc/LocalEstimate/RelativeProjectionFactors.lean#L410). Compare each factor with its leading part. A product containing one correction gains an extra degree, with the order of the other factors preserved. |
| P.M76710 | [All three coefficient laws](RationalAbc/LocalEstimate/RelativeCoefficientProjections.lean#L379). Opposite weights give exact degree. A cutoff removes the last slice of a generator calculation. Induction from the smallest remaining degree bounds the length lost to the kernel. |

[Both relative estimates](RationalAbc/LocalEstimate/RelativeBounds.lean#L53) combines these proofs with the scale, slab, box and translated-span results. The two statements quantify over scaled models and still require the respective polynomial hypotheses. This corollary supplies two arguments of P.M57609:127–128. It does not establish the existence of a model or cover that whole source file.

## Two inputs for the L² representation

The [ledger](data/abc-moments-embedding.tsv) maps all 17 declarations. The [replay](scripts/check_moments_embedding.py) compares their types and the constructor of the all-moments predicate. It distinguishes the local cone embedding namespace from the established metric cone interface.

| Source | What to look for in the proof |
| --- | --- |
| P.M46146 | [Dominated additive functions and moment bounds](RationalAbc/LocalEstimate/MomentBounds.lean#L243) — A finite dominating measure controls the tails in the countable additivity proof. This is the lemma used for the cell measures. The same source separately derives bounds on absolute moments from excess integrals and a recurrence for even moments of sums from mixed moment assumptions. |
| P.M28515 | [Isometries on a cone](RationalAbc/LocalEstimate/ConeEmbedding.lean#L26) — For a subset closed under sums and nonnegative scaling, a distance-preserving map on the subset taking zero to zero preserves sums, the real inner product as cone pairing, and nonnegative scaling. The norm and pairing test identifies the image of the sum. |

## Recovering a measure from its upper tails

The [ledger](data/abc-cell-measures.tsv) maps the 23 declarations of [CellMeasures](RationalAbc/LocalEstimate/CellMeasures.lean). The [replay](scripts/check_cell_measures.py) compares all types and both private definitions after rebuilding the lattice and base filtration model. Neither proof needs the cone sum operations.

| Source | What to look for in the proof |
| --- | --- |
| P.M82246 | [Checking the filtration conditions](RationalAbc/LocalEstimate/CellMeasures.lean#L96) — An antitone family with values given by upper tails of a finite measure with matching mass and finite second moment has the required continuity, extremes and integrability. The positive-part layer cake identity and its reflection control both tails. |
| P.M94229 | [Coupling the base space to a real coordinate](RationalAbc/LocalEstimate/CellMeasures.lean#L270) — Represent the dominated measures by subgraphs of their densities using the uniform measure on (0,1). A supremum over rational levels recovers the real coordinate. For each fixed threshold the recovered cut agrees almost everywhere with its subgraph. The last estimate partitions a measurable shift into strips of width δ. |

## Operators on a measured subquotient

The [operator ledger](data/abc-trace-operators.tsv) works over a pair of subspaces b ≤ a. The replay regenerates the ambient trace and the quotient valuation from the source excerpts. It omits unused section variables after the last declaration in P.M35010.

| Source | What to look for in the proof |
| --- | --- |
| P.M35010 | [Simultaneous quotient representatives](RationalAbc/LocalEstimate/QuotientRepresentatives.lean#L32). Choose a representative for each entry of a tuple. The preceding membership criterion lets us test the quotient subspace on this array. |
| P.M10939 | [Descending a stable operator](RationalAbc/LocalEstimate/TraceOperators.lean#L83). An operator preserving both a and b induces one on a/b. Tracing the graph modulo b proves that the new map belongs to the model’s endomorphism algebra. |

## Measurable cells and grid blocks

The [cell ledger](data/abc-trace-cells.tsv) connects two descriptions of a projection, first on the ambient space and then on the quotient by the discarded region.

| Source | What to look for in the proof |
| --- | --- |
| P.M54727 | [Splitting along measurable cells](RationalAbc/LocalEstimate/CellProjectors.lean#L86). A cell and its complement give complementary subspaces. Testing on the four regions cut out by two cells gives the product law for intersections and the sum law for disjoint unions. |
| P.M55470 | [Tracing cells to a grid](RationalAbc/LocalEstimate/TraceCells.lean#L78). Assume each grid space is the trace of the corresponding measurable cell. The integer grid index is nonnegative throughout the truncated strip. The discarded region absorbs the remaining discrepancy, so each grid projector preserves the trace of a subspace that splits along all cells. |

## Polynomial actions on the quotient

The [polynomial ledger](data/abc-trace-polynomials.tsv) checks all of P.M79861. Eleven declarations already appear in [the grid trace model](RationalAbc/LocalEstimate/TraceModel.lean#L69). The new ones extend the action to units, calculate trace length and extract coefficients.

| Source | What to look for in the proof |
| --- | --- |
| P.M79861 | [Assembling an operator polynomial](RationalAbc/LocalEstimate/TracePolynomials.lean#L80). Suppose each block is polynomial in the input coordinates with an allowed set of exponents. Sum over the finite support of the grid and use uniqueness of coefficients over the infinite base field to recover the required support restriction for each block. |

## Admissible spans of pure tensors

The [ledger](data/abc-tensor-span.tsv) maps all ten declarations in [TensorSpan](RationalAbc/LocalEstimate/TensorSpan.lean). The [replay](scripts/check_tensor_span.py) uses the isolated valued subspace construction to compare ten types, the span abbreviation and the split presentation constructor. P.M84332 in the imports is an aggregator with no declarations. The proof needs only the measured lattice and linear algebra tools.

| Source | What to look for in the proof |
| --- | --- |
| P.M87291 | [The coordinate test for the tensor span](RationalAbc/LocalEstimate/TensorSpan.lean#L96) — A split matrix with image b presents the span of tuples vᵢ • w as an admissible image of copies of U. Its length is dim(b) times the length of U. For membership, require entries in U and test every scalar tuple obtained by applying one common linear functional. |

## Uniform lifts and the traced grid

The [approximation ledger](data/abc-trace-grid.tsv) checks all 18 declarations of P.M73290. The [grid extraction](RationalAbc/LocalEstimate/TraceGrid.lean#L340) uses P.M17319 through line 341. Its remaining argument lies outside this comparison.

| Source | What to look for in the proof |
| --- | --- |
| P.M73290 | [From a fixed tolerance to eventual lifts](RationalAbc/LocalEstimate/TraceApproximation.lean#L246). Choose a single tolerance s at defect c + 1 before choosing D. For D ≥ s + c + 1 the rounding and lift errors together cost at most 2 in each rescaled coordinate. The [movement estimate](RationalAbc/LocalEstimate/TraceApproximation.lean#L196) uses margin 3, leaving room for the shift c / p^D ≤ 1 when the index set is nonempty. |

With both modules imported, `assembleApproximateLifts uniform traceOfCellSets` supplies approximate lifts from `uniform : UniformLiftInput`. The [trace theorem](RationalAbc/LocalEstimate/TraceCells.lean#L78) proves the stability premise. The uniform finite lift is still an input here.

## Relative length and products

The [products ledger](data/abc-trace-products.tsv) pairs each of 54 declarations with its reading. It includes earlier formulas distributed across the trace and relative-bound modules and checks both types and values for the four definitions and abbreviations.

| Source | What to look for in the proof |
| --- | --- |
| P.M87874 | [Relative length of a block sum](RationalAbc/LocalEstimate/TraceProducts.lean#L39). Cut the first factor down to the intersection with its comparison space, then do the same for the second factor. Projection onto each factor computes the corresponding term. The [matrix inequality](RationalAbc/LocalEstimate/TraceProducts.lean#L66) bounds the sum of the image and kernel distances by the original distance. |
| P.M31633 | [Applying a matrix column by column](RationalAbc/LocalEstimate/TraceProducts.lean#L102). Tensoring a matrix with the identity maps a stack onto the stack of its images. Inserting a singleton coordinate by reindexing preserves the [sum of relative lengths](RationalAbc/LocalEstimate/TraceProducts.lean#L131), as needed for the subquotient model. |

## Limits of block systems and endomorphisms

The [limits ledger](data/abc-trace-limits.tsv) compares all 37 declarations, including the scaling laws in RescaleValuedSpace, the subquotient lemmas in TraceSpace and the projection facts used earlier.

| Source | What to look for in the proof |
| --- | --- |
| P.M29268 | [Completeness of a finite product](RationalAbc/LocalEstimate/TraceLimits.lean#L78). A bound for the sum of relative values bounds every component. Take increasing or decreasing limits componentwise, then use finiteness to pass from convergence to zero of each component to convergence of the sum. |
| P.M07586 | [Rank limits via graphs](RationalAbc/LocalEstimate/TraceLimits.lean#L217). The [graph distance identity](RationalAbc/LocalEstimate/TraceLimits.lean#L195) converts a Cauchy sequence of endomorphisms into a Cauchy sequence of subspaces. The limiting graph and its first projection both have full one-coordinate length, which gives existence and uniqueness of each output. |

## Translating vector polynomials on a finite grid

The [translation ledger](data/abc-vector-translations.tsv) compares all 31 declarations of P.M14023 and P.M13501, including the six definitions and abbreviations. The scalar lemmas at the start of [VectorTranslations](RationalAbc/LocalEstimate/VectorTranslations.lean#L24) use the earlier Witt calculus in the shared coordinate model.

| Source | What to look for in the proof |
| --- | --- |
| P.M14023 | [Two-variable evaluation](RationalAbc/LocalEstimate/VectorTranslations.lean#L82). Translate a Witt polynomial Q, multiply by a monomial in the first variable and scale a vector v. For monomial Q the two output exponents split the total slot degree. [TraceEvaluation](RationalAbc/LocalEstimate/TraceEvaluation.lean#L45) gives the evaluation map and the coefficient recovery argument. |
| P.M13501 | [A degree cutoff for the translated action](RationalAbc/LocalEstimate/VectorTranslations.lean#L200). In a block beyond the allowed displacement use the defect bound. In the other blocks a nonzero coefficient would violate the degree identity and monotonicity of inverse blocks. These two cases give vanishing above the cutoff. |

## Polynomial translation in a finite box

The [ledger](data/abc-grid-coefficients.tsv) includes two coefficient tests in TraceEvaluation. The [replay](scripts/check_grid_coefficients.py) compares the full source, including the newly named finite instance, private helpers, definitions and record constructor. It uses the same additive instance priorities locally on both sides for the nested finitely supported functions. It uses the degree box finiteness theorem from BoxGrowth at the geometric coordinate type.

| Source | What to look for in the proof |
| --- | --- |
| P.M33397 | [Which tuples survive truncation?](RationalAbc/LocalEstimate/GridCoefficients.lean#L259) — The translation matrix retains only terms in the larger box. Exactness holds on the smaller box by the degree estimate, and twists cancel on composing two exact translations. The join of the coefficient images of that smaller box carries the evaluation law and is stable under both coefficients and grid projections. |

## The two directions of grid approximation

The [ledger](data/abc-gaussian-grid-lifts.tsv) tracks all declarations of P.M31764. The [replay](scripts/check_gaussian_grid_lifts.py) elaborates one source copy on the shared valued space, Witt operators and grid projections. It compares the grid model and the separate LocalEstimate declarations. To check the cylinders and the good-box conditions against the latter, it also compares the second box record and its five helper definitions, including the strip called `uncutStrip` in the geometric model. The six repeated comparisons concern the same source declarations.

| Source | What to look for in the proof |
| --- | --- |
| P.M31764 | [From a Gaussian approximation to a graded grid](RationalAbc/LocalEstimate/GaussianGridLifts.lean#L39) — For a source cell h the allowed labels lie in a forward interval of width s starting at h times the prime power. Movement uses c instead of s. The separate strip lift has additive error ε²rΔ^(card B), with labels within two of the reflected coordinates. These records specify lifts without asserting their existence. |

## Shift operators for the pointed lift

The [shift ledger](data/abc-pointed-shifts.tsv) compares the 18 declarations of these two modules. The coefficient commutation result uses the [equivalence of operator representations](RationalAbc/LocalEstimate/WittLiftData.lean#L90) to apply the earlier elimination proof.

| Source | What to look for in the proof |
| --- | --- |
| P.M42264 | [Commutation on degree spans](RationalAbc/LocalEstimate/PointedCoefficients.lean#L58). Reduce to generators twice. The coefficient theorem applies at arbitrary indices, so the degree restrictions on the two spans can be different. |
| P.M83421 | [Shifting a union of blocks](RationalAbc/LocalEstimate/PointedShifts.lean#L59). Once the shift rule holds on each individual projector, a set inclusion for indices gives a subspace inclusion. The two concluding submodules express a mapping condition and a vanishing condition. |

## An integral Witt character

The [character ledger](data/abc-witt-character.tsv) compares 50 declarations with their isolated counterparts, including seven definition values and the constructor of the final record. This supplies the single sequence of coefficients used by both sides of the Witt lift.

| Source | What to look for in the proof |
| --- | --- |
| P.M81490 | [Uniqueness of a truncated solution](RationalAbc/LocalEstimate/EulerCongruence.lean#L87). Given X F′ ≡ F L modulo X^N with L(0) = 0, at degree m the right side uses only earlier coefficients of F. Equal constant terms start the induction, and characteristic zero with no zero divisors permits cancellation of positive m. |
| P.M05734 | [The Artin–Hasse congruence](RationalAbc/LocalEstimate/ArtinHasseCoefficients.lean#L117). Matching Euler equations gives F(X)^p ≡ F(X^p) exp(pX) through any specified precision. Apply the polynomial Frobenius congruence to the already integral prefix and use divisibility of the exponential tail by p to prove integrality of the next coefficient. |
| P.M17840 | [A product over Witt coordinates](RationalAbc/LocalEstimate/WittCharacter.lean#L78). Each ghost component is additive. Apply uniqueness to the resulting equation for the product, then specialize universal coordinates at a nilpotent parameter. |
| P.M61187 | [One sequence for every target ring](RationalAbc/LocalEstimate/WittCharacter.lean#L140). Reduce the integral coefficients modulo p and use their natural representatives. The induced ring map works for every commutative ring where p vanishes, with the nilpotence bound ν^(p^n) = 0. |

## From measurable cells to joint laws

The [ledger](data/abc-cell-filtrations.tsv) maps 43 declarations of P.M25147. Seven already belong to [GeometryModel](RationalAbc/LocalEstimate/GeometryModel.lean#L74), including the record and the predicate for splitting over cells. [CellFiltrations](RationalAbc/LocalEstimate/CellFiltrations.lean) supplies the other 36. The [replay](scripts/check_cell_filtrations.py) compares all types, four definition bodies and the record constructor. The original private disjointness lemma is checked in GeometryModel. Its later use repeats the one-line proof locally because it is private to the earlier file.

| Source | What to look for in the proof |
| --- | --- |
| P.M25147 | [Coupling an additional filtration to L²](RationalAbc/LocalEstimate/CellFiltrations.lean#L282) — For every step of a filtration z respecting all cells, intersecting with cells gives a dominated measure. Their upper tails produce one measure on Ω × ℝ with the required marginals. For all square-integrable f and g the pair consisting of the filtration of f and the shift of z by g has the law of (f(ω), t + g(ω)) under this measure. |

## From grid projections to tensor subspaces

The [ledger](data/abc-grid-tensor.tsv) follows P.M32817 through six files. The [comparison](scripts/check_grid_tensor.py) reconstructs the full source in one namespace using the common valued space, tensor span and quotient machinery. It compares the grid record and constructor, the definitions and every theorem type. Four private projection lemmas repeated by RelativeStable are credited once in RelativeModel. The `GridProjections.orthogonal` field says that distinct projections multiply to zero.

| Source | What to look for in the proof |
| --- | --- |
| P.M32817 | [Grid projections, tensor subspaces and quotient operators](RationalAbc/LocalEstimate/GridTensor.lean#L58) — A disjoint finite union splits the length of a stable subspace along the grid. For the tensor construction, a split presentation gives length dim(b) times length(U), and testing against linear functionals proves preservation of intersections in b. Operators preserving a nested pair descend to the quotient. |

## Length bounds by coordinate selection

The [replay](scripts/check_grid_realization.py) uses the shared grid, trace and subspace operators and compares all [listed declarations](data/abc-grid-realization.tsv), including the scaled subspace constructor and the maps that construct it. The [scaling lemmas](RationalAbc/LocalEstimate/RescaleValuedSpace.lean) come from two additional source excerpts, preserved in the checker without whole-module credit.

| Source | What to look for in the proof |
| --- | --- |
| P.M08625 | [A scaled copy of a subspace of tuples](RationalAbc/LocalEstimate/GridRealization.lean#L121) — Represent A modulo zero by elements of A. The new length of a lifted S is the scale times the length of S^κ ∩ A. If A contains all tuples supported on the image of an injection ι → κ, extension by zero gives a lower bound in terms of the size of ι. |
| P.M32697 | [When blocks preserve the selected grid space](RationalAbc/LocalEstimate/GridRealization.lean#L174) — A vector belongs to the selected grid space exactly when its projection equals itself. Show that the excluded components of its image vanish by checking blocks with source in the original selection and target outside the new one. |

## The induced grid and its action

The [replay](scripts/check_grid_blocks.py) compares both source files on the same coefficient model and scaled subspace. The [ledger](data/abc-grid-blocks.tsv) includes the shifted degree formula and the constructor specifying compatibility of the action. Neither the scale nor the inner box must be chosen yet.

| Source | What to look for in the proof |
| --- | --- |
| P.M78226 | [Construct the graded action](RationalAbc/LocalEstimate/GridBlocks.lean#L143) — Each coefficient sees the original grid through a shifted degree map. The fibers on the finite projector support give the induced grading. Polynomial evaluation detects equality and proves the group law by cancelling the middle operators. |
| P.M19940 | [Localize the lifted action](RationalAbc/LocalEstimate/GridBlocks.lean#L195) — The shifted degree lies between the scaled source label and that label plus the box bound. For movement, apply the defect estimate to the inverse action on evaluations. Membership of every evaluation in the target grid space implies membership of every coefficient. |

## The uniform forward grid lift

The [ledger](data/abc-forward-grid.tsv) maps the three theorems. The [comparison](scripts/check_forward_grid.py) uses the degree-box growth estimate from BoxGrowth, with an explicit definitional change of notation to the geometric coordinate model. It imports the concrete coefficient model, scaled quotient and graded action.

| Source | What to look for in the proof |
| --- | --- |
| P.M21864 | [A common width for all cell grids](RationalAbc/LocalEstimate/ForwardGrid.lean#L37) — Choose the small box by its slow growth under adding c times the slot prime powers. Scale the invariant coefficient space by the reciprocal of the small box cardinality. Its lower and upper lengths are controlled by the two box sizes, and the supremum of the enlarged bounds is independent of the cell grid. |

## Lifting the Gaussian strip

The [ledger](data/abc-strip-grid.tsv) covers TraceModel, TraceGrid and StripGrid. The [replay](scripts/check_strip_grid.py) rebuilds the whole source, including the private lemmas, with separate identifiers on the shared grid. Both sides use the seven fields of the geometric box in order as parameters for FlatBoxes. The Gaussian grid replay compares those fields, the cylinders and the good-box predicate directly with P.M31764.

| Source | What to look for in the proof |
| --- | --- |
| P.M17319 | [From a grid approximation to the lifted strip](RationalAbc/LocalEstimate/StripGrid.lean#L193) — The trace increases the defect from c to c + 1. For large D the power p^D dominates the forward width and c + 2. The floor error and the width then yield radius two. The length of the trace is at most one, converting multiplicative distortion into additive error. Existence of an initial approximation remains a premise. |

## One tolerance for every finite grid

The [uniform grid ledger](data/abc-uniform-grid.tsv) pairs all four declarations of P.M75652. With the [trace theorem](RationalAbc/LocalEstimate/TraceCells.lean#L78) this supplies both inputs to [the construction of approximate lifts](RationalAbc/LocalEstimate/TraceApproximation.lean#L246).

| Source | What to look for in the proof |
| --- | --- |
| P.M75652 | [Choosing a uniform bound](RationalAbc/LocalEstimate/UniformGrid.lean#L49). First choose a box whose enlargement by c · pʲ increases the monomial count by at most a factor of 1 + η. Take the maximum enlarged side before introducing a grid. Dividing lengths by the smaller count is legitimate because that box contains the zero monomial. The inclusion of the smaller box and the support restriction to the larger box then give the two length bounds. |

## Slot weights and the strict moment increase

The [weight ledger](data/abc-weight-supports.tsv) pairs 40 declarations, including the six definition values, both constructors, and the three elementary weight identities already used in relative duality.

| Source | Reading |
| --- | --- |
| P.M67256 | [Cross terms in a product](RationalAbc/LocalEstimate/WeightSupports.lean#L158). With constant terms one, subtracting the individual positive-degree contributions leaves only terms containing at least two nonconstant factors. |
| P.M59360 | [Strict increase of the level moment](RationalAbc/LocalEstimate/WeightSupports.lean#L281). At fixed singleton weights, every occupied level is at least the original level. For degree at least two some occupied level must be strictly higher. |

## Removing a Frobenius factor

The [descent ledger](data/abc-witt-descent.tsv) compares 49 declarations and five definition values, including a separate type comparison for the anonymous graded monoid instance. The [coordinate adapter](RationalAbc/LocalEstimate/MultiplicativePolynomial.lean#L62) converts both fields of the multiplicativity law and reuses the elimination proofs.

| Source | Reading |
| --- | --- |
| P.M39986 | [Character values by polynomial evaluation](RationalAbc/LocalEstimate/CharacterValues.lean#L76). On points obtained by base change, evaluate a polynomial with constant term one. This lets us place the value minus one in a submodule containing the positive powers of the argument. |
| P.M41683 | [Frobenius descent](RationalAbc/LocalEstimate/FrobeniusDescent.lean#L143). When p vanishes and the linear coefficients vanish, Witt multiplicativity forces all exponents to be divisible by p. Dividing the exponents gives another multiplicative polynomial. |
| P.M99666 | [Nilpotence up to the slot depth](RationalAbc/LocalEstimate/GradedCoefficients.lean#L164). Successive p-th powers move the linear coefficient one level up at a time. At the last level the next p-th power vanishes. |

## The two interpolation degrees and the best score

The [82 mappings](data/abc-score-basis.tsv) cover 73 theorems, eight
definitions and a proposition-valued record. The replay checks all eight
definition bodies. For P.M15191 it constructs the record from its counterpart
in both directions, then aligns this one carrier in the declaration types.
P.M80790 makes the coefficient field explicit at the coprimality rewrite.
P.M21141 uses the Euclidean gcd instance locally to extract the common
factor. Its last three lemmas and the last two of P.M01257 reuse
[the score separation proofs](RationalAbc/ScoreSeparation.lean#L96-L138).

| Source | What to look for in the proof |
| --- | --- |
| P.M80790 | [Local divisibility](RationalAbc/LocalOrders.lean#L184). Cancel the leading coefficient to improve the order by one. Factoring at [distinct nodes](RationalAbc/LocalOrders.lean#L242) consumes the sum of the orders, including the degree deficit at infinity. |
| P.M15191 | [One more order](RationalAbc/OrderBasis.lean#L144). One pair acquires a node factor. The other already works or is corrected by subtraction. At equality the determinant is the prescribed node product times a nonzero constant. Normalize that constant. The three fields of the transported proposition are the two degree bounds and the nodewise divisibility conditions. |
| P.M21141 | [Least cost](RationalAbc/OrderCost.lean#L110). The common multiplier pays for the shortfall at every node. The other basis vector supplies the reverse bound by its determinant. |
| P.M01257 | [Score dichotomy](RationalAbc/ScoreBasis.lean#L26). With degrees S − G and S + G, reduce the first pair to a coprime quotient. Its score is 2G and every other quotient scores at most −2G. This includes G = 0 and gives a nonnegative maximizer for all even weights. |

## The normalized score and the selected map

The [53 mappings](data/abc-score-limit.tsv) cover all 48 theorem types
and the types and bodies of three definitions and two abbreviations.
The three-node replay below also tests the [constant-weight response](RationalAbc/NodeResponse.lean#L25-L113)
against the active law from P.M06269 using the original choices of gain
and direction. It covers P.M21198 in full.

| Source | What to look for in the proof |
| --- | --- |
| P.M60514 | [Expansion](RationalAbc/ScoreExpansion.lean#L197). Positive score implies optimality. If the maximum is zero, expand both equal-degree basis pairs. Their determinant rules out a new positive score. |
| P.M54024 | [Convergence and stabilization](RationalAbc/ScoreLimit.lean#L151-L203). Normalized rounding costs at most two divided by the scale per node. A single pair whose score beats the rounding error determines all late maximizing maps. Scale positivity and decay of a constant divided by the scale reuse [FrobeniusScore](RationalAbc/FrobeniusScore.lean#L83-L86). |
| P.M34018 | [Selection](RationalAbc/ScoreSelection.lean#L29-L56). Choose a limit and a map working for every maximizing sequence. For distinct selected maps with both gains positive, the sum of gains is at most the total absolute weight change. No uniqueness of directions at zero gain is required. |

## Exceptional scores on three nodes

The [36 mappings](data/abc-three-node.tsv) cover 35 theorem types
and the definition of the rounded weight, including its body. They reuse
the exact [Frobenius evaluations](RationalAbc/FrobeniusScore.lean#L30-L57)
and the [constant-weight lemmas](RationalAbc/NodeResponse.lean#L35-L97).
The scale estimates shared with P.M54024 appear in both ledgers.

| Source | What to look for in the proof |
| --- | --- |
| P.M65112 | [Wronskian bound](RationalAbc/ScoreWronskian.lean#L35-L89). At each node the target order exceeds the Wronskian order by at most one. For equal degrees subtract a multiple to cancel the leading term. This saves the second degree at infinity. |
| P.M90542 | [Frobenius exception](RationalAbc/ThreeNodeScore.lean#L126). Remove p-th powers until the Wronskian is nonzero. If the score exceeds 3a/5 the remaining degree must be one. All three target orders are positive, forcing the identity map before restoring the Frobenius powers. |
| P.M21198 | [Boundary estimate](RationalAbc/ThreeNodeResponse.lean#L57-L81). When the real weight lies outside every strict exceptional window, rounding down can still move the integer weight into one. The upper endpoint can then exceed three times the integer weight by at most six. The normalized error tends to zero. |

## From residue labels to constraint words

The [ledger](data/abc-residue-evaluation.tsv) covers all 19 declarations of P.M38138. Both evaluations use only the underlying valued space of the prime model. [ResidueFamily](RationalAbc/LocalEstimate/ResidueFamily.lean) exposes that projection and the weighted family explicitly. The [comparison](scripts/check_residue_evaluation.py) elaborates the archive over this common interface, then compares the types, bodies and the constructor of the weighted step. It gives no credit for the separate existence or regularity properties of the full prime model.

| Source | What to look for in the proof |
| --- | --- |
| P.M38138 | [Residue evaluation](RationalAbc/LocalEstimate/ResidueEvaluation.lean#L103). For each slot, reduce the input modulo the common prime power. Shear the first residue of each digit pair by the second, put both weights at that digit’s level and take the resulting filtration step. A constraint cuts this step down to the envelope and adds back the common boundary. Substitution extends this prescription to every expression. |

## Boolean cells and L² coordinates

The [joint cell comparison](scripts/check_joint_cells.py) reuses the verified measure and filtration types and compares all [five source modules](data/abc-joint-cells.tsv). The new prime ideal space and the splitting sublattice have their own replay declarations. The source’s anonymous measurable space instance receives an explicit name in both readings.

| Source | What to look for in the proof |
| --- | --- |
| P.M52006 | [From Boolean elements to measurable sets](RationalAbc/LocalEstimate/JointCells.lean#L186) — A descending family of nonzero elements has a prime ideal omitting them all. Continuity from above at the empty set then gives the extension of a finite content. Increasing joins in the embedded algebra give a representative modulo null sets for each measurable set. |
| P.M71133 | [Splitting pairs inside a closed sublattice](RationalAbc/LocalEstimate/JointCells.lean#L302) — The complement must split every element of the sublattice. This forces uniqueness there and gives a Boolean algebra of splitting elements. |
| P.M86611 | [One joint model for all coordinates](RationalAbc/LocalEstimate/JointCells.lean#L452) — Take the common cancellation sublattice. Approximate each step from below in its threshold by non-atoms. Rational cuts then represent the steps by superlevel sets of real functions. |
| P.M64333 | [Opposite superlevels give an L² representative](RationalAbc/LocalEstimate/JointCells.lean#L490) — The pushforward measure is the filtration distribution by equality on upper rays. Its second moment gives square integrability. |
| P.M56375 | [The joint L² isometry](RationalAbc/LocalEstimate/JointCells.lean#L514) — Push the cell construction to real coordinates. Each pair comes from a coordinate and its negative. A common cancellation property passes to all elements of the resulting L² image. |

## Extending Gaussianity beyond the positive cone

The [comparison](scripts/check_gaussian_combinations.py) checks both [complete source modules](data/abc-gaussian-combinations.tsv) directly on Mathlib’s measures. The instance that makes the triangular Gaussian a probability measure is a proposition and contributes a type check.

| Source | What to look for in the proof |
| --- | --- |
| P.M78890 | [Joint laws from positive-orthant moment generating functions](RationalAbc/LocalEstimate/GaussianCombinations.lean#L100) — Exponential tilting gives analyticity along each line through (1,1). Equality in the positive quadrant then determines the joint law, assuming finite exponential moments in every direction. |
| P.M01807 | [Signed combinations from nonnegative ones](RationalAbc/LocalEstimate/GaussianCombinations.lean#L262) — Group positive and negative coefficients separately and apply the two-variable argument at (1,−1). Expand the second moment of the resulting combination to read off the variance. |

## Separating the first linear coefficients

The [factorization ledger](data/abc-character-factorization.tsv) checks 36 declarations including three definition values. The evaluation identity is reused from the scalar calculus. The two applications of methods on the imported predicate use explicit arguments in the isolated replay.

| Source | Reading |
| --- | --- |
| P.M17682 | [Character factorization by induction](RationalAbc/LocalEstimate/CharacterFactorization.lean#L218). Cancel the linear coefficients by a product of characters with polynomial inverses. Frobenius descent lowers the slot cutoff, and expansion restores the index shifts. |
| P.M39887 | [Recovering the parameter sum](RationalAbc/LocalEstimate/CharacterProduct.lean#L188). At level zero and exponent p^i, the coefficient minus the sum of the matching parameters lies in the prescribed error subspace. The hypotheses on R′ control both higher powers and cross terms. |

## Reversing the level index

The [reversal ledger](data/abc-character-reversal.tsv) compares 26 declarations, four definition values and both constructors. The hypotheses on the original family of nilpotent parameters remain explicit.

| Source | Reading |
| --- | --- |
| P.M14463 | [Extracting a shifted coefficient](RationalAbc/LocalEstimate/ShiftedCharacter.lean#L163). With j the coordinate level in slot l, the exponent p^(dep l − 1 − j) on the level-zero variable recovers the parameter at D up to terms of degree at least two with prescribed weights. |
| P.M89247 | [Leading terms after refactorization](RationalAbc/LocalEstimate/CharacterReversal.lean#L70). The difference of the monomial products has unchanged slot weights and strictly higher level moment. At integer points a separate estimate places the discrepancy at normalized weight at least p. |

## Existence of the operator lift

The [operator lift ledger](data/abc-character-lift.tsv) compares six declarations including the definition of the pulled-back degree spaces. The [commuting coefficients argument](RationalAbc/LocalEstimate/CommutingCoefficients.lean#L37) uses the earlier elimination proof to work in a commutative subalgebra.

| Source | Reading |
| --- | --- |
| P.M61223 | [Constructing the four fields](RationalAbc/LocalEstimate/CharacterLift.lean#L71). The monomial claim uses the strict level moment estimate. The point and single-coordinate claims instead use prefix cancellation and the degree bound on each inverse. |
| P.M23357 | [Operator lift existence](RationalAbc/LocalEstimate/OperatorLiftExistence.lean#L21). For every character coefficient sequence and operator family satisfying the cutoff, apply the construction inside the commutative algebra generated by the coefficients. |

## Annihilators and the dimension test

The [dimension ledger](data/abc-dual-dimensions.tsv) pairs all 45 declarations and four definition values. The first three rows point to the existing [simplex count estimates](RationalAbc/Elimination/WeightedSimplexCount.lean#L178).

| Source | Reading |
| --- | --- |
| P.M19582 | [Dimension of a translated annihilator](RationalAbc/LocalEstimate/DualDimensions.lean#L131). Reflect each slot’s levels to exchange ordinary and dual weights. Translation by y and by −y preserve the truncation, so translation changes no dimensions here. |
| P.M30009 | [Kernel from the low and high images](RationalAbc/LocalEstimate/DualCoefficients.lean#L170). Surjectivity from low dual weights and equality of dimensions give injectivity on that summand. If high weights map to zero, they therefore constitute exactly the kernel. |

## Distances in small filtration quotients

The [ledger](data/abc-quotient-metric.tsv) covers all seven declarations of P.M83693 in [QuotientMetric](RationalAbc/LocalEstimate/QuotientMetric.lean). The [replay](scripts/check_quotient_metric.py) includes all three private integral lemmas. It uses the same lattice and filtration transport as the cutoff comparison, including P.M26432. There are no new definitions.

| Original module | Proof review |
| --- | --- |
| P.M83693 | [Distances in small filtration quotients](RationalAbc/LocalEstimate/QuotientMetric.lean#L35) — At bounded levels, each directed error integrates over a rectangle of area 4R². Summing the two directions and doubling bounds the loss of squared distance by 16R² times the value of the subspace removed. Truncating both inputs controls the four tails since restriction is nonexpansive. The final CAT(0) estimate bounds the squared error in a homogeneous contraction’s preservation of the doubled midpoint by the loss of squared distance. |

## Step constraints and first moments

The [ledger](data/abc-filtration-bounds.tsv) covers 33 declarations in [FiltrationBounds](RationalAbc/LocalEstimate/FiltrationBounds.lean). The [replay](scripts/check_filtration_bounds.py) checks their types and the constructor of the closed-family predicate after the lattice and filtration transport. The source name `w927538` denotes the closure theorem in this group and the earlier formula for the steps of a nonzero multiple. The replay distinguishes those uses explicitly.

| Original module | Proof review |
| --- | --- |
| P.M47387 | [Closed step constraints](RationalAbc/LocalEstimate/FiltrationBounds.lean#L34) — A gap of at least r between the two joint coordinates bounds the corresponding tail probability by squared distance divided by r². Two such bounds plus left continuity approximate a step of the limit by an allowed step. |
| P.M00188 | [Sampling on a uniform grid](RationalAbc/LocalEstimate/FiltrationBounds.lean#L138) — A right-endpoint sum costs at most the mesh times a total variation term plus the accumulated cell allowances. Applying this to bounded finite-step filtrations yields the quadrature bound. The last three estimates assume total value one. |
| P.M81629 | [Ordered filtrations and first moments](RationalAbc/LocalEstimate/FiltrationBounds.lean#L301) — The shifted-step estimate passes order inequalities through limits. For bounded ordered filtrations, the joint coordinates are ordered almost everywhere, so the mean absolute gap equals the difference of first moments. For the final indicator inequality, a nonnegative gap has integral zero and vanishes everywhere by left continuity. |

## Pairing one-level residue selectors

The [replay](scripts/check_residue_selectors.py) of [all eight declarations](data/abc-residue-selectors.tsv) projects the P.M46990 law record to its first four fields. These are the exact addition, scalar, Gram and restriction statements. The other fields and their parameters κ₁ and l do not enter these proofs. The projected carrier keeps the underlying valued space. The checker compares this smaller record and its constructor, checks the shared Gram kernel and right fold, then compares the selector and all seven theorems with these projected assumptions. No existence of a residue model follows from the selector lemmas.

| Source | What to look for in the proof |
| --- | --- |
| P.M43550 | [Gram kernel on individual levels](RationalAbc/LocalEstimate/GaussianData.lean#L80) — A selector at positive level i has a single unit entry at digit i − 1. At level zero it vanishes. The resulting pairing is zero for distinct labels and κ times the smaller level for matching labels. |

## Gaussian projections of a joint cell measure

The [comparison](scripts/check_gaussian_couplings.py) verifies the two supporting definitions from P.M30832:50 and P.M79179:32–33 separately. The [module ledger](data/abc-gaussian-couplings.tsv) contains the statements of all declarations in P.M30217. The finite cone sum uses the existing right fold in ShiftedBoxEstimate.

| Source | What to look for in the proof |
| --- | --- |
| P.M30217 | [Coupling with one extra filtration](RationalAbc/LocalEstimate/GaussianCouplings.lean#L144) — A splitting hypothesis on the extra filtration constructs the joint measure. Nonnegative Gaussian combinations of the filtrations identify all signed projections of that measure. In particular the covariance with the extra variable is a cone inner product. |

## Choosing duality and lifting together

The [duality ledger](data/abc-character-duality.tsv) compares 30 declarations and four definition values. The [derivative adapter](RationalAbc/LocalEstimate/DualRepresentation.lean#L34) identifies the constant term of a derivative with the corresponding coefficient.

| Source | Reading |
| --- | --- |
| P.M02900 | [Evaluate the integer character](RationalAbc/LocalEstimate/ReversedEvaluation.lean#L171). Reversing the levels in every slot gives the integer evaluation of the factored polynomial when the parameters vanish beyond the prescribed depths. |
| P.M93783 | [A duality map for N ≤ p](RationalAbc/LocalEstimate/DualCharacterImage.lean#L75). Apply the operator to a truncated polynomial and take its constant term. This yields the annihilator identity for every predicate on slot degrees and the translation identity at integer points. |
| P.M92145 | [The duality data](RationalAbc/LocalEstimate/WittDuality.lean#L23). Choose these maps for N ≤ p and use zero above p. Specializing the degree tests gives the exact kernel and the required annihilator images. |
| P.M91836 | [Simultaneous choice](RationalAbc/LocalEstimate/WittLifting.lean#L21). Both constructions use the same character coefficients. One polynomial family works for the duality maps and for every representation satisfying the slot cutoff. |

## A pointed lift for every approximate action in range

The [pointed action ledger](data/abc-pointed-action.tsv) checks all 28 declarations in P.M72799 including three definition values. Its final comparison uses the exact theorem after supplying the common lifting result of P.M91836.

| Source | Reading |
| --- | --- |
| P.M72799 | [The pointed lift](RationalAbc/LocalEstimate/PointedLift.lean#L19). The [grid argument](RationalAbc/LocalEstimate/PointedAction.lean#L418) coarsens labels by p^D and proves the required support bounds. The common lifting theorem chooses the maps before the approximate action is specified. |

## Matching the discrete and Gaussian scales

The [ledger](data/abc-scale-comparison.tsv) pairs one structure with its 23 supporting results. The [replay](scripts/check_scale_comparison.py) compares the structure constructor and all theorem types. Both sides use the same Gaussian data interface. Its evaluation identity is explicit in this edition. The source uses the construction of the data to reduce the same identity by definition.

| Source | Proof review |
| --- | --- |
| P.M60705 | [Five compatibility laws](RationalAbc/LocalEstimate/ScaleCompatibility.lean#L31). The two envelope and two atom identities rescale the parameters. The fifth says that reducing an integer modulo pⁿ preserves all translated weight spaces of depth at most n. |
| P.M04007 | [Proof of compatibility](RationalAbc/LocalEstimate/ScaleComparison.lean#L266). Finite intersections become meets and unions become joins. Substituting the twisted steps identifies the two evaluations. Congruent representatives have identical truncated Witt points, so the polynomial constraint survives reduction. |

## Thresholds on weighted Gaussian coordinates

The [ledger](data/abc-threshold-construction.tsv) follows all 23 declarations of P.M86419. The [replay](scripts/check_threshold_construction.py) compares types and the four definition values after projecting the source interfaces. It reads the theorem statements from the archive and uses the translated proofs. It also checks the projected P.M57609:12–14 target. This is a conditional construction.

The first six declarations (lines 23–52) use [BlockImages](RationalAbc/LocalEstimate/ThresholdBlocks.lean). They retain the cyclic spans, length-preserving maps and two image laws of P.M30832. The [adapter](RationalAbc/LocalEstimate/ThresholdBlocks.lean#L162) shows how the single-twist identity from P.M73559:162 and the sum and splitting identities of P.M16955:107,121 supply the two shift assumptions. Those results and the model remain inputs here.

From line 54 the [smaller interface](RationalAbc/LocalEstimate/GaussianData.lean#L126) suffices. It assumes positive κ, bounded levels, uniform labels, the linear laws, Gaussianity for the chosen tuple, the model and its twisted step formula, and the two shift identities. The proof of line 57 uses the untwisted model on single-coordinate weights and P.M64333:13 in place of the two signed lifts. Lines 88 and 94 identify the sum with a single weight. For lines 155, 162 and 168 the replay also proves the sum statements by rewriting with that equality and the model’s step formula. The regression calculation reuses [the scalar argument](RationalAbc/LocalEstimate/ThresholdRegression.lean).

| Source | What to look for in the proof |
| --- | --- |
| P.M86419 | [Construct the shifted thresholds](RationalAbc/LocalEstimate/ThresholdConstruction.lean#L240) — A three-selector sum yields variance (4j + 2)κ and residual variance 2κ j/(j + 1). Couple it to the observed coordinates and pull the Gaussian bound back to cells. The original model is preserved. |

## The local estimate as a theorem with 24 inputs

An auxiliary comparison covers the vanishing subspaces, the scale bounds, the word length laws and their constructor in P.M35199 and P.M67108. It uses the projected sampling hypothesis and gives neither file whole-module credit.

The [ledger](data/abc-estimate-assembly.tsv) lists each source declaration. The [replay](scripts/check_estimate_assembly.py) uses the projected sampling hypotheses of [LocalComparison](RationalAbc/LocalEstimate/LocalComparison.lean).

| Source | Proof review |
| --- | --- |
| P.M57609 | [Assembling the local estimate](RationalAbc/LocalEstimate/EstimateAssembly.lean#L24). The two relative bounds share the weight, threshold and lattice-word estimates. The lower bound uses the additional projection, box-kernel and low-weight results. The final comparison remains a premise of this theorem. |

## Discharging the local estimate inputs

The [ledger](data/abc-local-estimate-proof.tsv) lists each source declaration. The [replay](scripts/check_local_estimate_proof.py) uses the projected sampling hypotheses of [LocalComparison](RationalAbc/LocalEstimate/LocalComparison.lean).

| Source | Proof review |
| --- | --- |
| P.M02305 | [The local estimate at the auxiliary height](RationalAbc/LocalEstimate/LocalEstimateProof.lean#L54). This application supplies all 24 inputs to the assembly. It chooses scales before the prime and the sample. The length laws still require sampling, uniformity, a positive budget k and the scale window (k+1)F² ≤ σ, σ³ ≤ p. |

## Comparing upper and lower lengths

The [replay](scripts/check_combine_bounds.py) checks all [nine declaration types](data/abc-combine-bounds.tsv) on the same sampling interface. The source builds the Gaussian data from digit blocks and derives the eventual approximation. Here the sampling hypothesis supplies these consequences for a single model. The calculation still requires a prime greater than two for the approximation.

| Source | Proof review |
| --- | --- |
| P.M77216 | [Final length comparison](RationalAbc/LocalEstimate/CombineLocalBounds.lean#L114). Reducing the integers modulo pⁿ preserves the polynomial constraints. The upper comparison costs one error term. For the lower comparison a local inverse transfers the vanishing condition and the leaf budget controls the accumulated error. |

## Slot degrees and block products

The `abc-slot-polynomial` replay checks all ten declarations of P.M13836. The last theorem takes the integer-indexed projectors as an explicit family. P.M61352:29–37 is compared textually after that substitution. Its four laws are retained. This does not construct a one-slot approximation or its spectral projectors.

| Source | What to look for in the proof |
| --- | --- |
| P.M13836 | [Lift a slot polynomial into the grid](RationalAbc/LocalEstimate/SlotPolynomial.lean#L117) — Digit i is raised to a p^(j β − i) power. Degree b − a on a single block becomes (b − a) p^(j β) at β, and multiplication adds the degrees in order. |

## Ordered products and one-slot errors

The `abc-slot-products` replay checks all 17 declarations of P.M25686. [Slot estimates](RationalAbc/LocalEstimate/SlotEstimates.lean) supplies the two directions of the shift estimates and the ambient one-slot interface at P.M61352:39–49. The functional calculus and its commutation law at P.M39365:255–256,287–289 remain explicit inputs. No choice of one-slot approximations is proved here.

| Source | What to look for in the proof |
| --- | --- |
| P.M25686 | [Multiply operators on different slots](RationalAbc/LocalEstimate/SlotProducts.lean#L109) — Double commutation and the cancellation hypotheses allow swaps between distinct slots. This yields a product unit with its inverse factors in the same order. |

## Gaussian steps and their distances

The [six declarations](data/abc-gaussian-cuts.tsv) use the distribution of one coordinate at a time. The [replay](scripts/check_gaussian_cuts.py) compares their types and four supporting definitions on the common model.

| Source | Proof review |
| --- | --- |
| P.M72871 | [Gaussian steps and lattice distance](RationalAbc/LocalEstimate/GaussianCuts.lean#L120). At variance v > 0, moving the cut by r costs at most r / √(2πv). Comparing two filtrations at distance at most e then costs at most 2(e/r)² + 2r / √(2πv). The last theorem projects the global model to a reduction that preserves filtration steps. |

## The interval model of a subquotient

The [ledger](data/abc-trace-interval.tsv) covers all 19 declarations of P.M21307. The [replay](scripts/check_trace_interval.py) checks the types and both definition bodies. It shares the submodule and filtration types and expands the filtration abbreviation. The image identity and concrete trace on filtrations use the supporting declarations of P.M24813. The extra preimage formula in the reading is outside this count.

| Original module | Proof review |
| --- | --- |
| P.M21307 | [Lifting through a quotient](RationalAbc/LocalEstimate/TraceInterval.lean#L72) — [Lift a subspace](RationalAbc/LocalEstimate/TraceSpace.lean#L201) by taking its preimage and removing the singleton index. This preserves [intersections](RationalAbc/LocalEstimate/TraceLength.lean#L118) and sums. For matrix images add the kernel in every output coordinate. In one coordinate, trace and lift give inverse order maps between the interval [b,a] and subspaces of a/b. The trace length on this interval is the original value minus the value of b, so restricting every filtration step and applying the isomorphism gives the concrete trace. |

## Eventual grid approximations

The `abc-grid-assembly` replay checks all 17 declarations of archive P.M83425 on [GridInputs](RationalAbc/LocalEstimate/GridInputs.lean). It assumes the block and Gaussian model data, the spectral calculus, one-coordinate cut agreement, three cancellations and the one-slot conclusion of archive P.M64368:29–37. [Combining block estimates](RationalAbc/LocalEstimate/BlockMotion.lean#L18) supplies this last field under the hypotheses below. Constructing those inputs from a sampling instance remains separate.

For the [block from k to k′](RationalAbc/LocalEstimate/GridActionModel.lean#L36) the left projector is k′ and the right projector k. [The single slot formula](RationalAbc/LocalEstimate/SlotPolynomial.lean#L117) with a = k′ β and b = k β gives degree (k β − k′ β) p^(j β). The [weight of T](RationalAbc/LocalEstimate/GeometryModel.lean#L149) is 1 on T and 0 elsewhere, valued in the nonnegative reals. In [SlotApproximation](RationalAbc/LocalEstimate/SlotEstimates.lean#L119), `defect` and `pt` use [MovesSteps](RationalAbc/LocalEstimate/SlotEstimates.lean#L91), the two [MapsSteps](RationalAbc/LocalEstimate/SlotEstimates.lean#L64) bounds from archive P.M94311:198–200. The proof takes the forward direction of each pair.

For a vertical cut, stability and the [length identity for a unit](RationalAbc/LocalEstimate/GridInputs.lean#L25) (archive P.M41338:18–21) imply equality by archive P.M87874:72. Applying the map inequality to a unit and its inverse proves the identity. The final point estimate uses `Y_eq` to recover the defining equality in archive P.M16955:218.

| Source | What to look for in the proof |
| --- | --- |
| P.M83425 | [Assemble the grid action](RationalAbc/LocalEstimate/GridAssembly.lean#L150) — Order the one-slot factors, add the degree vectors, and change one integer twist at a time. The eventual numerator is card σ times the natural ceiling of a common upper bound. |

## From uniform motion to the one-slot approximation

In this section, P.M numbers with line references use the archive. Links to the reading edition use its own line numbers, which include headers and layout adjustments.

The `abc-slot-motion` replay compares two conditional statements from [P.M64368](Edition/P/CoordinateModels/T/TransportOfWittActionApproximations.lean#L20). Its original block is indexed by a real κ. See [the positivity and pairing laws](Edition/P/CoordinateModels/Z/ZetaEmbeddingsOfLevelLattices.lean#L68) and [the block definition](Edition/P/CoordinateModels/Z/ZetaEmbeddingsOfLevelLattices.lean#L87). Here `BlockMotion` permits an arbitrary family of opposite pairs. The archive uses the affine line of P.M61352:22–25. The replay assumes [the common negative half](Edition/P/CoordinateModels/A/AffineLineGradingsAndWittExpansions.lean#L36), [the defect estimate](Edition/P/CoordinateModels/W/WittTorusProductApproximateAction.lean#L168) and [the integer-point estimate](Edition/P/CoordinateModels/W/WittTorusProductApproximateAction.lean#L198). Those are theorems in the archive. Their conclusions use no explicit κ.

The two further hypotheses are [compatibility of spectral evaluation](Edition/P/CoordinateModels/F/FunctionalCalculusForGradings.lean#L294) and [the ambient expansion](Edition/P/CoordinateModels/W/WittVectorTorusProducts.lean#L139). P.M39365:259 covers all functions, including the zero-evaluation case at :266. [Compatibility](RationalAbc/LocalEstimate/SlotTransport.lean#L108) retains that full statement, although the calculation uses only floor characters. Under compatibility, [action transport](RationalAbc/LocalEstimate/SlotTransport.lean#L130) proves naturality of the actual digit product. [Two-sided step transport](RationalAbc/LocalEstimate/SlotTransport.lean#L54) absorbs the unit-action rewrite using P.M94311:198–200. The replay takes the larger constant to obtain a single bound. It does not prove the archived theorem from a block alone.

| Source | What to look for in the proof |
| --- | --- |
| P.M64368 | [Transport the block action](RationalAbc/LocalEstimate/SlotMotion.lean#L67) — Take the larger of the defect and integer-point constants. Transport both estimates into the ambient space and combine them with the polynomial expansion. |

## Power series of upper triangular operators

The `abc-slot-series` replay checks all 18 declarations of P.M01316 including the expansion constructor. The [degree-k part](RationalAbc/LocalEstimate/SlotSeries.lean#L30) evaluates the monomials at τ, so it is an element of the coefficient algebra. An [expansion](RationalAbc/LocalEstimate/SlotSeries.lean#L87) has constant coefficient 1 and each coefficient at I shifts the grading by the total degree of I. [Integer resolutions](RationalAbc/LocalEstimate/IntegerResolution.lean) retain the complete family of orthogonal projections indexed by ℤ and the summable second moment of the ranks. The column assembly argument uses convergence in rank, while each fixed block of a product involves only finitely many middle indices. These results do not assert that a particular opposite pair supplies such a resolution.

| Source | What to look for in the proof |
| --- | --- |
| P.M01316 | [Expand one coordinate at a time](RationalAbc/LocalEstimate/SlotSeries.lean#L165) — Assemble the coefficient of degree i from the blocks in row b − i of each column b. The multiplication rule is convolution because intermediate indices are bounded by the endpoints. |

## Summing costs over the prime divisors

The [source ledger](data/abc-prime-costs.tsv) covers all ten declarations of P.M22911 and P.M87996. [The comparison](scripts/check_prime_costs.py) uses the per-prime inequalities in the teaching model as hypotheses. It does not construct the local model.

| Source | What to look for in the proof |
| --- | --- |
| P.M22911 | [Costs over prime factors](RationalAbc/LocalEstimate/PrimeCosts.lean#L129). The single-place bounds are assumptions of `Places`. Multiplying by log ℓ and summing over prime factors gives the upper bound φ log m times the relative rank and a triangle inequality. |
| P.M87996 | [Integer costs away from q](RationalAbc/LocalEstimate/PrimeCosts.lean#L166). At q the assumed height inequality cancels the q term of the degree defect. Pairwise coprimality keeps the remaining local losses disjoint, so their sum fits into one defect away from q. The replay specializes the degree bound to one coordinate and projects the shifted-index monotonicity after taking real values. |

## Slot expansions from integer resolutions

The `abc-slot-expansion` replay compares all 14 archive declarations of P.M71116, including the digit operators in [SlotTransport](RationalAbc/LocalEstimate/SlotTransport.lean). [ResolutionLaws](RationalAbc/LocalEstimate/SlotExpansion.lean#L36) uses the spectral stability theorem and three properties of the integer resolution from archive P.M39365:280,332–334. The upper-space identity is unused. The transport theorems assume compatibility at archive P.M39365:259. The digit and series calculations do not need this compatibility. [The expansion hypothesis](RationalAbc/LocalEstimate/SlotExpansion.lean#L165) of the one-slot approximation follows under the resolution and character laws. The [digit congruence](RationalAbc/LocalEstimate/SlotExpansion.lean#L133) and [transport identity](RationalAbc/LocalEstimate/SlotTransport.lean#L130) drop the unused primality assumption at archive P.M71116:113,116. The expansion does not require oddness. It is the two motion bounds at archive P.M90351:146,168 that assume p ≠ 2.

| Source | What to look for in the proof |
| --- | --- |
| P.M71116 | [Expand the ordered digit product](RationalAbc/LocalEstimate/SlotExpansion.lean#L137) — Both sign operators are diagonal in their own resolutions. Matching lower spaces gives triangular blocks. Conjugate each digit, multiply the expansions and reverse the order for the inverse. |

## Strict complementary cuts and floor moments

The `abc-filtration-cuts` replay checks all four archive P.M49463 lemmas. The first two bound an integral by a summable second moment and the valuation of a join by a convergent sum. Opposite steps split a cancelling subspace at every real threshold when the complementary side is strict. The final result supplies the summability condition in an integer resolution at spacing δ > 0.

| Source | What to look for in the proof |
| --- | --- |
| P.M49463 | [Group the floor masses by integer](RationalAbc/LocalEstimate/FiltrationCuts.lean#L91) — Integrate the square of the rounded variable on each bin. The step valuation drops by exactly the mass of the bin. |

## Fiber cells and tests on closed rays

The `abc-spectral-cells` replay checks the 17 theorem types of archive P.M14511. [SpectralRank](RationalAbc/LocalEstimate/SpectralRank.lean) supplies partial readings of archive P.M09775 and P.M41338. It works over a field in universe zero and reuses the proof of completeness in rank from TraceLimits. Those helpers are compiled prerequisites outside this comparison.

| Source | What to look for in the proof |
| --- | --- |
| P.M14511 | [Pass an image bound to the limit](RationalAbc/LocalEstimate/SpectralCells.lean#L142) — Finite approximations send S into T. Their rank error bounds the extra image left over. Earlier lemmas establish that the unselected fiber cells have vanishing length and that closed rays suffice for Borel induction. |

## Transporting a maximizing pair to an affine chart

The [89 mappings](data/abc-score-charts.tsv) cover 82 theorem types
and the types and bodies of seven definitions. The replay reuses the
basis argument over the original coefficient field. The same maximum
persists over an extension for even weights. For general weights these
lemmas only transport the score of a specified pair.

| Source | What to look for in the proof |
| --- | --- |
| P.M51580 | [Homogeneous factorization](RationalAbc/HomogeneousForms.lean#L170-L189). At a finite point, order at least m gives a power of a linear factor. At infinity the factor becomes 1 after dehomogenization and the remaining degree budget drops by m. |
| P.M54101 | [Coprimality after substitution](RationalAbc/ProjectiveChanges.lean#L139-L160). Transform a Bézout relation. Any common factor must divide a power of the linear form for the preimage of infinity. At least one transformed polynomial is coprime to it. |
| P.M57807 | [Field extension](RationalAbc/ScoreExtension.lean#L24-L45). A coefficient embedding preserves degree at infinity, multiplicity at a finite point and the zero target equation. |
| P.M58930 | [Three coordinate rules](RationalAbc/ScoreCoordinates.lean#L21-L48). Pull back both polynomials on the source side. On the target side act on the ordered pair (g,f), since the map represents g/f. Each rule tracks both map and total score. |
| P.M78635 | [No better competitor](RationalAbc/ScoreCharts.lean#L44-L61). The mapped gap basis bounds every coprime pair in the extension by twice the original gap. The original maximum is at least zero and reaches that bound even when the gap vanishes. [Move the chart](RationalAbc/ScoreCharts.lean#L70-L102) by sending infinity outside the embedded finite field. Pull competitors back along the inverse matrix. |

## Centering a filtration and summing its grid increments

The [comparison](scripts/check_filtration_centering.py) pairs all nineteen theorems in P.M88122 and P.M09622. The replay also checks the two supporting definitions in P.M47483. The [ledger](data/abc-filtration-centering.tsv) distinguishes the complete modules from that supporting material.

| Source | What to look for in the proof |
| --- | --- |
| P.M88122 | [Centering a filtration](RationalAbc/LocalEstimate/FiltrationCentering.lean#L66). On a lattice of total value one, the first moment splits off as a scalar component of squared distance. The midpoint inequality applies the Hadamard bound before removing this component. |
| P.M09622 | [Indicator pairings on a grid](RationalAbc/LocalEstimate/FiltrationCentering.lean#L122). Discretize to a bounded grid and use the right endpoint of each interval to evaluate its integral. The replay includes the range and grid predicates from P.M47483:13–16. |

## Cancellation on measurable cells

The `abc-cell-cancellation` replay checks all three theorem statements and the measurable-space definition in archive P.M38440. The application to the inverse image of a measurable set under a sum of coordinate pairs occurs in archive P.M73559:260–270.

| Source | What to look for in the proof |
| --- | --- |
| P.M38440 | [Extend the closed-ray test to a product](RationalAbc/LocalEstimate/CellCancellation.lean#L58) — The auxiliary σ-algebra controls both the cell and its complement. Check the inverse images of the closed rays for each coordinate to obtain measurability for the product map. No countability assumption on the index set is needed. |

## Integrated levels and box sums of opposite pairs

The `abc-filtration-levels` replay checks the nine theorem types of archive P.M80717 and seven of archive P.M33384.

| Source | What to look for in the proof |
| --- | --- |
| P.M80717 | [Apply a finite operation to corresponding levels](RationalAbc/LocalEstimate/FiltrationLevels.lean#L110) — Use monotonicity and the bound on decreases to pass left continuity, both limits at infinity and the weighted tail integrals. The earlier integrated distance bound uses total length one but this construction does not. |
| P.M33384 | [Combine opposite pairs](RationalAbc/LocalEstimate/FiltrationLevels.lean#L171) — Require the first pair to cancel on the steps of both members of the second pair. A filtration with cancellation against each pair separately then has cancellation against their box sum. |

## Spectral evaluation on the cells of an opposite pair

The `abc-spectral-evaluation` replay compares all 78 declarations in archive P.M39365, including the private lemmas, 12 definition or abbreviation bodies and the constructors of all three records. The OppositePair record is shared with [ThresholdBlocks](RationalAbc/LocalEstimate/ThresholdBlocks.lean). [SpectralTransport](RationalAbc/LocalEstimate/SpectralTransport.lean) supplies partial readings of archive P.M41338, P.M58294, P.M75375 and P.M94311. Its proofs are prerequisites outside the 78 comparisons.

[SpectralLaws](RationalAbc/LocalEstimate/SpectralLaws.lean) specializes the slot interfaces to this calculus. It proves compatibility, the character laws and the resolution laws, hence the required polynomial expansions. The block motion estimates remain separate inputs.

| Source | What to look for in the proof |
| --- | --- |
| P.M39365 | [Decompose the pair by floor values](RationalAbc/LocalEstimate/SpectralEvaluation.lean#L358) — The cell of a bin is the image of its indicator projector. The second moment controls the weighted sum of lengths. The common-cell test for equality identifies every diagonal function, and the formulas for the two closed rays give both cutoff spaces. |

## Gaussian projections from integer spectral bins

The `abc-gaussian-projectors` replay checks the eight lemmas of archive P.M50209. It locates two proofs in [GridInputs](RationalAbc/LocalEstimate/GridInputs.lean) and six in [GaussianProjectors](RationalAbc/LocalEstimate/GaussianProjectors.lean). The one-coordinate calculation from archive lines 67–69 is factored out as `floorProjector_first` and used in the proof of the full product.

| Source | What to look for in the proof |
| --- | --- |
| P.M50209 | [Multiply the individual bin projectors](RationalAbc/LocalEstimate/GaussianProjectors.lean#L66) — The first coordinate is in L² by the Gaussian marginal. Identifying the given opposite pair with that coordinate requires both positive and negative step identities. Taking intersections then gives the ordered product. |

## Opposition and stability under a uniform bound on steps

The `abc-filtration-symmetry` replay checks all 18 theorem statements in archive P.M58294. Its first result is already in [SpectralTransport](RationalAbc/LocalEstimate/SpectralTransport.lean). In the distance estimate, the integrability input from archive P.M80717:33 follows by setting the shift to zero in the general result in FiltrationMetric.

| Source | What to look for in the proof |
| --- | --- |
| P.M58294 | [Control the filtration distance by the level distances](RationalAbc/LocalEstimate/FiltrationSymmetry.lean#L120) — Bounded levels give an integral over a finite interval. Truncation handles the two tails separately. The next lemma shows that each such tail distance depends only on the distribution. |

## A rational determinant-one frame for the interpolation columns

The [ten theorem pairs](data/abc-rational-frame.tsv) cover P.M19157.
The theorem at line 76 uses the proposition-valued record from
P.M87624 lines 18–22. The replay checks an equivalence in both
directions by copying the three fields before aligning the record
names. No other carrier is identified. The supporting
[regularity tests](RationalAbc/LocalEstimate/FrameRegularity.lean#L26-L81)
are excerpts from earlier modules.

| Source | What to look for in the proof |
| --- | --- |
| P.M19157 | The rational matrix has determinant one after dividing by the common denominator. The regularity tests separate finite nodes from infinity. The checked comparison transports the three fields of the prescribed frame in both directions. |
| P.M19157 lines 16–52 | [The inverse target frame](RationalAbc/LocalEstimate/RationalFrame.lean#L32-L71) puts the error in the second component. For a finite target this is the second polynomial minus the target times the first. At infinity it is the negative of the first. |
| P.M19157 lines 54–107 | [The determinant is the square of the common denominator](RationalAbc/LocalEstimate/RationalFrame.lean#L75-L132). At a node the second component in target coordinates vanishes to order at least 2n before division. This pays for division by the denominator and then by the local factor. At infinity the two degree bounds give opposite shifts. |
| P.M19157 lines 109–132 | [The primitive representative](RationalAbc/LocalEstimate/RationalFrame.lean#L136-L156) uses the stronger `primitive_pair` lemma even though this signature excludes the zero pair. Bézout supplies a polynomial second column and the upper triangular factorization yields a specialization at every finite query. This does not prove the action of the frame on vector-valued sections. |

## Rational sections and local pole bounds

The [27 pairs](data/abc-rational-sections.tsv) cover P.M41642 with
23 theorem types, three definitions and one proposition-valued
record. The comparison takes the node, off-node and infinity tests
in both directions. It aligns the predicate name before comparing
types and bodies, and proves equality of the two spans directly
from the equivalence of section predicates.

| Source | What to look for in the proof |
| --- | --- |
| P.M41642 | The local conditions at a node, away from the nodes, and at infinity describe the same section predicate in both versions. Transporting these three conditions in both directions gives equality of the spans. |
| P.M41642 lines 12–42 | [Test regular vectors](RationalAbc/LocalEstimate/RationalSections.lean#L87-L119) on generators over the base field. Extending a linear functional to the rational function field leaves a regular scalar coefficient. |
| P.M41642 lines 44–80 | [Read a value at the query](RationalAbc/LocalEstimate/RationalSections.lean#L123-L159) by reducing modulo the local parameter. This commutes with linear endomorphisms and with multiplying by polynomials evaluated at the query. |
| P.M41642 lines 82–117 | [Clear the poles](RationalAbc/LocalEstimate/RationalSections.lean#L164-L201) at a node by its upper level bound. A functional killing level $a$ needs only exponent $a-1$, since the integer levels above it contribute zero. |
| P.M41642 lines 119–138 | [The section test and its span](RationalAbc/LocalEstimate/RationalSections.lean#L206-L225) use different scalars. A rational multiple of a section can have a pole. Membership in the span alone does not supply a value at the query. |

## Transfer through the rational frame

The [18 declaration pairs](data/abc-rational-action.tsv) cover
P.M87624 with ten theorem types, six definitions or abbreviations,
the frame predicate and the rational action record. The replay
constructs the two action records in both directions and checks the
round trips, including the underlying shear actions. It checks the
stability and frame predicates in both directions and uses the
section equivalence of P.M41642. The type and body comparisons
align these records, their relevant projections, the section span,
the weight projection and the shifted span. The latter two bodies
are compared separately within this suite.

| Source | What to look for in the proof |
| --- | --- |
| P.M87624 | The rational action transports the section conditions. The check maps each record in both directions, proves the two round trips and uses the section predicate equivalence from P.M41642. |
| P.M87624 lines 12–37 | [Regularity and the three frame conditions](RationalAbc/LocalEstimate/FrameRegularity.lean#L131-L144) describe the input matrix. The [action record](RationalAbc/LocalEstimate/RationalAction.lean#L25-L55) assumes a rational representation and its behavior on regular vectors and specialization. |
| P.M87624 lines 39–95 | [On pure weight $i$](RationalAbc/LocalEstimate/RationalAction.lean#L59-L120), the diagonal contributes exponent $-2i-1$. It produces the level change $n_v(2i+1)$ at node $v$ and $G(2i+1)$ at infinity. |
| P.M87624 lines 97–137 | [The shifted span](RationalAbc/LocalEstimate/RationalAction.lean#L122-L166) absorbs the upper triangular correction. Raising a weight by $l$ lowers its required level by $2Gl$. The frame then transports each generator to the same target level, so the conclusion extends to their span. |

## Prime lifts from the triangular induction

| Source | What to look for in the proof |
| --- | --- |
| P.M98521 (replay pending) | [An entire initial column](WorkedExamples/PrimeLifts.lean) is needed because the step from column k to column k + 1 uses two adjacent rows. The diagonal then supplies the approximations for the initial radius. The weighted estimates give a separate doubling step. |

The example uses the same 59 imports as the renamed source module. The check
elaborates the example before introducing the edition theorem, compares their
types by definitional equality and audits the example’s axioms. Its record
includes the build fingerprint of the entire renamed dependency tree.

To repeat the check after building the renamed imports, run
`python3 scripts/verification.py abc-prime-lifts ARCHIVE_DIR --record`.

The [older integration example](Integration/Lifts.lean) still illustrates how
to supply the half-scale estimate from the standalone library.

## A twist by the last digit

The shift is finitely generated. The specialized cancellation law in
[BlockMetric](RationalAbc/LocalEstimate/BlockMetric.lean) packages the coordinate
complement and its finiteness assumptions. The proof still has to split the
shift along that complement, once for each of the two coordinates. For the
join and meet it only needs the inclusion from level m to level m + 1.

The `abc-block-shift` replay compares all ten declarations in archive P.M06831, including the shift submodule definition. The [single-block pairing laws](RationalAbc/LocalEstimate/BlockMetric.lean#L71) are the eight assumptions at archive P.M30832:62–70. The replay shares these laws with the reading. For divisibility it uses the natural representative modulo p^(m+1). The cancellation proof checks the original splitting equality for each coordinate of the identity basis. The supporting lemma proves the finite case directly from the pairing formulas. The replay also compares each of the eight block-law fields in both directions.

| Source | What to look for in the proof |
| --- | --- |
| P.M06831 | [Twist the first line by the last digit](RationalAbc/LocalEstimate/BlockShift.lean#L76) — The original and twisted lines have the same join and meet as the original line and the shift submodule. Modularity turns those identities into an equality of filtration sums. |

## The law and exponential bound from sampled blocks

In P.M30832 the first argument of `hyp` changes the basis. The argument 1 in
`hyp 1 l` is the identity map (P.M60767). Its hyperplane is the
[span of all standard basis vectors except l](RationalAbc/LocalEstimate/BlockPairings.lean#L40),
exactly the submodule used for cancellation here.

The `abc-sampled-blocks` replay compares the 31 declarations of archive P.M16955, including the private steps and six definitions. It substitutes [SampledBlocks](RationalAbc/LocalEstimate/GaussianSample.lean#L29) for the imported record at P.M73559:30–34 in both versions. This is a projection of dependencies, without a proof of equivalence to the full archived record. The needed hypotheses are embedded block images with the uniform tuple and linear laws, their pairing laws, κ > 0, centered Gaussianity for all nonnegative weights on this tuple, and the length-preserving transport at P.M73559:317–318. The [signed lattice](RationalAbc/LocalEstimate/GaussianSample.lean#L41) is constructed from those pairings.

The alternative proofs of P.M16955:21–48 and 105–124 use the preceding image, incidence and shift lemmas. The second coordinate uses the explicit positive-half equality instead of unfolding the original pair. The variance and tail calculations use the original expressions on the projected data. [The grid adapter](RationalAbc/LocalEstimate/SampledGrid.lean#L23) still needs compatible block motions. The supporting input and adapter are outside the 31 comparisons.

| Source | What to look for in the proof |
| --- | --- |
| P.M16955 | [Condition the shifted step on observed coordinates](RationalAbc/LocalEstimate/SampledBlocks.lean#L203) — Adding the first coordinate to the shifted step turns the lower bound on the event into a threshold for a coupled Gaussian variable. The prediction leaves residual variance 2κj/(j + 1), bounded by 2κ. The estimate from archive P.M04207:65–77 then gives exp(−s²/(4κ)). |

## The perturbed line and the one-slot interface

The `abc-block-lines` replay compares all eight declarations of archive P.M61352, including the three definitions and both structure constructors. Its first five use [the block laws](RationalAbc/LocalEstimate/BlockMetric.lean#L71) from P.M30832:62–70 with the assignment exposed, omitting the extra action and geometric data of P.M30832:81–89. The line through e₀ + erase₀(v) meets the coordinate hyperplane only at zero. Their sum contains e₀ because erase₀(v) already belongs to the hyperplane. The helper proving this complement is shared by both proofs.

The [monomial and coefficient laws](RationalAbc/LocalEstimate/SlotPolynomial.lean#L27) use an explicit family of cut operators. The [approximation record](RationalAbc/LocalEstimate/SlotEstimates.lean#L119) supplies those cuts from a `SlotCalculus` and writes both action estimates as pairs of step inclusions using P.M94311:198–200. These comparisons concern the adapted interfaces. They do not supply an approximation at any scale.

| Source | What to look for in the proof |
| --- | --- |
| P.M61352 | [Perturb a basis vector while keeping its complementary hyperplane](RationalAbc/LocalEstimate/BlockLines.lean#L42) — Taking v = z e₁ gives the upper line at full level m + 1, while the lower half remains the hyperplane obtained by omitting e₀. |

## Coordinate supports in one block

The `abc-block-support` replay compares all 15 declarations of archive P.M28404. The frame in every occurrence of the hyperplane is the identity. The equality of this specialization to the span of the other basis vectors follows from P.M60767:20–21. The [coordinate complement](RationalAbc/LocalEstimate/BlockSupport.lean#L49) applies over the residue ring because the chosen vector already has coordinate one.

| Source | What to look for in the proof |
| --- | --- |
| P.M28404 | [Split a graded submodule at one integer level](RationalAbc/LocalEstimate/BlockSupport.lean#L91) — Given a decomposition across all levels of a finitely supported integer weight, each other level lies in the complementary coordinate support. The level zero may be infinite, so only nonzero indicator functions enter the weighted sum. |

## Length-preserving actions on filtrations

The `abc-valued-actions` replay compares every declaration in archive P.M75375 and P.M55099 on the shared valued space, including the constructor of the action record. For P.M55099 the replay also extracts the intermediate projector lemma `v420153` from P.M09775:19–21. The reading inlines its two calls. The [general lattice theorem](RationalAbc/LocalEstimate/FiltrationIdentities.lean#L66) of P.M17602:36 gives complementarity and the [projector lemma](RationalAbc/LocalEstimate/GeometryLattices.lean#L1154) of P.M19394:87 realizes that pair by an idempotent. Recovering complementarity from its two images uses those earlier results.

| Source | What to look for in the proof |
| --- | --- |
| P.M75375 | [Transport a group action to filtrations](RationalAbc/LocalEstimate/ValuedActions.lean#L46) — The homomorphism acts at each threshold. Length preservation at arity Unit gives the isometry. The stronger action record includes length preservation at every finite arity. |
| P.M55099 | [The two steps at an atom-free threshold](RationalAbc/LocalEstimate/ValuedActions.lean#L71) — For opposite filtrations, a vanishing singleton mass at a gives complementary subspaces at a and −a. These are the images of the same idempotent and its complement. |

## Cancellation in finite powers

The `abc-power-filtrations` replay compares all ten theorem types in archive P.M04798. The same projector on the underlying space can act on every coordinate. [Projectors for the opposite cuts](RationalAbc/LocalEstimate/PowerFiltrations.lean#L62) are chosen at thresholds where the original distribution has no atom. For a nonempty finite power, the thresholds are unchanged because the measure is multiplied by a positive cardinality. In the empty power there is only one subspace.

| Source | What to look for in the proof |
| --- | --- |
| P.M04798 | [Keep cancellation through matrix operations](RationalAbc/LocalEstimate/PowerFiltrations.lean#L91) — An invariant subspace still splits along the opposite steps after a matrix image or preimage. Closure under infimum and supremum then gives cancellation for every subspace generated by the specified family. |

## Minimal Weierstrass equations over the rationals

The [project 10 comparison](data/szpiro-rationals.tsv) covers eleven complete
modules and excerpts from the supporting files. It compares 109 declaration
types and 50 definition values. The remaining row checks the Kodaira type
and the order and signatures of all eight constructors.

[The published rational abc proof](SzpiroRationals/README.md#use-the-published-abc-proof)
supplies the estimate with the weighted radical. The [conductor comparison](SzpiroRationals/README.md#the-conductor-comparison)
uses three local hypotheses. Their proofs by Tate’s algorithm and the
identification with the conductor in the published statement are separate steps.
The [Tamagawa product estimate](SzpiroRationals/TamagawaBound.lean#L74) also
assumes that the product is bounded by the divisor count of the absolute
discriminant. The divisor count estimate itself is unconditional.

| Source | What to look for in the proof |
| --- | --- |
| project-10/P.M86726 | [Signed inputs](SzpiroRationals/GcdScaledAbc.lean#L22-L69). For three nonzero integers with one equal to the sum of the other two, two absolute values add to the third. Divide out the gcd to use natural abc, then restore the common factor on the maximum. |
| project-10/P.M72165 | [The primitive pair](SzpiroRationals/PrimitivePairs.lean#L217-L302). The gcd and the radical of the normalized triple together divide the product of the weighted radical and $\lvert xy\rvert$. If $M$ bounds $\lvert x\rvert^3$ and $y^2$, then $\lvert xy\rvert^6 ≤ M^5$. Absorbing this factor requires $ε < 1/5$. The two zero cases have separate divisibility proofs. |
| project-10/P.M15763 | [Minimality](SzpiroRationals/MinimalScale.lean#L56-L76). If the fourth and sixth powers of a positive integer $u$ divide the respective invariants, a rational change of variables gives an integral short model with discriminant scaled by $(6/u)^{12}$. Minimality and nonzero discriminant force $u ≤ 6$. |
| project-10/P.M63382 | [The maximal scale](SzpiroRationals/InvariantBound.lean#L75-L135). A prime dividing the reduced pair to orders at least four and six would enlarge the chosen scale. This proves primitivity. The identity $c₄^3-c₆^2=1728Δ$ then lets the same bound control all three invariants. |
| project-10/P.M15595 | [Local exponents](SzpiroRationals/ExponentBounds.lean#L72). A change with unit 1 fixes both invariants. For type I the exact valuation distinguishes good from multiplicative reduction. For other types the assumed additive bound and Ogg formula put the exponent between 2 and 2 plus the valuation of 1728. The proof assumes the local normal form, the additive bound and the Ogg formula. |
| project-10/P.M93117 | [The global product](SzpiroRationals/ConductorComparison.lean#L102). The exponent vanishes off the prime divisors of the discriminant, so the conductor is a finite product. Each local weight is at most the exponent, and any excess divides the corresponding prime power in 1728. This gives both divisibilities for a globally minimal model with nonzero discriminant. |
| project-10/P.M47223 | [Counting divisors](SzpiroRationals/DivisorCount.lean#L66-L135). A prime power $p^e$ contributes $e+1$ divisors. For $p \ge 2^k$, this is at most $p^{e/k}$. Each smaller prime costs at most one extra factor $2k$. There are at most $2^k$ such primes, giving the bound $(2k)^{2^k} n^{1/k}$ for $k \ge 1$. |
| project-10/P.M45237 | [Integrating the reciprocal norm of a cubic](SzpiroRationals/CubicIntegrability.lean#L128-L174). For $Δ\ne0$ the cubic has three distinct roots. On a bounded disk, partial fractions reduce the singularities to translates of $1/\vert z\vert $, which is locally integrable in two real dimensions. Outside the disk, decay of order $\vert z\vert ^{-3}$ gives an integrable tail. |
| project-10/P.M21472 | [A lower bound from a disk around the shifted origin](SzpiroRationals/CurveAreaLowerBound.lean#L78-L124). Put $R=\max(\vert c_4\vert ^3,\vert c_6\vert ^2)^{1/6}$. On the disk of radius $R$ about $-b_2/12$, the cubic has norm at most $5R^3$ and vanishes only on a null set. Integrating the reciprocal norm gives a curve area of at least $2\pi/(5R)\ge 1/R$. |
| project-10/P.M16585 | [Turning the area bound into a height estimate](SzpiroRationals/FaltingsHeightIntBound.lean#L66-L104). For a nonsingular integral model, multiplying the log of the area by $-1/2$ reverses the inequality. The resulting height is at most $\frac{1}{12}\log\max(\vert c_4\vert ^3,c_6^2)$. The explicit bound then uses the invariant estimate for a globally minimal model with $0<\varepsilon<1/5$. |
| project-10/P.M75345 | [Three simultaneous conductor bounds](SzpiroRationals/ThreeConductorBounds.lean#L46-L81). Given the weighted radical comparison, the Tamagawa divisor bound and integer abc at the chosen parameters, the same conductor controls the invariants, the integral height and the Tamagawa product of each nonsingular globally minimal integral model. The five auxiliary lemmas are checked alongside the final theorem. |

## Operator rank on the valued space

The `abc-rank-operators` replay compares all 17 declaration types and both definitions of archive P.M09775, including the private rank seminorm. The [rank bounds and summation argument](RationalAbc/LocalEstimate/SpectralRank.lean#L26) use an arbitrary commutative ring as in the source. The [graph argument](RationalAbc/LocalEstimate/TraceLimits.lean#L217) gives completeness for the rank seminorm. The [cell projectors](RationalAbc/LocalEstimate/TraceModel.lean#L118) are shared with the trace proof. The [projector for opposite steps](RationalAbc/LocalEstimate/RankOperators.lean#L32) gives the intermediate lemma used by P.M55099. It uses the previously proved complement criterion on a general lattice.

| Source | What to look for in the proof |
| --- | --- |
| P.M09775 | [Estimate the distance between two operator images](RationalAbc/LocalEstimate/RankOperators.lean#L45) — In each direction the relative length is bounded by the number of coordinates times the rank of the operator difference. Negating the difference preserves rank, giving the factor two. |

## Step errors and unit actions

The `abc-step-errors` replay covers all 54 declarations of archive P.M94311, including the anonymous action instance. It reuses the [value-preserving automorphisms](RationalAbc/LocalEstimate/SpectralTransport.lean#L74), the [one-sided estimates](RationalAbc/LocalEstimate/SlotEstimates.lean#L64) and the [transport of these estimates](RationalAbc/LocalEstimate/SlotTransport.lean#L44). The transport at P.M94311:155–157 is one-sided. The [two-sided result](RationalAbc/LocalEstimate/SlotTransport.lean#L54) applies it to a unit and its inverse. These two bounds together define [MovesSteps](RationalAbc/LocalEstimate/SlotEstimates.lean#L91), as in P.M94311:198–200. For a finite partition, [one constant works on all parts](RationalAbc/LocalEstimate/StepErrors.lean#L99) after a common starting resolution. No estimate specific to a chosen Witt action is assumed or supplied here.

| Source | What to look for in the proof |
| --- | --- |
| P.M94311 | [Move a filtration by a unit](RationalAbc/LocalEstimate/StepErrors.lean#L167) — In the forward direction the operator sends the step at a into the target step at a − c. The reverse direction says the same for the inverse operator with the filtrations exchanged. This is the definition of MovesSteps. |

## From indicators to functions with countable image

The `abc-fiber-induction` replay compares the constructor, the proposition and all theorems of archive P.M11033, using the countable-image condition and cell evaluation from SpectralEvaluation. For the final convergence theorem the point after which the functions agree may vary with the input.

| Source | What to look for in the proof |
| --- | --- |
| P.M11033 | [Generate from half-lines](RationalAbc/LocalEstimate/FiberInduction.lean#L102) — Indicators of rays [a, ∞) for a dense set of endpoints give all measurable indicators by complements and countable unions. Finite truncations of the image then give the result for arbitrary functions with countable image and measurable fibers. |

## Integer resolutions from complementary cuts

The `abc-resolution-filtrations` replay compares the 99 declarations of archive P.M41338 and the constructor of the [integer resolution record](RationalAbc/LocalEstimate/IntegerResolution.lean#L26). The archive uses operator images and stability on a valued space. We preserve those signatures as specializations of the existing submodule definitions. The replay compares 94 declaration types, seven values and the constructor in the first pass. It checks five more definitions by type and value on the shared `IntegerResolution` record. These are the diagonal operator, `projectOnto`, the reflected resolution and the two filtrations. This lets Lean compare the definitions even when the two elaborations generate different auxiliary proof names. The reading proves existence by rank limits of partial sums, while the original uses summability in rank. It also proves row uniqueness and stability by the [projection test](RationalAbc/LocalEstimate/IntegerResolution.lean#L51). The [unit length identity](RationalAbc/LocalEstimate/GridInputs.lean#L25) applies the length inequality in both directions. The source at lines 18–21 uses the induced length-preserving homomorphism.

At a half-integer, the two conventions for the upper and lower steps may put the same label on both sides. The [opposition proof](RationalAbc/LocalEstimate/ResolutionFiltrations.lean#L276) works on the dense set of other thresholds. For a resolution supported on [−n,n), multiplying the upper filtration by 2m puts its jumps at integers of absolute value at most 2mn. The zero multiplier case expands the zero-filtration argument of P.M19127:91–92.

| Source | What to look for in the proof |
| --- | --- |
| P.M41338 | [Build integer columns from an opposite pair](RationalAbc/LocalEstimate/ResolutionFiltrations.lean#L398) — At each mesh point take the upper step and the strict opposite step as complementary cuts. Their projectors have nested images. Differences of neighboring projectors give the resolution. The ordinary opposite step agrees with the strict cut only under the stated zero-mass hypothesis in this theorem. |

## Changing complementary upper spaces

The `abc-resolution-changes` replay compares all 21 theorem types in archive P.M92882. Seven are shared with the [integer resolution file](RationalAbc/LocalEstimate/IntegerResolution.lean#L89), including the finite middle sum proved there by testing projections. The archive obtains that identity from convergence of the remainder in rank. The two resolutions share their lower cuts. On each diagonal block, passing to the other projection and then back is the identity.

| Source | What to look for in the proof |
| --- | --- |
| P.M92882 | [Replace all upper cuts while keeping the lower cuts](RationalAbc/LocalEstimate/ResolutionChanges.lean#L59) — For an antitone chain complementary to the given lower cuts, modularity fixes the upper lengths. This supplies the summability and extreme-cut conditions for a new integer resolution. |

## The block diagonal of a filtration-preserving operator

The `abc-block-diagonal` replay uses the existing resolution, its upper steps and the shared endomorphism algebra. For `Stab` it uses the predicate `Stabilizes` on the underlying submodule model. The three new definitions are compared by value as well as by type.

| Source | What to look for in the proof |
| --- | --- |
| P.M62154 | [Bound rank after taking the diagonal blocks](RationalAbc/LocalEstimate/BlockDiagonal.lean#L209) — Assume the operator stabilizes every upper step. Its block diagonal maps the associated graded subspace into the associated graded of the image. A telescoping sum shows that passing to the associated graded preserves length. For a unit the equality on subspaces requires stability for the inverse too. |

## Dyadic diagonal and graded limits

The `abc-dyadic-limits` replay compares every declaration in archive P.M89363 on the shared opposite pair, including private estimates. It uses the base-two resolutions from SpectralEvaluation and the stability predicate specialized to valued spaces from ResolutionFiltrations. The diagonal limit requires upper-step stability of the source operator. The product proof expands both differences and uses additive cancellation. The filtration approximation laws from archive P.M77897 enter through BlockDiagonal, ResolutionFiltrations and PairLimit. A graded limit compares individual thresholds in lattice distance.

| Source | What to look for in the proof |
| --- | --- |
| P.M89363 | [Pass spectral evaluation through the limit](RationalAbc/LocalEstimate/DyadicLimits.lean#L193) — The source pair must cancel on the base upper steps and both its filtrations must have graded limits. First handle rays away from target atoms. The image and complementary image bounds give the operator rank estimate. Fiber induction extends this to functions with countable image and measurable fibers. Both evaluations vanish outside this class. |

## The Witt symbol modulo powers of the defect ideal

The `abc-witt-symbols` replay compares all of archive P.M72738, including private lemmas. The multiplication in `SymbolRing A` comes from the multiplicative monoid of A. No relation [s+t] = [s] + [t] is imposed until taking a quotient. For a perfect ring of characteristic p, the inverse image of (pⁿ) under Teichmüller evaluation is precisely the n-th power of the ideal of these relations. Over a function ring with values in an infinite field, each element of a positive ideal power lies in the additive span of defect products in which each sum s+t is nowhere zero.

| Source | What to look for in the proof |
| --- | --- |
| P.M72738 | [Additivity modulo an ideal power](RationalAbc/LocalEstimate/WittSymbols.lean#L277) — For odd p and 2h ≡ 1 mod pⁿ, the finite signed symbol evaluates to the (n−1)-fold Witt Frobenius modulo pⁿ. The coefficient formula checks all j < n. Additivity and the integer-cast formula descend through the ideal criterion. The case n = 0 uses the whole ring as the zeroth ideal power. |

## Frames and cancellation on an indicator

The [nine theorem pairs](data/abc-frame-operators.tsv) cover P.M59765.
The replay uses the original two shears, their three-factor product,
the ratio and the frame matrices. The common filtration action is
`actOnFiltration`, and the original stepwise stability condition is
definitionally equal to the one in the reading. The test also looks
up the private `first_column` in WeightAction. No infinite-field
assumption is used for these nine statements.

| Source | What to look for in the proof |
| --- | --- |
| P.M59765 | [Finite and infinite frames](RationalAbc/LocalEstimate/FrameOperators.lean#L28-L38) place the target point in the first column. Three shears produce the matrix interchanging the coordinate lines. |
| P.M59765 lines 22–42 | [The inverse target frame](RationalAbc/LocalEstimate/WeightAction.lean#L127-L135) clears the lower left entry. For [two distinct points](RationalAbc/LocalEstimate/FrameOpposition.lean#L30-L46) choose both columns at once. For finite points a and b, scaling the second column by the inverse of b − a gives determinant one. |
| P.M59765 lines 44–60 | [Transport by a unit](RationalAbc/LocalEstimate/FrameOperators.lean#L41-L73) fixes zero, and fixes the indicator of a stable subspace. Preservation of the cone sum gives opposition. Pairing the two moved directions with the fixed indicator preserves cancellation. |

## Substitution and multiplication of homogeneous jets

The [29 declaration pairs](data/abc-homogeneous-jets.tsv) cover
P.M85138 and P.M51964. The replay also compares four imported
matrices at P.M75980 lines 28–32 and the selection matrix at
P.M64373 line 79. All five supporting definitions are checked on
commutative rings. Only the last determinant lemma of P.M85138
requires a field. Neither of the two modules assumes an infinite
field.

| Source | What to look for in the proof |
| --- | --- |
| P.M85138 | [Coefficient columns](RationalAbc/LocalEstimate/HomogeneousJets.lean#L31-L80) retain the first e coefficients. Reconstruction needs a strict bound on degree, so a column of length zero represents only the zero polynomial. |
| P.M85138 lines 63–102 | [Homogeneous evaluation](RationalAbc/LocalEstimate/HomogeneousJets.lean#L84-L123) fixes the degree before evaluation. For e positive, the affine monomial of index i acquires a second coordinate to the power e − 1 − i. At infinity this retains precisely the top coefficient. |
| P.M85138 lines 104–130 | [Composition reverses order](RationalAbc/LocalEstimate/HomogeneousJets.lean#L128-L157) because the matrices act by substitution. The proof applies the preceding evaluation identity over the polynomial ring, with two linear forms in place of the query coordinates. |
| P.M51964 | [Convolution](RationalAbc/LocalEstimate/JetConvolution.lean#L25-L51) selects coefficient pairs with a prescribed sum of indices. The multiplication identity requires both intermediate degree bounds. [Changing coordinates or evaluating](RationalAbc/LocalEstimate/JetConvolution.lean#L56-L70) commutes with this product when the prescribed degrees are added. |

## Boxes in a finite change of basis

The `abc-frame-boxes` replay compares P.M91774 in two namespaces on the same block module. It checks the box by type and value. [Frame coordinates](RationalAbc/LocalEstimate/FrameCoordinates.lean) uses selected declarations from P.M07926:19,22–25,56–57,62–68,157–168, P.M60767:21 and P.M30832:28–32. It combines the identical private and public reduction formulas into one lemma. These prerequisites are outside the whole-file count.

| Source | What to look for in the proof |
| --- | --- |
| P.M91774 | [Read spans as divisibility conditions](RationalAbc/LocalEstimate/FrameBoxes.lean#L120) — In a fixed frame set the exponent to zero on the chosen indices and to m+1 elsewhere. Join takes coordinatewise minima and meet takes maxima. Complementary sets of indices therefore give complementary submodules. The same box calculation handles finite prefixes and tails. |

## Splitting a block into a prefix and a tail

The `abc-frame-splitting` replay compares all of P.M00706, including private lemmas, on the same frame, levels and relative index. The two new definitions are checked by value too. [Frame conditions](RationalAbc/LocalEstimate/FrameConditions.lean) supplies P.M30832:34–40. [Primitive frames](RationalAbc/LocalEstimate/PrimitiveFrame.lean) includes P.M07926:220 and proves the single-vector case of P.M07926:275–278 by modifying one column at a unit coordinate and swapping indices. This suffices for P.M00706:169–172. The general independent-family extension is outside this comparison. Neither prerequisite file counts as a complete source module.

| Source | What to look for in the proof |
| --- | --- |
| P.M00706 | [Compute the index of a framed prefix](RationalAbc/LocalEstimate/FrameSplitting.lean#L324) — A cyclic level i on a frame vector has order p^i for 0 ≤ i ≤ m+1. Complementary prefix and tail give a disjoint splitting at the last coordinate. Modularity of logIndex N ⊥ for finitely generated N makes these logarithms add, giving the sum of the levels. |

## Projecting a word to distinct coordinates

The `abc-word-projections` replay places P.M22993 and its teaching copy on the [same frame system](RationalAbc/LocalEstimate/FrameSystem.lean). This uses the action, equivariance and block laws of P.M30832:62–70,81–85. The teaching record omits unused fields at lines 72–79,86–88. A second check restores the record from P.M30832:44–89 and applies all eight system-dependent theorems plus the definition of the projection pair to its image. The check is uniform in the target and implementation of interpolation (P.M81457:16–18) and the evaluated operator (P.M67832:41–43) at the fixed prime. These operators occur only in the unused compatibility clauses. The check establishes no analytic properties of either operation. For the transport at P.M22993:168–169 both copies use P.M92575:162,242–252. The comparison of line distributions at lines 183–192 uses the distribution of the standard first coordinate twice as in P.M92575:66–74. The support file derives the split cancellation from P.M12741:17–26 using [the two index identities](RationalAbc/LocalEstimate/FrameSplitting.lean). It does not prove the additional geometric data of P.M30832 or the permutation estimate of P.M99968.

| Source | What to look for in the proof |
| --- | --- |
| P.M22993 | [Assign fresh basis indices to the letters](RationalAbc/LocalEstimate/WordProjections.lean#L112) — Choose positive, distinct coordinates beyond the joint support of the word. A projection sends each corresponding basis vector to the assigned vector with coordinate zero erased. The finitely generated kernel and image containing a tail give an opposite pair along which both the original line and the torus have the required dyadic limits. |

## Finite changes of basis

The `abc-frame-changes` replay compares P.M05139 on the finite basis-change group from P.M07926:149–168. It checks the coordinate-span abbreviation and the rank-one map by value. The common-coordinate result assumes a field.

| Source | What to look for in the proof |
| --- | --- |
| P.M05139 | [Put two subspaces into one frame](RationalAbc/LocalEstimate/FrameChanges.lean#L176) — Extend a basis of the intersection twice. Disjointness after removing the shared part makes the union independent. Its extension to a full basis defines a single frame with both subspaces coordinate spans. |

## One cover of a framed prefix

The `abc-frame-covers` replay compares all of P.M76041 and checks the generator by value on the same frame and prefix submodule. The cover arguments use the nilpotence of p in ℤ/(p^(m+1)).

| Source | What to look for in the proof |
| --- | --- |
| P.M76041 | [Reduce the pivot level by one](RationalAbc/LocalEstimate/FrameCovers.lean#L127) — With all levels at most m + 1, pick a pivot of least level among generators missing from the lower submodule. A change supported below d moves only the other missing generators into it. The remaining missing generator contributes exactly one level. |

## Diagonalizing admissible block submodules

The `abc-frame-diagonalization` replay checks P.M59303 on the common admissibility predicate and finite frames. Its chain argument uses the complete P.M76041 cover step.

| Source | What to look for in the proof |
| --- | --- |
| P.M59303 | [Find a frame for any admissible submodule](RationalAbc/LocalEstimate/FrameDiagonalization.lean#L52) — A finitely generated submodule is supported below some d. Diagonalize it by descending through covers. If instead it contains a tail, diagonalize its intersection with the first d coordinates and put the tail back. |

| P.M68437 | [Shearing a product box](RationalAbc/LocalEstimate/BoxShear.lean#L82). Condition on the rows other than α. A shift independent of α then changes just one uniform integer law. The translation bound gives an added variation of at most $2N/\exp(z_α)$ when the shift has magnitude at most $N$ on the ideal box. A shear by χ times row γ takes $N=\lvert χ\rvert\exp(z_γ)$ for γ distinct from α. |

## Binomial operators on the third flag

The [24 declaration pairs](data/abc-binomial-flags.tsv) use the
reading edition’s integer resolution and subspace operations. The
replay also compares the binomial weight function from P.M33961
line 40. In P.M16939 both predicate records are reconstructed from
the archive and proved equivalent to the reading predicates, field
by field, before the theorem comparisons on shared predicates.

| Source | What to look for in the proof |
| --- | --- |
| P.M16939 | [Vandermonde’s identity](RationalAbc/LocalEstimate/BinomialShears.lean#L43-L97) computes a block of the binomial operator. Pulling back by the inverse triangular change leaves only row $b-n$ in column $b$. The resulting composition law makes the [rescaled blocks additive](RationalAbc/LocalEstimate/BinomialShears.lean#L100-L144) in the sense of a representation. The [last theorem](RationalAbc/LocalEstimate/BinomialShears.lean#L156) assumes the binomial shift and complementary cuts. The two predicate records use explicit implications in both directions. |
| P.M54098 | [Adding and composing shifts](RationalAbc/LocalEstimate/BinomialShifts.lean#L23-L47) preserves the appropriate degree bounds. [Pascal’s rule and the inverse series](RationalAbc/LocalEstimate/BinomialShifts.lean#L58-L97) give the diagonals with arguments $-i$ and $i+1$ from those with argument $-i-1$. The inverse-series proof uses induction and addition of degrees, so it needs no division in the field. |

## Regularity on every frame

The `abc-frame-regularity` replay compares ten P.M12741 theorems, using [the disjoint sum](RationalAbc/LocalEstimate/BlockMetric.lean#L86). It keeps all P.M30832:62–79 fields in [the frame laws](RationalAbc/LocalEstimate/FrameProperties.lean), uniformly in the target and the two interpolation operators. The proof uses the normality field, and does not require or prove the analytic properties of P.M81457:16–18 and P.M67832:41–43.

| Source | What to look for in the proof |
| --- | --- |
| P.M12741 | [Apply normality in a suitable frame](RationalAbc/LocalEstimate/BlockFrameRegularity.lean#L80) — First deduce cancellation for a pair of complementary submodules using the two cases of the index calculation. Each admissible submodule is diagonal in a frame, so its assigned filtration is centered Gaussian. The no-atom conclusion requires a nonzero filtration. |

## The presentation by elementary shears

The [40 indexed declarations](data/abc-shear-presentation.tsv)
cover P.M01480. The replay also checks the twelve entry formulas
marked `@[simp]` at lines 32–43. It compares all seven definition
bodies, including the piecewise map and the subgroup of multipliers.

| Source | What to look for in the proof |
| --- | --- |
| P.M01480 | The [pivot argument](RationalAbc/LocalEstimate/LocalShears.lean#L74-L107) generates the group over a local ring. Over a field the [two Bruhat cells](RationalAbc/LocalEstimate/ShearPresentation.lean#L94-L108) give candidate values on every matrix. The [multipliers](RationalAbc/LocalEstimate/ShearPresentation.lean#L279-L322) form a subgroup. It contains all upper shears and the Weyl word at one, hence all lower shears. This proves multiplicativity. The replay checks both implications for the five-field relation predicate before using the shared predicate for the private helpers. |

## Prime-power periods

The `abc-binomial-period` replay compares four theorems of P.M49038 in the same arbitrary field of characteristic p, with p prime.

| Source | What to look for in the proof |
| --- | --- |
| P.M49038 | [Discard the lowest base-p digits](RationalAbc/LocalEstimate/BinomialPeriod.lean#L53) — Move a possibly negative upper index into the naturals by a period divisible by p^(j+i). After division by p^j the shift remains a period for the index i. |

## A finite window of weights

The [15 declaration pairs](data/abc-weight-window.tsv) cover P.M39429.
The replay also compares the underlying submodule and its two
membership lemmas at P.M39329 lines 14–16. The integer resolution,
operators and subspace lengths are shared with the reading edition.

| Source | What to look for in the proof |
| --- | --- |
| P.M39429 | [The window complement](RationalAbc/LocalEstimate/WeightWindow.lean#L57-L76) lies in the two tails. [Inside the window](RationalAbc/LocalEstimate/WeightWindow.lean#L79-L112), each weight projection of a summand vanishes, lands in the boundary, or has exactly the required scalar. The error bound charges the two tails and the finite sum of the lengths of the boundary slices. |

## Coefficient columns at one

The [23 declaration pairs](data/abc-window-columns.tsv) cover P.M39329,
including the slot subspace and its two helper lemmas also used in
the window comparison. The coordinate product space and membership
test are shared with the reading edition of the jet argument.

| Source | What to look for in the proof |
| --- | --- |
| P.M39329 | [Tail sums](RationalAbc/LocalEstimate/WindowCoefficients.lean#L46-L88) shift the Taylor coefficients at one and determine a polynomial together with its total sum. When that sum vanishes, writing a tail as minus the corresponding prefix [preserves both flags](RationalAbc/LocalEstimate/WindowCoefficients.lean#L122-L142). [Additivity of length](RationalAbc/LocalEstimate/WindowCoefficients.lean#L144-L165) then bounds a column by evaluations on successively shorter columns. |

## Extending spectral tests

The `abc-indicator-span` replay compares all declarations of P.M98863 on the cell operators of [SpectralEvaluation](RationalAbc/LocalEstimate/SpectralEvaluation.lean#L119).

| Source | What to look for in the proof |
| --- | --- |
| P.M98863 | [Extend the step bound to measurable compositions](RationalAbc/LocalEstimate/IndicatorSpan.lean#L78) — Closure under multiplication gives a ring of indicator sets, and the span preserves the same step bound. The generating-ring theorem applies to measurable pullbacks of individual fibers. |

## Periodic step tests

The `abc-periodic-steps` replay compares all declarations of P.M95957. It uses [chooseWeight](RationalAbc/LocalEstimate/BinomialShears.lean#L29) for the binomial function of P.M33961:40.

| Source | What to look for in the proof |
| --- | --- |
| P.M95957 | [Recover the remainder from periodic grid tests](RationalAbc/LocalEstimate/PeriodicSteps.lean#L106) — Taking residues of the refined floor index gives the floor index of the real remainder. Divide by the grid scale and let the precision tend to infinity. |

## Periodic bounds on opposite pairs

The `abc-periodic-bounds` replay compares all of P.M44548 using [the cell calculus](RationalAbc/LocalEstimate/SpectralEvaluation.lean) and [step errors](RationalAbc/LocalEstimate/StepErrors.lean). The binomial criterion assumes the bounds for every pair of natural indices j and i. The final uniform estimates retain the eventual quantifier in D.

| Source | What to look for in the proof |
| --- | --- |
| P.M44548 | [Reduce periodic spectral tests to binomial estimates](RationalAbc/LocalEstimate/PeriodicBounds.lean#L156) — At each finer grid use the finite binomial expansion, then extend to measurable functions of the remainder. The estimate is independent of the finer precision. |

## Spectral pairs of integer weights

The `abc-weighted-frames` replay compares all declarations of P.M92575. [WeightedFrame](RationalAbc/LocalEstimate/WeightedFrame.lean) retains the P.M30832:81–89 frame data including the extension property and takes [FrameLaws](RationalAbc/LocalEstimate/FrameProperties.lean) with arbitrary interpolation operations. The proof does not construct these data. It also checks both round trips of the five frame fields with the common FrameLaws. Eight reused declarations are the vector span from [FrameSystem](RationalAbc/LocalEstimate/FrameSystem.lean) and the shear calculus from [FrameShears](RationalAbc/LocalEstimate/FrameShears.lean).

| Source | What to look for in the proof |
| --- | --- |
| P.M92575 | [Transport the pair determined by an integer weight](RationalAbc/LocalEstimate/WeightPairs.lean#L232) — A frame carrying the weight spaces to those of a second grading carries both filtrations to those of the second pair. First prove this for single nonzero levels, then add them with their integer coefficients. |

## Projection along a coordinate line

The `abc-weight-projection` replay compares the eleven theorems of P.M83263. The first two hold in any bounded modular lattice. The remaining results use the finite-support vector model over ℤ/p^(m+1)ℤ.

| Source | What to look for in the proof |
| --- | --- |
| P.M83263 | [Delete one coordinate by projection](RationalAbc/LocalEstimate/WeightProjection.lean#L66) — The image of B under coordinate deletion equals the join of B with the coordinate line intersected with the complementary hyperplane. Every submodule of that line is given by a level span. |

## Changes of weighted coordinates

The `abc-weight-changes` replay compares all of P.M18057, using the finite initial changes from P.M05139 and the grading data of P.M92575. No primality assumption is needed for these linear identities.

| Source | What to look for in the proof |
| --- | --- |
| P.M18057 | [Preserve a grading by one shear](RationalAbc/LocalEstimate/WeightChanges.lean#L50) — On the pivot weight space both vector and correction have the same weight. On the other spaces the pivot coordinate vanishes, so the correction vanishes. |

## Removing a coordinate from a periodic estimate

The `abc-weight-restriction` comparison covers all of P.M24690 on the five-field frame model. It reuses [the constant-family definition and reindexing](RationalAbc/LocalEstimate/BasisTori.lean#L32). These declarations are independent of the normalized-line assumption in the same file. The extension at P.M30832:86–89 is essential for removing the summand in the operator estimate.

| Source | What to look for in the proof |
| --- | --- |
| P.M24690 | [Restrict regularity to a coordinate hyperplane](RationalAbc/LocalEstimate/WeightRestriction.lean#L178) — Replace B by a split submodule with the same join and meet with the relevant summand. First erase the weight on the distinguished axis and then use the model extension to remove the remaining level of that axis. |

## Two coordinate vectors and their plane

The `abc-two-coordinates` comparison uses all declarations of P.M75790. The weight-one description and coordinate reflection require distinct indices. Both span generators remain in the ambient plane at every level, even when one or both vanish.

| Source | What to look for in the proof |
| --- | --- |
| P.M75790 | [Scale the second coordinate of a two-level span](RationalAbc/LocalEstimate/TwoCoordinates.lean#L59) — The first generator changes slope. The second is multiplied by a unit and still generates the same submodule. |

## Copy two coordinates into a fresh plane

The `abc-axis-lift` replay checks P.M62710 with the original definitions of both scaledPlane and copyPair. The six inequalities in FourDistinct are compared through the independently elaborated constructor. Coordinate operations and the underlying frame type come from the shared frame modules. No analytic assumptions on a weighted frame enter here.

| Source | What to look for in the proof |
| --- | --- |
| P.M62710 | [Compute the intersection with the spare plane](RationalAbc/LocalEstimate/AxisLift.lean#L206) — The two coordinates remaining after erasure must vanish. Annihilation by p^i forces divisibility by p^(m+1−i), which gives the precise scale of the intersection. |

## Moving off a finite support

The `abc-weight-support` replay compares all of P.M73641, including the coordinate projection and the frame constructed from a square-zero map. The regularity predicate is the uniform bound for a constant family of assigned filtrations.

| Source | What to look for in the proof |
| --- | --- |
| P.M73641 | [Realize an image by a shear and a projection](RationalAbc/LocalEstimate/WeightSupport.lean#L150) — Extend the restriction of f to the supporting coordinates by zero outside them. If f moves these coordinates off the support, the extension squares to zero. Adding it to the identity produces the frame used to transport regularity. |

## Arbitrary integer grading functions

The `abc-regular-weights` replay compares all declarations of P.M36623. The support of w may be infinite. Every regular submodule here is finitely generated, and the quantifier over k in RegularWeight ranges only over finitely supported weights agreeing on that submodule’s coordinates.

| Source | What to look for in the proof |
| --- | --- |
| P.M36623 | [Map a regular submodule between weight functions](RationalAbc/LocalEstimate/RegularWeights.lean#L127) — A temporary block disjoint from the original support and the image support reduces a general weight-preserving map to two instances of the disjoint-support lemma. Even and odd temporary blocks give the sum argument. |

## Spectral commutation and shear exchange

The `abc-spectral-words` replay compares every declaration of P.M80329 on the full weighted frame. The assignment, action and word operations are projected to the shared frame system. The formula in [LetterLabels](RationalAbc/LocalEstimate/LetterLabels.lean#L23) identifies its torus pair with the corresponding weight pair. The interpolation operators remain arbitrary. No bound on a product of defects is assumed or concluded here.

| Source | What to look for in the proof |
| --- | --- |
| P.M80329 | [When a word commutes with the spectral operators](RationalAbc/LocalEstimate/SpectralWords.lean#L96) — The shear direction away from its pivot is supported in the pivot’s weight. Each letter therefore respects the spectral action. Multiplying the letters preserves this property. |

## Symmetric perturbations and small intervals

The [26 named declaration pairs](data/abc-noise-windows.tsv) cover
P.M96664 and P.M96492 using the common lattice and filtration operations.
The replay also asks Lean to infer both anonymous probability instances
for the symmetric law at P.M96664 line 21. They do not count as named
pairs. This comparison stops at the distribution of the noise.

| Source | What to look for in the proof |
| --- | --- |
| P.M96664 | [Center the indicator](RationalAbc/LocalEstimate/TwoPointNoise.lean#L39-L83) by subtracting 1/2. On a lattice of total mass one, a subspace of mass 1/2 gives equal probabilities on ±1/2. Two such subspaces with zero intersection attain the negative product of the norms. The [interval formula](RationalAbc/LocalEstimate/TwoPointNoise.lean#L112-L113) subtracts tail masses, retaining the left endpoint. |
| P.M96492 | [The shifts by ±c/2](RationalAbc/LocalEstimate/NoiseWindows.lean#L41-L49) partition a double-width half-open interval. Averaging therefore halves the mass bound. [Induction](RationalAbc/LocalEstimate/NoiseWindows.lean#L52-L71) shrinks the width from 2cₙ to 2cₙ₊₁ ≤ cₙ, and further convolutions preserve every earlier bound. |

## Weak limits and truncation errors

The [36 named pairs](data/abc-weak-moments.tsv) cover P.M52418,
P.M54542 and P.M37829. P.M52418 is replayed directly over Mathlib.
The remaining two files use the shared valued lattices and filtrations.

| Source | What to look for in the proof |
| --- | --- |
| P.M52418 | [Tightness](RationalAbc/LocalEstimate/WeakMoments.lean#L37-L64) follows from the second-moment bound on complements of balls. Passing to [quadratic tests](RationalAbc/LocalEstimate/WeakMoments.lean#L134-L173) needs the additional smallness of the integral of the squared excess. This controls the error of clipping a test above and below. |
| P.M54542 | [The layer-cake formula](RationalAbc/LocalEstimate/StepTails.lean#L24-L45) gives the required integrability on the positive half-line. The [filtration criterion](RationalAbc/LocalEstimate/StepTails.lean#L49-L74) also bounds the negative tail using the complement of the upper interval. |
| P.M37829 | [Uniform tails](RationalAbc/LocalEstimate/UniformTails.lean#L71-L105) mean each tolerance has a common truncation radius on an ultrafilter-large set. The [common cutoff](RationalAbc/LocalEstimate/UniformTails.lean#L106-L134) for a pair permits simultaneous truncation and the distance estimate for cone addition. |

## Joint laws of limiting filtrations

The [18 declaration pairs](data/abc-joint-limits.tsv) cover P.M20904.
The replay checks both implications for the limit predicate before
using the reading predicate in the existence, uniqueness and convergence
theorems. The two fields agree directly. No atomless hypothesis enters.

| Source | What to look for in the proof |
| --- | --- |
| P.M20904 | [Quadrant bounds](RationalAbc/LocalEstimate/JointLimits.lean#L96-L132) use the left limit of the pointwise classes. [A joint weak limit](RationalAbc/LocalEstimate/JointLimits.lean#L136-L168) exists thanks to the uniform truncation estimates. Pair a family with itself and push the joint measure forward by the minimum to get the correct step masses. [Uniqueness and quadratic tests](RationalAbc/LocalEstimate/JointLimits.lean#L172-L192) then use that the upper quadrants determine the joint measure. |

## Operations through filtration limits

The [24 declaration pairs](data/abc-limit-operations.tsv) cover
P.M96917. The replay uses the predicate compared in
[Joint laws of limiting filtrations](#joint-laws-of-limiting-filtrations).
Calls on the shared predicate use the corresponding local source lemmas.

| Source | What to look for in the proof |
| --- | --- |
| P.M96917 | [The quadratic tests](RationalAbc/LocalEstimate/LimitOperations.lean#L72-L96) give convergence of pairings, norms, distances and first moments. [The sum](RationalAbc/LocalEstimate/LimitOperations.lean#L128-L139) is identified from its norm and pairing, while [continuous level changes](RationalAbc/LocalEstimate/LimitOperations.lean#L141-L173) use a test of squared distance. [Value-preserving maps](RationalAbc/LocalEstimate/LimitOperations.lean#L175-L192) commute with the directed infimum. |

## A filtration in the ultraproduct

The [24 declaration pairs](data/abc-filtration-ultralimit.tsv) cover
P.M33755. Four of these declarations re-export the tail predicate and
its approximation and law lemmas. They are compared directly against
the definitions in [UniformTails](RationalAbc/LocalEstimate/UniformTails.lean).
The original predicate inside the replay retains its own name.

| Source | What to look for in the proof |
| --- | --- |
| P.M33755 | [Definition and agreement](RationalAbc/LocalEstimate/FiltrationUltralimit.lean#L34-L54) use the left limit of the classes for uniformly truncatable inputs and zero otherwise. [The algebraic identities](RationalAbc/LocalEstimate/FiltrationUltralimit.lean#L63-L90) pass through uniqueness of this limit. The final [existence statement](RationalAbc/LocalEstimate/FiltrationUltralimit.lean#L91-L99) extracts individual tail bounds from a common cutoff for each pair. |

## Completing a stacked system

The [15 declaration pairs](data/abc-system-ultraproduct.tsv) cover
P.M24591 and P.M19928 over the shared submodule and measured-system
operations. The extended cutoff comes from the lattice ultraproduct
construction. The strict quotient uses the existing completion results.

| Source | What to look for in the proof |
| --- | --- |
| P.M24591 | [A finite cutoff](RationalAbc/LocalEstimate/SystemUltraproduct.lean#L91-L108) takes the last available term, whereas the infinite cutoff uses completeness. The [coordinatewise choice](RationalAbc/LocalEstimate/SystemUltraproduct.lean#L110-L124) bounds every error eventually. [Rapid subsequences](RationalAbc/LocalEstimate/SystemUltraproduct.lean#L126-L158) then give completeness before passing to the strict quotient. |
| P.M19928 | [Powers commute with stacking](RationalAbc/LocalEstimate/SystemUltraproduct.lean#L163-L168) by interchanging the two universal quantifiers in the membership condition. |

## A compatible family of lattice ultraproducts

The [21 indexed declarations](data/abc-valued-ultraproduct.tsv) cover
P.M64110. The replay also compares the attributed class simplification
at line 93. It converts the ultraproduct record in both directions,
checking both round trips by reflexivity, before replaying the remaining
declarations with the common record.

| Source | What to look for in the proof |
| --- | --- |
| P.M64110 | [The strict quotient](RationalAbc/LocalEstimate/ValuedUltraproduct.lean#L29-L54) has finite mass by the eventual bound on total values. For a countably incomplete ultrafilter [the measured version](RationalAbc/LocalEstimate/ValuedUltraproduct.lean#L56-L73) works even when the factors need not be complete. The same homomorphism gives [all the lattice quotients](RationalAbc/LocalEstimate/ValuedUltraproduct.lean#L79-L118), preserving images, inverse images, block sums and powers. |

## Finite powers of a valued space

The [amplification table](data/abc-amplification.tsv) pairs the full
module. Both power definitions are compared. Later uses in the replay
refer to the corresponding shared definition to allow dot notation.

| Source | What to look for in the proof |
| --- | --- |
| P.M21928 | [Flattening the two indices](RationalAbc/LocalEstimate/Amplification.lean#L21-L60) makes a repeated matrix act component by component. [The homomorphism](RationalAbc/LocalEstimate/Amplification.lean#L107-L142) imposes the same constraint independently on each copy. [The order isomorphism](RationalAbc/LocalEstimate/Amplification.lean#L145-L176) transports the directed relative value, strictness and completeness. Scaling to compensate for the extra copies is a later step. |

## Length transport and comparisons at a threshold

The `abc-step-comparison` replay checks all ten theorem types from P.M18360 and P.M26886 on the shared matrix and filtration definitions. The latter comparison concerns real step values and therefore permits two different lattices. Stepwise equality of these values yields equality of the limiting distributions even when the filtrations themselves live in different spaces.

| Source | What to look for in the proof |
| --- | --- |
| P.M18360 | [Length under coordinate reindexing](RationalAbc/LocalEstimate/StepComparison.lean#L41) — Pull a subspace back along a selection matrix from an equivalence, then map it forward. The original subspace is recovered and the kernel vanishes. The general kernel criterion appears at [line 60](RationalAbc/LocalEstimate/StepComparison.lean#L60). |
| P.M26886 | [Passing step values through two limits](RationalAbc/LocalEstimate/StepComparison.lean#L85) — Split the threshold difference in half and pay a squared distance error for each half. Take the limit in both filtrations before moving the lower threshold up to the test level. [Scaling and translation](RationalAbc/LocalEstimate/StepComparison.lean#L110) also control changing inputs. |

## Reproduce the checks

Use the pinned Lean toolchain and Mathlib dependency. With parts 10 and 11
of the [Arithmetic archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html)
in one directory, run

python3 scripts/verification.py abc-block-shift ARCHIVE_DIR
python3 scripts/verification.py abc-block-support ARCHIVE_DIR
python3 scripts/verification.py abc-block-lines ARCHIVE_DIR
python3 scripts/verification.py abc-valued-actions ARCHIVE_DIR
python3 scripts/verification.py abc-sampled-blocks ARCHIVE_DIR
python3 scripts/verification.py abc-power-filtrations ARCHIVE_DIR
python3 scripts/verification.py abc-rank-operators ARCHIVE_DIR
python3 scripts/verification.py abc-step-errors ARCHIVE_DIR
python3 scripts/verification.py abc-fiber-induction ARCHIVE_DIR
python3 scripts/verification.py abc-resolution-filtrations ARCHIVE_DIR
python3 scripts/verification.py abc-resolution-changes ARCHIVE_DIR
python3 scripts/verification.py abc-block-diagonal ARCHIVE_DIR
python3 scripts/verification.py abc-dyadic-limits ARCHIVE_DIR
python3 scripts/verification.py abc-witt-symbols ARCHIVE_DIR
python3 scripts/verification.py abc-frame-operators ARCHIVE_DIR
python3 scripts/verification.py abc-homogeneous-jets ARCHIVE_DIR
python3 scripts/verification.py abc-frame-boxes ARCHIVE_DIR
python3 scripts/verification.py abc-frame-splitting ARCHIVE_DIR
python3 scripts/verification.py abc-word-projections ARCHIVE_DIR
python3 scripts/verification.py abc-frame-changes ARCHIVE_DIR
python3 scripts/verification.py abc-frame-covers ARCHIVE_DIR
python3 scripts/verification.py abc-frame-diagonalization ARCHIVE_DIR
python3 scripts/verification.py abc-frame-regularity ARCHIVE_DIR
python3 scripts/verification.py abc-binomial-flags ARCHIVE_DIR
python3 scripts/verification.py abc-shear-presentation ARCHIVE_DIR
python3 scripts/verification.py abc-box-shear ARCHIVE_DIR
python3 scripts/verification.py abc-binomial-period ARCHIVE_DIR
python3 scripts/verification.py abc-weight-window ARCHIVE_DIR
python3 scripts/verification.py abc-window-columns ARCHIVE_DIR
python3 scripts/verification.py abc-indicator-span ARCHIVE_DIR
python3 scripts/verification.py abc-weight-restriction ARCHIVE_DIR
python3 scripts/verification.py abc-axis-lift ARCHIVE_DIR
python3 scripts/verification.py abc-periodic-steps ARCHIVE_DIR
python3 scripts/verification.py abc-periodic-bounds ARCHIVE_DIR
python3 scripts/verification.py abc-weighted-frames ARCHIVE_DIR
python3 scripts/verification.py abc-weight-projection ARCHIVE_DIR
python3 scripts/verification.py abc-weight-changes ARCHIVE_DIR
python3 scripts/verification.py abc-two-coordinates ARCHIVE_DIR
python3 scripts/verification.py abc-weight-support ARCHIVE_DIR
python3 scripts/verification.py abc-regular-weights ARCHIVE_DIR
python3 scripts/verification.py abc-spectral-words ARCHIVE_DIR
python3 scripts/verification.py abc-weak-moments ARCHIVE_DIR
python3 scripts/verification.py abc-joint-limits ARCHIVE_DIR
python3 scripts/verification.py abc-limit-operations ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-ultralimit ARCHIVE_DIR
python3 scripts/verification.py abc-noise-windows ARCHIVE_DIR
python3 scripts/verification.py abc-system-ultraproduct ARCHIVE_DIR
python3 scripts/verification.py abc-valued-ultraproduct ARCHIVE_DIR
python3 scripts/verification.py abc-amplification ARCHIVE_DIR
python3 scripts/verification.py abc-step-comparison ARCHIVE_DIR
```sh
python3 scripts/verification.py mordell-arithmetic ARCHIVE_DIR
python3 scripts/verification.py weighted-count ARCHIVE_DIR
python3 scripts/verification.py effective-roth ARCHIVE_DIR
python3 scripts/verification.py effective-subspace ARCHIVE_DIR
python3 scripts/verification.py abc-endpoints ARCHIVE_DIR
python3 scripts/verification.py gaussian-height ARCHIVE_DIR
python3 scripts/verification.py prime-selection ARCHIVE_DIR
python3 scripts/verification.py selection-rules ARCHIVE_DIR
python3 scripts/verification.py terminal-inputs ARCHIVE_DIR
python3 scripts/verification.py stage-slots ARCHIVE_DIR
python3 scripts/verification.py fixed-inputs ARCHIVE_DIR
python3 scripts/verification.py fixed-admissibility ARCHIVE_DIR
python3 scripts/verification.py stage-system ARCHIVE_DIR
python3 scripts/verification.py rule-length ARCHIVE_DIR
python3 scripts/verification.py product-powers ARCHIVE_DIR
python3 scripts/verification.py product-reduction ARCHIVE_DIR
python3 scripts/verification.py full-grid ARCHIVE_DIR
python3 scripts/verification.py chosen-grid ARCHIVE_DIR
python3 scripts/verification.py grid-coordinates ARCHIVE_DIR
python3 scripts/verification.py lift-weights ARCHIVE_DIR
python3 scripts/verification.py factor-transfer ARCHIVE_DIR
python3 scripts/verification.py copy-transfer ARCHIVE_DIR
python3 scripts/verification.py relation-transfer ARCHIVE_DIR
python3 scripts/verification.py rank-errors ARCHIVE_DIR
python3 scripts/verification.py metric-lifts ARCHIVE_DIR
python3 scripts/verification.py abc-polynomial ARCHIVE_DIR
python3 scripts/verification.py abc-grid ARCHIVE_DIR
python3 scripts/verification.py abc-level ARCHIVE_DIR
python3 scripts/verification.py abc-witt-support ARCHIVE_DIR
python3 scripts/verification.py abc-operators ARCHIVE_DIR
python3 scripts/verification.py abc-character ARCHIVE_DIR
python3 scripts/verification.py abc-complement ARCHIVE_DIR
python3 scripts/verification.py abc-substitution ARCHIVE_DIR
python3 scripts/verification.py abc-determinant ARCHIVE_DIR
python3 scripts/verification.py abc-transfer ARCHIVE_DIR
python3 scripts/verification.py abc-transfer-point ARCHIVE_DIR
python3 scripts/verification.py abc-transfer-witt ARCHIVE_DIR
python3 scripts/verification.py abc-transfer-descent ARCHIVE_DIR
python3 scripts/verification.py abc-transfer-inverse ARCHIVE_DIR
python3 scripts/verification.py abc-filtrations ARCHIVE_DIR
python3 scripts/verification.py abc-homogenized ARCHIVE_DIR
python3 scripts/verification.py abc-stages ARCHIVE_DIR
python3 scripts/verification.py abc-bezout ARCHIVE_DIR
python3 scripts/verification.py abc-selection ARCHIVE_DIR
python3 scripts/verification.py abc-calculus ARCHIVE_DIR
python3 scripts/verification.py abc-restriction ARCHIVE_DIR
python3 scripts/verification.py abc-shear ARCHIVE_DIR
python3 scripts/verification.py abc-predicates ARCHIVE_DIR
python3 scripts/verification.py abc-coordinates ARCHIVE_DIR
python3 scripts/verification.py mordell-geometry ARCHIVE_DIR
python3 scripts/verification.py subspace-auxiliary ARCHIVE_DIR
python3 scripts/verification.py subspace-derivatives ARCHIVE_DIR
python3 scripts/verification.py subspace-fields ARCHIVE_DIR
python3 scripts/verification.py subspace-forms ARCHIVE_DIR
python3 scripts/verification.py subspace-frames ARCHIVE_DIR
python3 scripts/verification.py subspace-gaps ARCHIVE_DIR
python3 scripts/verification.py subspace-lattices ARCHIVE_DIR
python3 scripts/verification.py subspace-linear ARCHIVE_DIR
python3 scripts/verification.py subspace-minors ARCHIVE_DIR
python3 scripts/verification.py subspace-series ARCHIVE_DIR
python3 scripts/verification.py subspace-shifts ARCHIVE_DIR
python3 scripts/verification.py subspace-specialization ARCHIVE_DIR
python3 scripts/verification.py classgroups ARCHIVE_DIR
python3 scripts/verification.py szpiro-rationals ARCHIVE_DIR
python3 scripts/verification.py abc-scale ARCHIVE_DIR
python3 scripts/verification.py abc-box-mass ARCHIVE_DIR
python3 scripts/verification.py abc-duality ARCHIVE_DIR
python3 scripts/verification.py abc-congruence ARCHIVE_DIR
python3 scripts/verification.py abc-stage-predicates ARCHIVE_DIR
python3 scripts/verification.py abc-orthogonal ARCHIVE_DIR
python3 scripts/verification.py abc-constraints ARCHIVE_DIR
python3 scripts/verification.py abc-lattice-model ARCHIVE_DIR
python3 scripts/verification.py abc-geometry-lifts ARCHIVE_DIR
python3 scripts/verification.py abc-removal ARCHIVE_DIR
python3 scripts/verification.py abc-opposite ARCHIVE_DIR
python3 scripts/verification.py abc-measured-completion ARCHIVE_DIR
python3 scripts/verification.py abc-box-norm ARCHIVE_DIR
python3 scripts/verification.py abc-support-power ARCHIVE_DIR
python3 scripts/verification.py abc-leading-coefficient ARCHIVE_DIR
python3 scripts/verification.py abc-elimination ARCHIVE_DIR
python3 scripts/verification.py abc-lattice-filtrations ARCHIVE_DIR
python3 scripts/verification.py abc-joint-measure ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-pairing ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-metric ARCHIVE_DIR
python3 scripts/verification.py abc-projective-score ARCHIVE_DIR
python3 scripts/verification.py abc-score-bounds ARCHIVE_DIR
python3 scripts/verification.py abc-shift-data ARCHIVE_DIR
python3 scripts/verification.py abc-shift-resultant ARCHIVE_DIR
python3 scripts/verification.py abc-witt-shift ARCHIVE_DIR
python3 scripts/verification.py abc-recursive-grid ARCHIVE_DIR
python3 scripts/verification.py abc-grid-rounding ARCHIVE_DIR
python3 scripts/verification.py abc-cone-definitions ARCHIVE_DIR
python3 scripts/verification.py abc-geodesic-inequalities ARCHIVE_DIR
python3 scripts/verification.py abc-geodesic-means ARCHIVE_DIR
python3 scripts/verification.py abc-geodesic-orbits ARCHIVE_DIR
python3 scripts/verification.py abc-geodesic-estimates ARCHIVE_DIR
python3 scripts/verification.py abc-cone-pairing ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-cone ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-operations ARCHIVE_DIR
python3 scripts/verification.py abc-witt-lift-data ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-indicators ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-opposition ARCHIVE_DIR
python3 scripts/verification.py abc-lattice-ultraproduct ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-identities ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-approximation ARCHIVE_DIR
python3 scripts/verification.py abc-relative ARCHIVE_DIR
python3 scripts/verification.py abc-relative-duality ARCHIVE_DIR
python3 scripts/verification.py abc-relative-lifts ARCHIVE_DIR
python3 scripts/verification.py abc-relative-projections ARCHIVE_DIR
python3 scripts/verification.py abc-relative-images ARCHIVE_DIR
python3 scripts/verification.py abc-relative-kernel ARCHIVE_DIR
python3 scripts/verification.py abc-valued-subspaces ARCHIVE_DIR
python3 scripts/verification.py abc-moments-embedding ARCHIVE_DIR
python3 scripts/verification.py abc-cell-measures ARCHIVE_DIR
python3 scripts/verification.py abc-tensor-span ARCHIVE_DIR
python3 scripts/verification.py abc-trace-operators ARCHIVE_DIR
python3 scripts/verification.py abc-trace-cells ARCHIVE_DIR
python3 scripts/verification.py abc-trace-polynomials ARCHIVE_DIR
python3 scripts/verification.py abc-trace-products ARCHIVE_DIR
python3 scripts/verification.py abc-trace-limits ARCHIVE_DIR
python3 scripts/verification.py abc-gaussian-grid-lifts ARCHIVE_DIR
python3 scripts/verification.py abc-vector-translations ARCHIVE_DIR
python3 scripts/verification.py abc-grid-coefficients ARCHIVE_DIR
python3 scripts/verification.py abc-trace-grid ARCHIVE_DIR
python3 scripts/verification.py abc-pointed-shifts ARCHIVE_DIR
python3 scripts/verification.py abc-witt-character ARCHIVE_DIR
python3 scripts/verification.py abc-grid-blocks ARCHIVE_DIR
python3 scripts/verification.py abc-forward-grid ARCHIVE_DIR
python3 scripts/verification.py abc-strip-grid ARCHIVE_DIR
python3 scripts/verification.py abc-uniform-grid ARCHIVE_DIR
python3 scripts/verification.py abc-grid-realization ARCHIVE_DIR
python3 scripts/verification.py abc-grid-tensor ARCHIVE_DIR
python3 scripts/verification.py abc-cell-filtrations ARCHIVE_DIR
python3 scripts/verification.py abc-weight-supports ARCHIVE_DIR
python3 scripts/verification.py abc-witt-descent ARCHIVE_DIR
python3 scripts/verification.py abc-score-basis ARCHIVE_DIR
python3 scripts/verification.py abc-score-limit ARCHIVE_DIR
python3 scripts/verification.py abc-three-node ARCHIVE_DIR
python3 scripts/verification.py abc-residue-evaluation ARCHIVE_DIR
python3 scripts/verification.py abc-joint-cells ARCHIVE_DIR
python3 scripts/verification.py abc-gaussian-combinations ARCHIVE_DIR
python3 scripts/verification.py abc-character-factorization ARCHIVE_DIR
python3 scripts/verification.py abc-character-reversal ARCHIVE_DIR
python3 scripts/verification.py abc-character-lift ARCHIVE_DIR
python3 scripts/verification.py abc-dual-dimensions ARCHIVE_DIR
python3 scripts/verification.py abc-quotient-metric ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-bounds ARCHIVE_DIR
python3 scripts/verification.py abc-residue-selectors ARCHIVE_DIR
python3 scripts/verification.py abc-gaussian-couplings ARCHIVE_DIR
python3 scripts/verification.py abc-character-duality ARCHIVE_DIR
python3 scripts/verification.py abc-pointed-action ARCHIVE_DIR
python3 scripts/verification.py abc-scale-comparison ARCHIVE_DIR
python3 scripts/verification.py abc-threshold-construction ARCHIVE_DIR
python3 scripts/verification.py abc-combine-bounds ARCHIVE_DIR
python3 scripts/verification.py abc-estimate-assembly ARCHIVE_DIR
python3 scripts/verification.py abc-local-estimate-proof ARCHIVE_DIR
python3 scripts/verification.py abc-slot-polynomial ARCHIVE_DIR
python3 scripts/verification.py abc-slot-products ARCHIVE_DIR
python3 scripts/verification.py abc-gaussian-cuts ARCHIVE_DIR
python3 scripts/verification.py abc-trace-interval ARCHIVE_DIR
python3 scripts/verification.py abc-grid-assembly ARCHIVE_DIR
python3 scripts/verification.py abc-slot-motion ARCHIVE_DIR
python3 scripts/verification.py abc-slot-series ARCHIVE_DIR
python3 scripts/verification.py abc-prime-costs ARCHIVE_DIR
python3 scripts/verification.py abc-slot-expansion ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-cuts ARCHIVE_DIR
python3 scripts/verification.py abc-spectral-cells ARCHIVE_DIR
python3 scripts/verification.py abc-score-charts ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-centering ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-levels ARCHIVE_DIR
python3 scripts/verification.py abc-cell-cancellation ARCHIVE_DIR
python3 scripts/verification.py abc-filtration-symmetry ARCHIVE_DIR
python3 scripts/verification.py abc-spectral-evaluation ARCHIVE_DIR
python3 scripts/verification.py abc-gaussian-projectors ARCHIVE_DIR
python3 scripts/verification.py abc-rational-frame ARCHIVE_DIR
python3 scripts/verification.py abc-rational-sections ARCHIVE_DIR
python3 scripts/verification.py abc-rational-action ARCHIVE_DIR
```

Each command builds the translated Lean modules and replays the source
declarations from the archives in Lean. It compares the mapped types and
checks definitional equality of definitions and abbreviations. When two
record types are distinct, the proof notes identify how they are compared.
Each replay also collects the transitive axioms of every mapped translation. The only allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`.

The reading notes above record the separate mathematical review, assisted by
AI. They explain the main step and call out hypotheses that affect its use.
This review does not constitute independent peer review of the original work.
