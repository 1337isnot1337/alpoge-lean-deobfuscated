# One level-zero reduction, two conclusions and 27 inputs

Project 11 uses the same intermediate polynomial twice. It is nonzero, uses
only the lowest Witt coordinates, and lies in a **power** of a derivative
ideal. For the grid argument, the power multiplies the order of vanishing.
For the certificate argument, one has to get back to the ideal itself.

Start with [the assembly of P.M00775](Elimination/Assembly.lean#L43-L63).
The value `bound` is input 13 applied to its prerequisites. The value `reduce`
is input 19 applied to `bound` and the result of removing one coordinate.
Both conclusions use `reduce`. The two conclusions are [stated in
P.M18430:20–39](../Edition/P/Elimination/E/ExplicitWittGridAndEliminationBounds.lean#L26-L46).

## How to read the table

The numbers follow [the arguments to P.M00775](../Edition/P/Elimination/W/WittEliminationAndGridExtensionAssembly.lean#L114-L128)
in [the project 11 application P.M85002:32–40](../Edition/P/Elimination/W/WittGridExtensionAndElimination.lean#L37-L50).
[Integration](../Integration/Elimination.lean#L57-L108) names each of the
27 original proofs and uses them all. In the archive column, the label is
the **original** module and line. Each link opens its counterpart in the
reading edition, whose comments shift the line numbers.

“Uses” lists the earlier results passed to that input in argument order.
A dash means no other input from this table is passed. The precise implications
are in [P.M90124:97–100](../Edition/P/Elimination/W/WeightedPolynomialEliminationPrinciples.lean#L102-L106)
and [P.M00775:85–94](../Edition/P/Elimination/W/WittEliminationAndGridExtensionAssembly.lean#L100-L112).
A standalone link gives a proof of that input **with its stated premises**.
[P.M85002](Elimination/Assembly.lean#L66-L83) supplies all 27 proofs and extracts both conclusions.
The [verification ledger](../data/abc-elimination.tsv) lists the two assembly modules.
The source comparison checks the provider statements and replays the assembly. Each provider’s own proof is a separate review target.

| No. | What the input supplies | Uses | Archive | Standalone |
|---:|---|---|---|---|
| 1 | Any n + 2 polynomials in n variables and T are algebraically dependent. | — | [P.M13026:7](../Edition/P/Elimination/P/PolynomialTowerTranscendenceBound.lean#L12) | [PolynomialDependence](Elimination/PolynomialDependence.lean#L31) |
| 2 | Reduce a subspace to dimension at most t while preserving its image and controlling powers. | — | [P.M20280:288](../Edition/P/Elimination/P/ProjectionPreservingNormalization.lean#L294) | [SubspaceReduction](Elimination/SubspaceReduction.lean#L334) |
| 3 | Pure-power leading terms give a unique remainder in the exponent box. | — | [P.M31342:216](../Edition/P/Elimination/W/WeightedPurePowerDivisionBasis.lean#L223) | [BoxRemainder](Elimination/BoxRemainder.lean#L264) |
| 4 | Reduction to the box preserves the combined weight bound. | — | [P.M37136:125](../Edition/P/Elimination/W/WeightPreservingPolynomialRemainders.lean#L131) | [WeightedRemainder](Elimination/WeightedRemainder.lean#L176) |
| 5 | Any divisor of a nonzero polynomial supported on S stays supported on S. | — | [P.M85644:7](../Edition/P/Elimination/D/DivisorsPreserveVariableSupport.lean#L12) | [Support](Elimination/Support.lean#L27) |
| 6 | Eliminate one variable from an irreducible F and a G not divisible by F. | — | [P.M39999:54](../Edition/P/Elimination/E/EliminateOneVariableFromTwoPolynomials.lean#L59) | [EliminateVariable](Elimination/EliminateVariable.lean#L84) |
| 7 | Construct a relation with nonzero leading coefficient in the retained variables. | 1, 2 | [P.M79590:351](../Edition/P/Elimination/N/NormalizationYieldsLeadingEliminant.lean#L372) | [LeadingCoefficient](Elimination/LeadingCoefficient.lean#L390) |
| 8 | Take a determinant to obtain a supported element of an ideal power. | 3, 4, 5, 7 | [P.M78287:185](../Edition/P/Elimination/Q/QuotientMonomialBasisAndDeterminantBounds.lean#L191) | [DeterminantPower](Elimination/DeterminantPower.lean#L225) |
| 9 | In n variables choose n + 1 elements of J generating I with J^(s+j) ⊆ I^j for all j. | 1, 2 | [P.M55705:58](../Edition/P/Elimination/I/IdealPowerReductionByNormalization.lean#L64) | [IdealPowerReduction](Elimination/IdealPowerReduction.lean#L86) |
| 10 | Descend from J^ρ to J at a cost of n + 2 in the weight per power. | 9 | [P.M90617:141](../Edition/P/Elimination/F/FrobeniusSlicesAndIdealPowerBounds.lean#L146) | [IdealPowerDescent](Elimination/IdealPowerDescent.lean#L185) |
| 11 | Witt derivatives preserve support on a downward-closed set. | — | [P.M44334:26](../Edition/P/Elimination/W/WittDerivativesPreserveSupport.lean#L33) | [ClosedSupportDerivative](Elimination/ClosedSupportDerivative.lean#L123) |
| 12 | Realize complementary Witt derivatives as coefficients of a triangular substitution. | — | [P.M36572:70](../Edition/P/Elimination/W/WittAdditionComplementShear.lean#L75) | [ComplementTranslation](Elimination/ComplementTranslation.lean#L126) |
| 13 | Bound the weight of a supported element of a power of the enlarged derivative ideal. | 8, 12 | [P.M71548:40](../Edition/P/Elimination/W/WeightedEliminationForWittShears.lean#L45) | [ClosedSupportPower](Elimination/ClosedSupportPower.lean#L62) |
| 14 | If J_(c+δ) ⊆ q and R ∈ J_c^ρ with ρ > 0, derivatives of R through weight ρδ lie in q. | — | [P.M17311:28](../Edition/P/Elimination/W/WittDerivativeBoundsForIdealPowers.lean#L35) | [IdealPowerDerivative](Elimination/IdealPowerDerivative.lean#L68) |
| 15 | Over a domain, product weights bound each sum of factor weights from below and above. | — | [P.M86852:58](../Edition/P/Elimination/E/ExtremalWeightsOfPolynomialProducts.lean#L63) | [ProductWeights](Elimination/ProductWeights.lean#L85) |
| 16 | Extract an irreducible divisor whose derivatives stay in the prime ideal. | 15 | [P.M30838:24](../Edition/P/Elimination/W/WittDerivativeWeightsModuloIdeals.lean#L31) | [IrreducibleFactor](Elimination/IrreducibleFactor.lean#L57) |
| 17 | An irreducible polynomial has a nonzero first Witt derivative at level zero. | — | [P.M55106:22](../Edition/P/Elimination/N/NonzeroLowestWittDerivative.lean#L27) | [LevelZeroStrict](Elimination/LevelZeroStrict.lean#L90) |
| 18 | Remove a positive-level coordinate at a cost of 2δ. | 11, 5, 6, 15, 13, 14, 16, 17 | [P.M81542:37](../Edition/P/Elimination/S/SingleHigherWittCoordinateElimination.lean#L44) | [CoordinateRemoval](Elimination/CoordinateRemoval.lean#L86) |
| 19 | Remove all higher levels and take one last bounded ideal power. | 13, 18 | [P.M21694:88](../Edition/P/Elimination/I/IteratedHigherWittCoordinateElimination.lean#L97) | [LevelZeroInduction](Elimination/LevelZeroInduction.lean#L108) |
| 20 | Extract a homogeneous polynomial whose Frobenius lift is a derivative. | — | [P.M26972:151](../Edition/P/Elimination/L/LowestWittLayerFrobeniusExtraction.lean#L162) | [HomogeneousLiftLevelZero](Elimination/HomogeneousLiftLevelZero.lean#L178) |
| 21 | Prove vanishing for a one-slot polynomial supported at level zero. | — | [P.M62557:34](../Edition/P/Elimination/L/LowestWittCoordinateGridVanishing.lean#L41) | [OneSlotGrid](Elimination/OneSlotGrid.lean#L61) |
| 22 | Slicing coefficients commutes with translating the selected slot. | — | [P.M36259:118](../Edition/P/Elimination/S/SingleSlotWittCoefficientExtraction.lean#L130) | [SlotSlice](Elimination/SlotSlice.lean#L161) |
| 23 | Prove the one-slot zero criterion at arbitrary depth. | 19, 14, 21 | [P.M93701:46](../Edition/P/Elimination/O/OneDimensionalWittGridVanishing.lean#L54) | [OneSlotCriterion](Elimination/OneSlotCriterion.lean#L89) |
| 24 | Extend the zero criterion to any finite number of slots. | 22, 23 | [P.M58460:43](../Edition/P/Elimination/G/GridVanishingFromSingleSlot.lean#L49) | [MultislotCriterion](Elimination/MultislotCriterion.lean#L68) |
| 25 | Propagate strict vanishing along integer polynomial images. | 24 | [P.M78561:9](../Edition/P/Elimination/P/PolynomialGridExtensionFromVanishing.lean#L14) | [GridExtensionCore](Elimination/GridExtensionCore.lean#L76) |
| 26 | Produce a homogeneous certificate over an algebraically closed field. | 19, 10, 20 | [P.M04806:26](../Edition/P/Elimination/A/AlgebraicallyClosedWittElimination.lean#L31) | [ClosedFieldElimination](Elimination/ClosedFieldElimination.lean#L50) |
| 27 | Descend the certificate to the original field. | 26 | [P.M63074:99](../Edition/P/Elimination/W/WittEliminationScalarDescent.lean#L105) | [BaseFieldElimination](Elimination/BaseFieldElimination.lean#L127) |

## The shared problem

Take a prime p and r slots, each of depth m + 1. Level j in a slot has
weight pʲ/pᵐ. A monomial's weight is the sum over its variables, counted
with multiplicity. Write D_I Q for the coefficient indexed by I in Witt
translation of Q. The [derivative ideal](Certificates/Ideal.lean#L26-L32)
J_c(Q) is generated by all D_I Q with weight of I at most c.

A polynomial supported on S uses only variables in S. Its monomial support,
written `F.support` in Lean, is instead the set of exponent vectors with a
nonzero coefficient. A downward-closed S contains the earlier levels of
each of its coordinates in the same slot. This is the condition that lets
input 11 keep all derivatives supported on S.

### Inputs 7 and 8 · From one relation to a determinant

Start with [the data in P.M90124:42–68](../Edition/P/Elimination/W/WeightedPolynomialEliminationPrinciples.lean#L47-L73).
Work over an infinite field K. An injection f selects some of the finitely
many variables. The substitution τ fixes the others and sends each selected
variable to a new variable Xᵥ plus terms of strictly smaller weight in the
new variables. The combined weight of the coefficient and its monomial
stays within the original bound. A finitely generated K-subspace U has
weight at most γ. The integers aᵥ satisfy aᵥ w(f v) = g > γ. The ideal
generated by U must **already** contain a nonzero polynomial using only
the unselected variables.

Input 7 chooses f₀ and hᵥ in U and a polynomial M in an auxiliary parameter T
so that M belongs, as a constant in the new variables, to the ideal generated by

```text
T τ(f₀)      and      Xᵥ^aᵥ + T τ(hᵥ)  for every v.
```

Only the leading coefficient of M in T is required to be nonzero and
supported on the unselected variables. To see why, [localize in those
variables](../Edition/P/Elimination/N/NormalizationYieldsLeadingEliminant.lean#L372-L403).
The initial supported witness becomes a unit. Use inputs 1 and 2 to
[choose a normalization](Elimination/ParameterSpace.lean#L94),
obtain a monic relation there, and [clear denominators](Elimination/ComplementField.lean#L262).
The standalone [filtration argument](Elimination/WeightedFiltration.lean#L266-L271)
gives the monic relation once a finitely generated Z and a power estimate
are supplied. For W the sum of Z and the span of the pure powers it needs
W^(s+1) ⊆ I + F_((s+1)g−1) for some s, and T in some filtration step F_y.
The [parameter bound](Elimination/LeadingCoefficient.lean#L186) puts T in the filtration.
The [power reduction](Elimination/LeadingCoefficient.lean#L338) supplies the other estimate.
Clearing denominators multiplies the monic relation by a polynomial
in the unselected variables. Since the relation was monic, that
denominator is exactly the leading coefficient after descent.

For [input 8](../Edition/P/Elimination/W/WeightedPolynomialEliminationPrinciples.lean#L75-L81),
assume δ < g and that every coefficient of τ(Q), Q ∈ U, of index weight
at most δ belongs to J. Let ρ count these indices and put D = ∏ aᵥ.
Quotient by the pure-power relations above. Input 3 gives a free module
with D basis monomials, the box of exponents below the aᵥ. Multiplication
by T τ(f₀) has a determinant N. The relation gives N dividing M^D,
so input 5 forces the leading coefficient of N to be nonzero and supported
on the retained variables.

Why does that coefficient belong to J^ρ? Every index of weight at most
δ lies in the box since aᵥ w(f v) = g > δ. Those ρ rows of the matrix have
entries in the extension of J to the coefficient polynomial ring. Every
determinant term uses each row once. Meanwhile input 4 bounds each entry by
γ plus the column weight minus the row weight. The offsets cancel in each
permutation, leaving a bound γD. The [determinant argument](../Edition/P/Elimination/Q/QuotientMonomialBasisAndDeterminantBounds.lean#L191)
must combine both estimates on the same coefficient.

### Input 13 · Choosing the exponents

Now let S be downward closed and let t count the coordinates outside S.
Assume an infinite field, Q of weight at most γ, natural numbers
0 < δ ≤ γ and γ + 1 ≤ eδ, and a nonzero witness on S in J_c(Q).
The [specialization to Witt translation](../Edition/P/Elimination/W/WeightedEliminationForWittShears.lean#L45)
uses the span of the D_I Q of weight of I at most c. It is finitely generated
by [finiteness of the sublevel](Elimination/StrictRegularRepresentation.lean#L26-L32).
Input 12 supplies τ on the variables outside S. Its low coefficients,
obtained by differentiating again, belong to J_(c+δ)(Q).

Clear the common denominator pᵐ in the weights. A level-j variable outside
S now has weight pʲ, exponent (γ + 1)p^(m−j), and pure-power weight
(γ + 1)pᵐ. Use input 8 with cutoff δpᵐ. The [simplex count](Elimination/WeightedSimplexCount.lean#L181-L188)
uses a strict cutoff, so it also lower-bounds the weak count ρ.
It gives D ≤ t! e^t ρ. Undoing the scale pᵐ yields the
[required conclusion](../Edition/P/Elimination/W/WittEliminationAndGridExtensionAssembly.lean#L34-L40)

```text
ρ > 0,   R ≠ 0 supported on S,   R ∈ J_(c+δ)(Q)^ρ,   wt(R) ≤ γ t! e^t ρ.
```

### Inputs 17–19 · Removing coordinates

From here through input 19 take K algebraically closed of characteristic p.
[Input 17](../Edition/P/Elimination/N/NonzeroLowestWittDerivative.lean#L27)
concerns an irreducible F. If all its first Witt derivatives at level zero
vanished, the same would hold at every level. The
[iterated identity in P.M82888:74–78](../Edition/P/CoordinateModels/W/WittTerminalCoordinateElimination.lean#L79-L83)
says that the first derivative at level j is the pʲ-th power of the
level-zero operator in that slot. The [induction on j](Elimination/LevelZeroStrict.lean#L26-L33)
uses the [adjacent p-th power identity](Elimination/WittRepresentationPrimeShift.lean#L130).
Then [every ordinary partial vanishes](Elimination/FirstDerivativeOriginal.lean#L86),
so every exponent is divisible by p. Perfection of K gives a p-th root,
contradicting [irreducibility](Elimination/FrobeniusObstruction.lean#L53).
The [standalone proof of input 17](Elimination/LevelZeroStrict.lean#L82-L107)
requires neither a support restriction nor a weight bound on F.

For [input 18](../Edition/P/Elimination/S/SingleHigherWittCoordinateElimination.lean#L44),
retain the assumptions of input 13 and add t! e^(t+1) ≤ p. Fix any
positive-level coordinate y. Suppose J_(c+2δ)(Q) has no nonzero element
supported on S ∖ {y}. Enlarge it to a prime ideal q still disjoint from
all such elements.

1. Input 13 gives R. Input 14 places its derivatives through weight ρδ in q.
   The prime bound gives γ t! e^t ρ ≤ pρδ.
2. Input 16 extracts an irreducible divisor F of R. For every a in its
   monomial support, all derivatives of F through weight wt(a)/p lie in q.
   Thus F ∈ q, and input 5 keeps it supported on S. Some monomial must
   involve y, or F itself would violate disjointness.
3. That monomial weighs at least p times a level-zero coordinate.
   Input 17 gives a nonzero level-zero derivative G of F, so G ∈ q as well.
   Input 11 keeps G supported on S. Its maximal weight has strictly
   decreased. Input 15 rules out F dividing G. Input 6 now gives a nonzero
   polynomial in (F,G) supported on S ∖ {y}, the contradiction.

In this argument y may be any positive-level coordinate. Maximality
becomes useful when the procedure is repeated.

[Input 19](../Edition/P/Elimination/I/IteratedHigherWittCoordinateElimination.lean#L51)
starts with Q ≠ 0 in J₀(Q), all coordinates allowed, and L = rm positive
levels to remove across the r slots. Assume L! e^L ≤ p, weight at most γ
and the same numerical conditions on γ, δ, e as in input 13. Choose a
maximal remaining level at each deletion so downward closure survives.
Each costs 2δ. One last application of input 13 costs δ, giving the
[standalone premise `LevelZeroReduction`](Elimination/OneSlotCriterion.lean#L38-L44)

```text
ρ > 0,   R ≠ 0 supported at level zero,
R ∈ J_((2L+1)δ)(Q)^ρ,   wt(R) ≤ γ L! e^L ρ.
```

### Two more results about the highest coordinate

A [separate argument in P.M28689:16](../Edition/P/CoordinateModels/T/TopWittCoordinateElimination.lean#L23)
works over an infinite field of characteristic p. Suppose y is a **highest**
positive-level coordinate and Q is nonzero of exact weight γ < p.
The [preceding coordinate](Elimination/PrecedingDerivativePower.lean#L13-L24)
has weight 1/p. Its first Witt derivative raised to the p-th power is the
ordinary partial derivative in y. Write Q as a polynomial in y of degree
d ≤ γ. The [determinant proof](Elimination/TopCoordinateDeterminant.lean#L25-L74)
uses the coefficient rows of the first d + 1 iterates, starting with Q.
Their determinant is nonzero, omits y and belongs to J₁(Q). Its exact
weight is at most (γ + 1)γ.

Once a nonzero exact-weight polynomial already omits the highest coordinate,
[eliminating the slot partials](Elimination/LevelZeroStrict.lean#L38-L77)
takes the last nonzero iterate of the first level-zero derivative in that
slot. The next iterate vanishes. The power identity then kills all first
Witt derivatives in the slot, hence all its ordinary partials. The result
still omits y, has no greater weight and lies in J₁ of the input polynomial.
In characteristic p, zero partials allow p-th powers of variables to remain.

Neither statement supplies input 18, which starts with a supported witness
in J_c(Q) and must control the ideal of the original Q as the allowed
set shrinks. Input 17 uses the power identity directly.

## First conclusion · Grid extension

Read [the two grid predicates](../Edition/P/Elimination/E/ExplicitWittGridAndEliminationBounds.lean#L26-L38)
together. For d slots of depth n, use
B = (n − 1)! (2ndM + 1)^n, with natural subtraction. Assume p > B,
K algebraically closed of characteristic p and θ > 0. The zero criterion
says that weight at most Mθ and translated weight strictly above θ
at every point of {0,…,B}^d force the polynomial to vanish identically.

* In one slot of positive depth n = m + 1 with M > 0, [input 23](Elimination/OneSlotCriterion.lean#L89-L120)
  takes a high power Q^i, sets δ = ⌊iθ/(2n)⌋, γ = ⌈Miθ⌉ and e = 2nM + 1.
  In [the contradiction](Elimination/OneSlotCriterion.lean#L145-L172), input 19
  leaves room for one more δ since (2m + 2)δ ≤ iθ. Input 14 puts all
  derivatives through weight ρδ in each grid evaluation kernel. The
  weight of R is at most Bρδ, so input 21 forces R = 0. Cases n = 0
  or M = 0 are handled before taking powers.
* [Input 24](Elimination/MultislotCriterion.lean#L68) translates one slot at a
  time. For d > 0 give each a budget θ/d and apply the one-slot criterion
  with dM. Its grid size is exactly B. Input 22 allows taking a coefficient
  slice before translating. A nonzero polynomial would furnish a translated
  monomial with every slot inside its budget. For d = 0 the sum is empty.
* Input 25 takes integer polynomials Ξ mapping the d input coordinates to
  slots of depths at most n. Their total degrees are at most e₀. Assume Q
  of weight at most N with e₀N ≤ Mθ. At the grid images require translated
  weight, measured on a specified set T of slots, strictly above θ′ + θ.
  For each derivative of T-weight at most θ′, [pull it back along
  Ξ](Elimination/GridExtensionCore.lean#L45-L72). Its [weight](Elimination/GridSubstitution.lean#L166-L170) is at most Mθ. The [transport theorem](Elimination/GridVanishingTransport.lean#L24-L36)
  preserves strict vanishing above θ over any commutative ring of
  characteristic p. The [integer cutoff](Elimination/GridVanishingTransport.lean#L89-L110)
  −(⌊θpⁿ/p⌋ + 1) accounts for strictness. Apply the zero criterion and
  [evaluate at any integer tuple](Elimination/GridSubstitution.lean#L99-L103). This proves translated T-weight strictly
  above θ′ at every integer image.

The [standalone composition](Elimination/GridExtensionCore.lean#L74-L84)
supplies the transport, the dimension induction and the one-slot argument.
Its argument `LevelZeroReduction` is supplied by [the induction](Elimination/LevelZeroInduction.lean#L108)
using inputs 13 and 18. This yields [the factorial grid theorem](Elimination/Assembly.lean#L80).

## Second conclusion · A homogeneous certificate

[Input 26](../Edition/P/Elimination/A/AlgebraicallyClosedWittElimination.lean#L31)
starts over an algebraically closed field of characteristic p. Take Q ≠ 0
of **exact** weight γ ≤ N, N a positive integer. With L = rm, require

```text
p > C = (r(m+1) + 2) N L! (N+1)^L.
```

Use input 19 with parameters (N, 1, N+1). Clear the weight denominator pᵐ
to apply input 10 to R in J_(2L+1)(Q)^ρ. That result uses input 9
and algebraic closure. In n variables, a nonzero polynomial of weight
at most cρ supported on the allowed variables in J^ρ gives one supported
there in J of weight at most (n + 2)c. Here n = r(m+1), counting **all**
variables, so rescaling back gives weight at most C.

Keep a nonzero exact-weight component. The exactness hypothesis on Q
is what lets [component extraction](../Edition/P/CoordinateModels/W/WeightedWittEliminationIdeals.lean#L121)
preserve membership in the derivative ideal. Input 20 now produces a
nonzero homogeneous h in r ordinary variables of degree at most C. Its
Frobenius lift is a derivative costing at most r more units, so it belongs
to J_(2L+1+r)(Q).

For example r = 2, m = 1, N = 2 gives L = 2 and C = 6 · 2 · 2! · 3² = 216.
For p > 216, input 19 gives a witness in a power of J₅ with weight at most
36ρ. Input 10 trades the power for the factor 6. Input 20 puts the lift
in J₇. The bound 216 controls the polynomial degree, while 7 controls
the derivative weight.

[Input 27](../Edition/P/Elimination/W/WittEliminationScalarDescent.lean#L105-L126)
removes algebraic closure. Extend scalars to the algebraic closure of K,
then choose a K-linear functional to K detecting one nonzero coefficient
of h. Applying it coefficientwise preserves homogeneity and leaves that
coefficient nonzero. The [ring-map identity](Elimination/DerivativeBaseChange.lean#L25)
helps on the way up. On the way down the functional is only K-linear.
One must [transport products with a base-field factor](../Edition/P/Elimination/W/WittEliminationScalarDescent.lean#L93-L103)
and [commute the functional with Frobenius substitution](../Edition/P/Elimination/W/WittEliminationScalarDescent.lean#L76-L87). This recovers the
same degree and ideal bounds over any field of characteristic p.

## Where the two conclusions enter rational abc

* [The second projection](Elimination/Assembly.lean#L83) supplies
  [the certificate construction](Certificates.lean#L26-L28) used in the
  [reduction to prime selection](../RationalAbc.lean). This route needs
  the uniform prime-selection theorem with the original vanishing test.
* [The first projection](Elimination/Assembly.lean#L80) helps prove that
  very selection theorem. The [choice of grid](PreliminarySelection.md#why-two-grids-appear)
  takes the smaller of two bounds. The factorial bound wins in some
  dimensions and the recursive one in others. [Concrete comparisons](FullTransfers.md#what-remains)
  show why one extension theorem alone cannot justify this minimum.
* The recursive argument uses a different [elimination witness](RecursiveGrid.lean#L66-L74).
  A single polynomial of recursively bounded degree must vanish at **every**
  translation passing the order test. The [construction](RecursiveGrid/Assembly.lean#L83)
  supplies the witness to the [recursive grid proof](RecursiveGrid.lean#L220).
  The [two local estimates](RuleRescaling.md) must hold for the same length model.
