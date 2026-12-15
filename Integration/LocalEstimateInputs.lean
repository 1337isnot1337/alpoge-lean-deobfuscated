import P.M31216

/-!
# The inputs to the local estimate

The first group states the geometric and polynomial estimates.
The second group records which earlier estimates each proof needs.
The last theorem supplies these arguments in order and applies the
final comparison at the explicit auxiliary height.

Reading edition of project 11, P.M57609.
-/

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace RationalAbcReading.Original

open w439130 w439130.w873140 w357961 w357961.v747052
open w357961.w560388.w779380 (w207321)
open w357961.w560388.w846893 (ev)
open w357961 renaming w322504 → ValuedSpace
open w357961.w322504 renaming w553964 → lengthOf
open w357961.w560388 renaming w689164 → Word
open w357961.w560388.w779380 renaming w646443 → ResidueField, w733344 → gaussianPairs,
  w420888 → Grading, v501792 → GridApproximation, w207321 → GeometricPoint, w478944 → BoxParameters,
  w704127 → CoordinateData, w592318 → Approximation, w957165 → level, w756867 → leafCount
open w357961.w560388.w846893 renaming v174850 → WittMultiIndex, v973332 → WittCoordIdx,
  v129527 → WittPolynomial, w664217 → integerPoint, w935783 → dualWeight, v411299 → PointDuality,
  w271546 → weightAtMost, w240864 → truncatedSpace, w084218 → vanishingSpace,
  w502878 → indicatorWeight
open w439130 renaming w667447 → Constraint
open w439130.w873140 renaming v868193 → ExtendedPoint, w569137 → FiniteGridLift,
  v737608 → ApproximateLift, w128386 → CellRepresentation, w404550 → Grid, w404436 → gridWeight,
  v272186 → Lift, w991617 → SizeHypotheses, v394629 → boxParameters, w132213 → massLowerBound,
  w594417 → ForLocalData, w185648 → originalAtom, v732368 → admissible, w614340 → coordinateWeight,
  w451021 → polynomialConstraint, w124723 → relaxAtom, w213154 → thresholdJoin, w879222 → logRadius,
  w300223 → shrinkConstraint, w885786 → originalAuxiliaryHeight, w779380 → LocalEstimateAt

-- Project 11 · P.M57609 · lines 12–14
-- Extend the given geometric point without changing its underlying cells.
def ThresholdExtensionInput : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ)
  (ζ : w075803.w745122 W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → w080701.w131897 → ZMod (p ^ n)) (d : CoordinateData ζ κ j E), ∃ X : ExtendedPoint p W.M j κ,
    X.tow207321 = d.w281695

-- Project 11 · P.M57609 · lines 15–23
-- First choose a uniform scale for finite grids. The trace on cell sets
-- then identifies the subspaces to which the approximation applies.
def UniformScaleInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B →
    ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : ValuedSpace.{0} (ResidueField p)) (w : GridApproximation M j c), Nonempty
    (FiniteGridLift w s η)

def TraceInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : ValuedSpace.{0} (ResidueField p)) (κ : ℝ) (X : GeometricPoint p Ω j κ) (P : BoxParameters) (D : ℕ)
    (G : Grading (X.w427199 P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.v121055 H = X.v159054 P (X.C.cell {ω | ∃ h ∈ H, ∀ β, w207321.v616128
    (p := p) P D ω β = h β})) →
  ∀ S, X.C.w911999 S → G.v897839 (X.v159054 P S)

def ApproximateLiftsExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : ValuedSpace.{0} (ResidueField p)) (κ : ℝ) (X : GeometricPoint p Ω j κ) (P : BoxParameters) (c : ℕ)
    (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, Approximation X D c → Nonempty (ApproximateLift X P D η)

-- Project 11 · P.M57609 · lines 24–32
-- Realize the cell action and the operators extracting coefficients.
-- A monomial shifts the weight by its own weight. A polynomial with
-- constant term one acts by a unit.
def CellRepresentationInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ),
  ∃ π e, PointDuality p dep (ResidueField p) π e ∧ ∀ (Ω : ValuedSpace.{0} (ResidueField p)) (κ : ℝ)
    (X : GeometricPoint p Ω (level dep) κ) (P : BoxParameters) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (WittCoordIdx dep) * (P.R + P.Δ + 2) < p → ApproximateLift X P D η →
      Nonempty (CellRepresentation X P η e)

def ShiftAndUnits : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : Grid p dep), (∀ (a : WittMultiIndex dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, gridWeight p ω u = gridWeight p ω t + dualWeight p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)

def ProjectionConstruction : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι →
    ℕ)
  (Z : Grid p dep) (h : ℕ), Nonempty (Z.w507421 h)

-- Project 11 · P.M57609 · lines 33–38
-- Control relative lengths and joins under the approximate lift.
def LiftLengthInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : ValuedSpace.{0} (ResidueField p)) (κ η r : ℝ) (X : GeometricPoint p Ω j κ) (P : BoxParameters)
    (G : Grading N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : Lift X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.v436134 P ≤ S → X.v436134 P ≤ S' → S' ≤ X.M P → |w919496.rel S S' - w919496.rel (L.lift S)
    (L.lift S')| ≤ η ∧
    w919496.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → lengthOf (L.lift S) - lengthOf (L.lift S') ≤ lengthOf S - lengthOf S' + η)

-- Project 11 · P.M57609 · lines 39–50
-- The box inequalities fix the geometric scale. The slab and box
-- estimates control the mass near the cutoffs and inside translated boxes.
def ScaleInequalities : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : BoxParameters), SizeHypotheses b n a e σ →
    P = boxParameters b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b *
    (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3

def SlabBound : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w →
    T.Nonempty →
  (gaussianPairs j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ

def BoxMeasureBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι →
    ℕ) (n : ℕ) (a e σ : ℝ) (P : BoxParameters),
  (∀ l, dep l ≤ n) → SizeHypotheses (Fintype.card (WittCoordIdx dep)) n a e σ → P = boxParameters
    (Fintype.card (WittCoordIdx dep)) n a e σ →
  ∃ v : ℝ, 2 * massLowerBound dep n a e ≤ v ∧
    v ≤ (gaussianPairs (level dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧
      P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (WittCoordIdx dep), (gaussianPairs (level dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (gaussianPairs (level dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ

-- Project 11 · P.M57609 · lines 51–62
-- Lift the two kinds of atoms, then arbitrary words. A weight atom
-- has an exact inclusion. The threshold error accumulates over leaves.
def LiftedWeightBounds : Prop := ForLocalData fun p _ ι _ _ _ _ _ e _ S _ P => S.X.v436134 P ≤ S.X.v129527 P ∧
    S.X.v129527 P ≤ S.X.M P ∧
  S.Z.G.v121055 {t | (1 + e) * P.N ≤ gridWeight p 1 t} ≤ S.Z.L.lift (S.X.v129527 P) ∧
  S.Z.L.lift (S.X.v129527 P) ≤ S.Z.G.v121055 {t | (1 - e) * P.N ≤ gridWeight p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (originalAtom S.X.tow207321 P (.c ω γ)) ≤
    S.Z.G.v121055 {t | (γ - e) * P.N ≤ gridWeight p (fun l => ω l) t ∨ (1 - e) * P.N ≤ gridWeight p 1 t}

def LiftedThresholdBounds : Prop := ForLocalData fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.v452872 (.t z T θ) ≤ S.Z.L.lift (originalAtom S.X.tow207321 P (.t z T θ)) ∧
    w919496.rel (S.Z.L.lift (originalAtom S.X.tow207321 P (.t z T θ))) (S.Z.v452872 (.t z T θ)) ≤
      (18 / 5 * b + 3 / 4) / σ

def LiftedWordBounds : Prop := ForLocalData fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : Word (Constraint ι (ι →
    ℤ)), K.v783589 admissible →
  (S.X.v129527 P ≤ K.eval (originalAtom S.X.tow207321 P) ∧ K.eval (originalAtom S.X.tow207321 P) ≤ S.X.M P) ∧
  K.eval S.Z.v452872 ≤ S.Z.L.lift (K.eval (originalAtom S.X.tow207321 P)) ∧
    w919496.rel (S.Z.L.lift (K.eval (originalAtom S.X.tow207321 P))) (K.eval S.Z.v452872) ≤ leafCount K *
      (5 * b / σ)

-- Project 11 · P.M57609 · lines 63–75
-- Bound the kernel loss for a single coordinate and then for the
-- whole box. The low-weight projections vanish under the polynomial
-- constraint used for the lower bound.
def CoordinateKernelEstimate : Prop := ForLocalData fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset
    (WittCoordIdx dep)), ∀ β ∉ I,
  lengthOf (S.Z.G.v121055 {t | ∀ β', coordinateWeight p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico
    (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.w884235 (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (gaussianPairs (level dep) (σ ^ 2)).real (P.w682062 ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (gaussianPairs (level dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)

def BoxKernelEstimate : Prop := ForLocalData fun _ _ _ _ _ dep n a e σ S b P => massLowerBound dep n a e - 3 /
    2 * b / σ ≤
  lengthOf (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - lengthOf (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)

def LowWeightVanishing : Prop := ForLocalData fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.w507421 ⌈P.N⌉₊) z
  (K : Word (Constraint ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.v783589 admissible → truncatedSpace p dep
    (ResidueField p) 1 ((1 - e) * P.N) ≤
    polynomialConstraint p dep P.N ((1 - e) * P.N) (K.map (relaxAtom e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.v121055 {t | gridWeight p 1 t ≤ 2 * e * P.N} → U.v945542 (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.v452872 →
  ∀ a : WittMultiIndex dep, dualWeight p 1 a < (1 - e) * P.N → U.v945542 (ρ.π a) = ⊥

-- Project 11 · P.M57609 · lines 76–81
-- A common vanishing hypothesis puts the selected point in a
-- translated span up to the high-weight subspace.
def TranslatedSpanInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι →
    ℕ) π E,
  PointDuality p dep (ResidueField p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N →
    N ≤ p →
  (∀ F ∈ truncatedSpace p dep (ResidueField p) 1 N, (∀ w ∈ ws, F ∈ vanishingSpace dep (ResidueField p)
    (integerPoint p (ResidueField p) w) (indicatorWeight T) x) →
    ev (ResidueField p) dep (integerPoint p (ResidueField p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (w560388.w846893.w582451 p dep (ResidueField p) (indicatorWeight T) x).map
    (LinearMap.mulLeft (ResidueField p) (E w))) ⊔
    w560388.w846893.w807993 p dep (ResidueField p) 1 N

-- Project 11 · P.M57609 · lines 82–90
-- The two estimates for relative length have the same error scale
-- 5b / σ. The lower estimate charges for each leaf and one extra atom.
def RelativeUpperBound : Prop := ForLocalData fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T'
    (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ truncatedSpace p dep (ResidueField p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ vanishingSpace dep
    (ResidueField p) (integerPoint p (ResidueField p) v) (indicatorWeight T) (x * P.N)) →
    ev (ResidueField p) dep (integerPoint p (ResidueField p) z) F = 0) →
  w919496.rel (originalAtom S.X.tow207321 P (.t z T' x')) ((thresholdJoin w ws T (x + x' + e)).eval
    (originalAtom S.X.tow207321 P)) ≤ 5 * b / σ

def RelativeLowerBound : Prop := ForLocalData fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : Word
    (Constraint ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.v783589 admissible → truncatedSpace p dep (ResidueField p) 1 ((1 - e) * P.N) ≤
    polynomialConstraint p dep P.N ((1 - e) * P.N) (K.map (relaxAtom e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  massLowerBound dep n a e - (leafCount K + 1) * (5 * b / σ) ≤
    w919496.rel (originalAtom S.X.tow207321 P (.t z T x)) (K.eval (originalAtom S.X.tow207321 P))

-- Project 11 · P.M57609 · lines 91–101
-- Local division, congruence transfer and the explicit size of F
-- are the remaining inputs to the comparison.
def LocalDivisionInput : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι →
    ℕ) (z : ι → ℤ)
  (F G : WittPolynomial (ResidueField p) dep) (x : ℝ), ev (ResidueField p) dep (integerPoint p
    (ResidueField p) z) F ≠ 0 →
  ∃ H ∈ weightAtMost p dep (ResidueField p) 1 x, G - F * H ∈ vanishingSpace dep (ResidueField p)
    (integerPoint p (ResidueField p) z) (indicatorWeight Finset.univ) x

def CongruentPointsTransfer : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : Word (Constraint ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ w949381.w465421 p dep ((1 - e) * N) y K,
    F.1 ∈ polynomialConstraint p dep N ((1 - e) * N) (((K.map (shrinkConstraint e)).map (G.w984794 y')).map
      (relaxAtom e))

def ExplicitHeightBounds : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = logRadius (c * n) →
    b = Fintype.card (WittCoordIdx dep) →
  F = originalAuxiliaryHeight c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧
    2 ≤ F * massLowerBound dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

-- Project 11 · P.M57609 · lines 103–110
-- These implications distinguish the conclusions above from the
-- proofs that still need earlier inputs.
def ApproximateLiftInput : Prop := UniformScaleInput → TraceInput → ApproximateLiftsExist

def BoxReduction : Prop := ScaleInequalities → BoxMeasureBounds

def WeightBoundInput : Prop := ScaleInequalities → LiftedWeightBounds

def ThresholdBoundInput : Prop := ScaleInequalities → ShiftAndUnits → LiftLengthInput → SlabBound →
    LiftedWeightBounds → LiftedThresholdBounds

def WordBoundInput : Prop := ScaleInequalities → LiftLengthInput → LiftedWeightBounds → LiftedThresholdBounds →
    LiftedWordBounds

def CoordinateKernelInput : Prop := ScaleInequalities → LiftLengthInput → CoordinateKernelEstimate

def BoxKernelInput : Prop := ScaleInequalities → BoxMeasureBounds → CoordinateKernelEstimate →
    BoxKernelEstimate

def LowWeightInput : Prop := ScaleInequalities → LiftedWeightBounds → LowWeightVanishing

-- Project 11 · P.M57609 · lines 111–116
-- Only the lower estimate uses coefficient projections and the box
-- kernel. Both estimates use the three lift bounds.
def UpperBoundInput : Prop :=
  ScaleInequalities → ShiftAndUnits → LiftLengthInput → LiftedWeightBounds → LiftedThresholdBounds →
    LiftedWordBounds → TranslatedSpanInput → RelativeUpperBound

def LowerBoundInput : Prop := ScaleInequalities → ShiftAndUnits → LiftLengthInput → LiftedWeightBounds →
    ProjectionConstruction → LiftedThresholdBounds → LiftedWordBounds →
  BoxKernelEstimate → LowWeightVanishing → RelativeLowerBound

def FinalComparisonInput : Prop := ScaleInequalities → ThresholdExtensionInput → ApproximateLiftsExist →
    CellRepresentationInput → RelativeUpperBound →
  RelativeLowerBound → LocalDivisionInput → CongruentPointsTransfer → ExplicitHeightBounds →
    LocalEstimateAt originalAuxiliaryHeight

-- Project 11 · P.M57609 · lines 118–128
-- Apply each lift bound once and pass its conclusion to both sides.
-- The order of arguments is the one used in P.M02305, lines 28–31.
theorem assembleLocalEstimate (extend : ThresholdExtensionInput) (uniform : UniformScaleInput)
    (trace : TraceInput) (approximate : ApproximateLiftInput)
    (cells : CellRepresentationInput) (shift : ShiftAndUnits) (res : ProjectionConstruction)
    (len : LiftLengthInput) (scale : ScaleInequalities)
    (slab : SlabBound) (box : BoxReduction) (weight : WeightBoundInput) (threshold : ThresholdBoundInput)
    (word : WordBoundInput)
    (block : CoordinateKernelInput) (kernel : BoxKernelInput) (low : LowWeightInput)
    (point : TranslatedSpanInput)
    (upper : UpperBoundInput) (lower : LowerBoundInput) (unit : LocalDivisionInput)
    (transfer : CongruentPointsTransfer) (bound : ExplicitHeightBounds)
    (glue : FinalComparisonInput) : LocalEstimateAt originalAuxiliaryHeight :=
  have hWeight := weight scale
  have hThreshold := threshold scale shift len slab hWeight
  have hWord := word scale len hWeight hThreshold
  glue scale extend (approximate uniform trace) cells (upper scale shift len hWeight hThreshold hWord point)
    (lower scale shift len hWeight res hThreshold hWord (kernel scale (box scale) (block scale len))
      (low scale hWeight)) unit transfer bound

end RationalAbcReading.Original
