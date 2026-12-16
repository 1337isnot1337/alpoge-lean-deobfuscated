/- Reading edition
Specify the lift, scale, Gaussian measure, kernel and length estimates. Assuming
the inputs and the implications between them, combine the resulting upper and
lower bounds to deduce the auxiliary height estimate.
-/

import P.PrimeSelection.S.ScaledWittLiftStructures

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 SampleSpace gaussianProductMeasure ProjectorGrading IntervalDimensionModel GeometricPoint2 StripData GaussianFiltrationData ApproximateWittAction coordLevel coordinatesOverSlots atomCount)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (WittMultiIndex CoordIndex CoordPolynomial truncatedSpace integerWittPoint dualIndexWeight WittDualityData weightAtMost weightBelow translatedWeightAbove indicatorWeight2 ev)

def tailPointExists : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ)
  (ζ : GrowthScaleModels.PrimePowerCombination W n) (κ : ℝ) (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (E : B × Bool → PrimeCoordinates.SampleDomain → ZMod (p ^ n)) (d : GaussianFiltrationData ζ κ j E), ∃ X : TailControlledPoint p W.M j κ, X.toGeometricPoint2 = d.toGeometricPoint
def approxLiftExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ) (c : ℕ)
  (η : ℝ), 0 < η → ∃ s : ℕ, ∀ (M : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (w : IntervalDimensionModel M j c), Nonempty (ApproxGradedLift w s η)
def translateRespectsGrading : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (κ : ℝ) (X : GeometricPoint2 p Ω j κ) (P : StripData) (D : ℕ) (G : ProjectorGrading (X.intervalModel P) (B → ℕ)),
  (∀ H : Set (B → ℕ), G.sub2 H = X.toIntervalSub P (X.C.cell {ω | ∃ h ∈ H, ∀ β, GeometricPoint2.reflectedGridIndex (p := p) P D ω β = h β})) →
  ∀ S, X.C.IsCellSplit S → G.respectsSubmodule (X.toIntervalSub P S)
def eventuallyCoarseLift : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (κ : ℝ) (X : GeometricPoint2 p Ω j κ) (P : StripData) (c : ℕ) (η : ℝ), 0 < η →
  ∀ᶠ D in atTop, ApproximateWittAction X D c → Nonempty (CoarseGradedLift X P D η)
def wittLiftExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, WittDualityData p dep (PrimeFieldClosure2 p) π e ∧ ∀ (Ω : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (κ : ℝ) (X : GeometricPoint2 p Ω (coordLevel dep) κ) (P : StripData) (D : ℕ) (η : ℝ),
    0 ≤ P.R + P.Δ → Fintype.card (CoordIndex dep) * (P.R + P.Δ + 2) < p → CoarseGradedLift X P D η → Nonempty (PointedWittLift X P η e)
def gradingShiftUnit : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : GradedWittAction p dep), (∀ (a : WittMultiIndex dep) t u, Z.G.π u * Z.ϱ (MvPolynomial.monomial a 1) * Z.G.π t ≠ 0 →
    ∀ ω : ι → ℝ, weightedCoordSum p ω u = weightedCoordSum p ω t + dualIndexWeight p ω a) ∧
  ∀ φ, MvPolynomial.constantCoeff φ = 1 → IsUnit (Z.ϱ φ)
def reductionExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (Z : GradedWittAction p dep) (h : ℕ), Nonempty (Z.Reduction2 h)
def liftDistortionBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω N : FiniteRankModel.{0} (PrimeFieldClosure2 p)) (κ η r : ℝ) (X : GeometricPoint2 p Ω j κ) (P : StripData) (G : ProjectorGrading N (B → ℕ)) (τ : (B → ℕ) → B → ℝ)
  (L : StripLift X P η G τ r) (S S' : Ω.Sub Unit), S ≤ X.M P →
  (X.baseKernel P ≤ S → X.baseKernel P ≤ S' → S' ≤ X.M P → |ValuedLattice.rel S S' - ValuedLattice.rel (L.lift S) (L.lift S')| ≤ η ∧
    ValuedLattice.rel (L.lift (S ⊔ S')) (L.lift S ⊔ L.lift S') ≤ 2 * η) ∧
  (S' ≤ S → relativeDimension (L.lift S) - relativeDimension (L.lift S') ≤ relativeDimension S - relativeDimension S' + η)
def scaledStripInequalities : Prop := ∀ (b n : ℕ) (a e σ : ℝ) (P : StripData), StripScaleBounds b n a e σ → P = scaledStripData b n a e σ →
  80 * b ≤ P.Δ ∧ 8 * P.Δ ≤ P.N ∧ 2 * b * P.Δ = e * P.N ∧ 24 * P.N ≤ σ ∧ 3 * σ ≤ P.A ∧ 8 * b * (P.A * P.N) ≤ σ ^ 2 ∧
    1000 * b * n ≤ σ ∧ b * (P.R + P.Δ + 2) < σ ^ 3
def gaussianSliceBound : Prop := ∀ (B : Type) [Fintype B] (j : B → ℕ) (σ c w : ℝ) (T : Finset B), 0 < σ → 0 ≤ w → T.Nonempty →
  (gaussianProductMeasure j (σ ^ 2)).real {ω | c ≤ ∑ β ∈ T, (ω β).1 ∧ ∑ β ∈ T, (ω β).1 ≤ c + w} ≤ 2 / 5 * w / σ
def stripMassBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ) (P : StripData),
  (∀ l, dep l ≤ n) → StripScaleBounds (Fintype.card (CoordIndex dep)) n a e σ → P = scaledStripData (Fintype.card (CoordIndex dep)) n a e σ →
  ∃ v : ℝ, 2 * gaussianMassConstant dep n a e ≤ v ∧
    v ≤ (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real (P.boundedStrip ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}) ∧
    (∀ I : Finset (CoordIndex dep), (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real (P.boundedStrip ∩ {ω | ∀ β,
      P.y ω β - (if β ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) ≤ 3 * v) ∧
    (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ 1 / σ
def liftLevelSandwich : Prop := forallScaledSetups fun p _ ι _ _ _ _ _ e _ S _ P => S.X.baseKernel P ≤ S.X.exceptionalCell P ∧ S.X.exceptionalCell P ≤ S.X.M P ∧
  S.Z.G.sub2 {t | (1 + e) * P.N ≤ weightedCoordSum p 1 t} ≤ S.Z.L.lift (S.X.exceptionalCell P) ∧
  S.Z.L.lift (S.X.exceptionalCell P) ≤ S.Z.G.sub2 {t | (1 - e) * P.N ≤ weightedCoordSum p 1 t} ∧
  ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → S.Z.L.lift (constraintSubmodule S.X.toGeometricPoint2 P (.c ω γ)) ≤
    S.Z.G.sub2 {t | (γ - e) * P.N ≤ weightedCoordSum p (fun l => ω l) t ∨ (1 - e) * P.N ≤ weightedCoordSum p 1 t}
def pointLiftBound : Prop := forallScaledSetups fun _ _ _ _ _ _ _ _ _ σ S b P => ∀ z T (θ : ℝ), T.Nonempty →
  S.Z.transportModel (.t z T θ) ≤ S.Z.L.lift (constraintSubmodule S.X.toGeometricPoint2 P (.t z T θ)) ∧
    ValuedLattice.rel (S.Z.L.lift (constraintSubmodule S.X.toGeometricPoint2 P (.t z T θ))) (S.Z.transportModel (.t z T θ)) ≤ (18 / 5 * b + 3 / 4) / σ
def exprLiftBound : Prop := forallScaledSetups fun _ _ ι _ _ _ _ _ _ σ S b P => ∀ K : LatticeExpression (Constraint ι (ι → ℤ)), K.everyAtom AdmissibleLiftConstraint →
  (S.X.exceptionalCell P ≤ K.eval (constraintSubmodule S.X.toGeometricPoint2 P) ∧ K.eval (constraintSubmodule S.X.toGeometricPoint2 P) ≤ S.X.M P) ∧
  K.eval S.Z.transportModel ≤ S.Z.L.lift (K.eval (constraintSubmodule S.X.toGeometricPoint2 P)) ∧
    ValuedLattice.rel (S.Z.L.lift (K.eval (constraintSubmodule S.X.toGeometricPoint2 P))) (K.eval S.Z.transportModel) ≤ atomCount K * (5 * b / σ)
def kernelTailBound : Prop := forallScaledSetups fun p _ _ _ _ dep _ a _ σ S _ P => ∀ (I : Finset (CoordIndex dep)), ∀ β ∉ I,
  relativeDimension (S.Z.G.sub2 {t | ∀ β', scaledCoord2 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)} ⊓
           Sub.comapEnd (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤
    Real.exp (-(a - 1) ^ 2 / 4) * (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real (P.boundedStrip ∩ {ω | ∀ β',
      P.y ω β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Icc P.Δ (2 * P.Δ + 6)}) +
    (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
def boxKernelGap : Prop := forallScaledSetups fun _ _ _ _ _ dep n a e σ S b P => gaussianMassConstant dep n a e - 3 / 2 * b / σ ≤
  relativeDimension (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) - relativeDimension (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊)
def reductionVanishes : Prop := forallScaledSetups fun p _ ι _ _ dep _ _ e _ S _ P => ∀ (ρ : S.Z.Reduction2 ⌈P.N⌉₊) z
  (K : LatticeExpression (Constraint ι (ι → ℤ))) (U : S.Z.N.Sub Unit), K.everyAtom AdmissibleLiftConstraint → weightBelow p dep (PrimeFieldClosure2 p) 1 ((1 - e) * P.N) ≤
    exprSubmodule p dep P.N ((1 - e) * P.N) (K.map (tightenConstraint e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  U ≤ S.Z.G.sub2 {t | weightedCoordSum p 1 t ≤ 2 * e * P.N} → U.mapEnd (S.Z.ϱ (S.E z)) ≤ K.eval S.Z.transportModel →
  ∀ a : WittMultiIndex dep, dualIndexWeight p 1 a < (1 - e) * P.N → U.mapEnd (ρ.π a) = ⊥
def evalVanishingMembership : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) π E,
  WittDualityData p dep (PrimeFieldClosure2 p) π E → ∀ (N x : ℝ) (z : ι → ℤ) (ws : List (ι → ℤ)) (T : Finset ι), 0 < N → N ≤ p →
  (∀ F ∈ weightBelow p dep (PrimeFieldClosure2 p) 1 N, (∀ w ∈ ws, F ∈ translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) w) (indicatorWeight2 T) x) →
    ev (PrimeFieldClosure2 p) dep (integerWittPoint p (PrimeFieldClosure2 p) z) F = 0) →
  E z ∈ (⨆ w ∈ ws, (CoordinateModels.WittPolynomials.dualWeightLE p dep (PrimeFieldClosure2 p) (indicatorWeight2 T) x).map (LinearMap.mulLeft (PrimeFieldClosure2 p) (E w))) ⊔
    CoordinateModels.WittPolynomials.dualWeightGE p dep (PrimeFieldClosure2 p) 1 N
def upperLengthBound : Prop := forallScaledSetups fun p _ _ _ _ dep _ _ e σ S b P => ∀ z w ws T T' (x x' : ℝ), T.Nonempty → T ⊆ T' →
  (∀ F ∈ weightBelow p dep (PrimeFieldClosure2 p) 1 ((1 + e) * P.N), (∀ v ∈ w :: ws, F ∈ translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) v) (indicatorWeight2 T) (x * P.N)) →
    ev (PrimeFieldClosure2 p) dep (integerWittPoint p (PrimeFieldClosure2 p) z) F = 0) →
  ValuedLattice.rel (constraintSubmodule S.X.toGeometricPoint2 P (.t z T' x')) ((joinedThresholdExpr w ws T (x + x' + e)).eval (constraintSubmodule S.X.toGeometricPoint2 P)) ≤ 5 * b / σ
def lowerLengthBound : Prop := forallScaledSetups fun p _ ι _ _ dep n a e σ S b P => ∀ z T (x : ℝ) (K : LatticeExpression (Constraint ι (ι → ℤ))),
  T.Nonempty → e ≤ x → K.everyAtom AdmissibleLiftConstraint → weightBelow p dep (PrimeFieldClosure2 p) 1 ((1 - e) * P.N) ≤
    exprSubmodule p dep P.N ((1 - e) * P.N) (K.map (tightenConstraint e) ⊓ .atom (.t z Finset.univ (2 * e))) →
  gaussianMassConstant dep n a e - (atomCount K + 1) * (5 * b / σ) ≤
    ValuedLattice.rel (constraintSubmodule S.X.toGeometricPoint2 P (.t z T x)) (K.eval (constraintSubmodule S.X.toGeometricPoint2 P))
def unitDivisionExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (z : ι → ℤ)
  (F G : CoordPolynomial (PrimeFieldClosure2 p) dep) (x : ℝ), ev (PrimeFieldClosure2 p) dep (integerWittPoint p (PrimeFieldClosure2 p) z) F ≠ 0 →
  ∃ H ∈ weightAtMost p dep (PrimeFieldClosure2 p) 1 x, G - F * H ∈ translatedWeightAbove dep (PrimeFieldClosure2 p) (integerWittPoint p (PrimeFieldClosure2 p) z) (indicatorWeight2 Finset.univ) x
def congruentPullback : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι V : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (N e : ℝ)
  (y y' : V → ι → ℤ) (K : LatticeExpression (Constraint ι V)), (∀ v l, y v l ≡ y' v l [ZMOD (p : ℤ) ^ dep l]) →
  ∀ F ∈ ConstantTuple2.expressionSubmodule p dep ((1 - e) * N) y K,
    F.1 ∈ exprSubmodule p dep N ((1 - e) * N) (((K.map (contractAtom e)).map (G.mapConstraint y')).map (tightenConstraint e))
def parameterBounds : Prop := ∀ (ι : Type) [Fintype ι] (dep : ι → ℕ) (n c E : ℕ) (a b F : ℝ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → Fintype.card ι ≤ c → 4 ≤ E → a = logRadius (c * n) → b = Fintype.card (CoordIndex dep) →
  F = auxiliaryHeight c n E → 3 ≤ a ∧ 6 * b ≤ Real.exp ((a - 1) ^ 2 / 4) ∧ 2 ≤ F * gaussianMassConstant dep n a (1 / E) ∧
    320 * b ^ 3 * n * a * E ^ 2 ≤ F

def approxToCoarseLift : Prop := approxLiftExists → translateRespectsGrading → eventuallyCoarseLift
def scaleToStripMass : Prop := scaledStripInequalities → stripMassBounds
def scaleToSandwich : Prop := scaledStripInequalities → liftLevelSandwich
def pointBoundReduction : Prop := scaledStripInequalities → gradingShiftUnit → liftDistortionBound → gaussianSliceBound → liftLevelSandwich → pointLiftBound
def exprBoundReduction : Prop := scaledStripInequalities → liftDistortionBound → liftLevelSandwich → pointLiftBound → exprLiftBound
def kernelTailReduction : Prop := scaledStripInequalities → liftDistortionBound → kernelTailBound
def boxGapReduction : Prop := scaledStripInequalities → stripMassBounds → kernelTailBound → boxKernelGap
def vanishingReduction : Prop := scaledStripInequalities → liftLevelSandwich → reductionVanishes
def upperLengthReduction : Prop :=
  scaledStripInequalities → gradingShiftUnit → liftDistortionBound → liftLevelSandwich → pointLiftBound → exprLiftBound → evalVanishingMembership → upperLengthBound
def lowerLengthReduction : Prop := scaledStripInequalities → gradingShiftUnit → liftDistortionBound → liftLevelSandwich → reductionExists → pointLiftBound → exprLiftBound →
  boxKernelGap → reductionVanishes → lowerLengthBound
def finalGlueReduction : Prop := scaledStripInequalities → tailPointExists → eventuallyCoarseLift → wittLiftExists → upperLengthBound →
  lowerLengthBound → unitDivisionExists → congruentPullback → parameterBounds → AuxiliaryEstimate auxiliaryHeight

theorem assembleLocalEstimate (interp : tailPointExists) (hApproxLift : approxLiftExists) (trace : translateRespectsGrading) (hApproxToCoarse : approxToCoarseLift)
    (cells : wittLiftExists) (shift : gradingShiftUnit) (res : reductionExists) (len : liftDistortionBound) (scale : scaledStripInequalities)
    (hGaussianSlice : gaussianSliceBound) (box : scaleToStripMass) (hScaleToSandwich : scaleToSandwich) (hPointReduction : pointBoundReduction) (word : exprBoundReduction)
    (block : kernelTailReduction) (kernel : boxGapReduction) (hVanishingReduction : vanishingReduction) (point : evalVanishingMembership)
    (upper : upperLengthReduction) (lower : lowerLengthReduction) (unit : unitDivisionExists) (hCongruentPullback : congruentPullback) (bound : parameterBounds)
    (glue : finalGlueReduction) : AuxiliaryEstimate auxiliaryHeight :=
  have hf := hScaleToSandwich scale
  have hn := hPointReduction scale shift len hGaussianSlice hf
  have hw := word scale len hf hn
  glue scale interp (hApproxToCoarse hApproxLift trace) cells (upper scale shift len hf hn hw point)
    (lower scale shift len hf res hn hw (kernel scale (box scale) (block scale len)) (hVanishingReduction scale hf)) unit hCongruentPullback bound

end ArithmeticCore.PrimeBounds
