/- Reading edition
Defines estimates for evaluation defects, shifted relations, local filtration values,
renaming invariance, join defects, and the effect of removing an interval of filtration
steps.
-/

import P.Arithmetic.L.LocalArithmeticValues

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.IsAdmissibleZeta
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

def TotalLocalDefectLogSumBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k), E.IsAdapted (0, 1) → ∀ s :
    Finset Nat.Primes,
  ∑ ℓ ∈ s, EvaluationDefects.totalLocalDefect E ℓ * Real.log ℓ ≤ totalLocalDefectBound d E

def SectionsLeTranslatedSymPowTensor : Prop := ∀ (A : ArithmeticModel) (k : ℕ) (E : IntegralSupportData A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.IsAdapted ((s : ℚ), 1) →
  E.sectionSpace (j + 1) ≤ integerMatrixImage (LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1))
    (LocalModels.productSub fun i : Fin (j + 1) => (E.eval2 ((s : ℚ), 1)).step ((E.totalRadius : ℝ) - j - (i : ℕ) * k))

def ValuativeCertificate : Prop := ∀ (A : ArithmeticModel) (k : ℕ) (E : IntegralSupportData A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k →
    s ≠ 0 → u ∣ s →
  E.IsAdapted (0, 1) → E.IsAdapted ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.placeImage ℓ ((E.eval2 (0, 1)).step ((E.totalRadius : ℝ) - j)))
    ((A.pl ℓ).T.joinShiftedUnit ((G : ℝ) * padicValInt ℓ u)
        (A.placeImage ℓ ((E.eval2 ((s : ℚ), 1)).step ((E.totalRadius : ℝ) - j - G * k)))) ≤
    A.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSpace (j + 1))

def growthStatement : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ),
    2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.IsAdapted (0, 1) → E.IsAdapted ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * Preliminaries.weightedShiftedRelation A u G ((E.eval2 (0, 1)).step a)
        ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ totalLocalDefectBound d E

def RenamingInvariance3 : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (n : A.X q),
  (∀ T, A.localHeight q (actOnSub A g T) (g • n) = A.localHeight q T n) ∧
      (∀ T, A.Generated T → constrainedValue d q (g • n) (actOnSub A g T) = constrainedValue d q n T) ∧
  (∀ y, A.isFiniteBasic y → localFiltrationValue d q (g • n) (A.toEquivariantModel.actOn g y) = localFiltrationValue d q n y) ∧
  ∀ y z, A.localBoxDefect q (A.toEquivariantModel.actOn g y) (A.toEquivariantModel.actOn g z) = A.localBoxDefect q y z

def ConstrainedValueMetricBounds : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).relativeVolume n = 0 →
    (A.pl q).relativeVolume n' = 0 →
  (∀ T, |constrainedValue d q n T - constrainedValue d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |localFiltrationValue d q n y - localFiltrationValue d q n' y| ≤ Real.log q * (norm2 y.centerByFirstMoment * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.localHeight q S n - A.localHeight q T n| ≤ √(ValuedLattice.dist2 S T) * dist n IntegrableChain.o) ∧
  (∀ y, A.isFiniteBasic y → -localFiltrationValue d q n y ≤ Real.log q * dist n IntegrableChain.o * norm2 y.centerByFirstMoment) ∧
  ∀ y w : A.M.F, localFiltrationValue d q ((A.pl q).centeredLift w) y ≤ d.D y - Real.log q * pairing2 y.centerByFirstMoment w.centerByFirstMoment

def hBetaLe5 : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q), (A.pl q).relativeVolume n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), localFiltrationValue d q n (c • Filtration2.indicator2 T) = -(c * constrainedValue d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.BoxDefectLowerBound C → 1 ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y R →
      LocalModels.IsIntegerStep z R →
    localFiltrationValue d q n (y ⊞₂ z) ≤ localFiltrationValue d q n y + localFiltrationValue d q n z + C * R * Real.log (2 * R)

def ConstrainedValueSupermodularityBound : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit),
    A.Generated S → A.Generated T →
  0 ≤ joinDefectAwayFrom A q S T ∧ constrainedValue d q n S + constrainedValue d q n T + joinDefectAwayFrom A q S T ≤
      constrainedValue d q n (S ⊔ T) + constrainedValue d q n (S ⊓ T) + 4

def IntegerStepCompressionEstimate : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ)
    (a : ℤ),
  (A.pl q).relativeVolume n = 0 → A.isFiniteBasic y → LocalModels.IsIntegerStep y R → 0 < L →
  A.isFiniteBasic (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) ∧
      LocalModels.IsIntegerStep (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
      norm2 (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y).centerByFirstMoment ≤ norm2 y.centerByFirstMoment ∧
  (∀ P, A.reduceFiltration P (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) =
      GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) (A.reduceFiltration P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    localFiltrationValue d q n (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) - localFiltrationValue d q n y ≤ L * constrainedValue d q n (y.step c)

def relationAxioms : Prop := ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.Generated U →
    A.Generated U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → Preliminaries.weightedShiftedRelation A m φ U U' ≤ Preliminaries.weightedShiftedRelation A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    Preliminaries.weightedShiftedRelation A m φ (U ⊔ U') V ≤ Preliminaries.weightedShiftedRelation A m φ U V + Preliminaries.weightedShiftedRelation A m φ U' V + joinDefectAwayFrom A
        q U U' ∧
    Preliminaries.weightedShiftedRelation A m φ V (U ⊓ U') ≤ Preliminaries.weightedShiftedRelation A m φ V U + Preliminaries.weightedShiftedRelation A m φ V U' + joinDefectAwayFrom A
        q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * ValuedLattice.rel U U' - Preliminaries.weightedShiftedRelation A (m f) (φ f) U U') ≤
        joinDefectAwayFrom A q U U'

end ArithmeticCore.E.IsAdmissibleZeta
