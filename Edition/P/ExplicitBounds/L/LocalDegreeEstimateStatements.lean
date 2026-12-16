/- Reading edition
Defines adjustedDegree3, adjustedFiltrationDegree, joinDefectAway and busemannGramGap,
packaging ten renaming, metric, filtration, shifted-relation and Busemann bounds.
-/

import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
import P.Auxiliary.G.GridConvolutionPrimeCorrection
import P.Auxiliary.E.EventuallyValuationPairingLowerBound
import P.Auxiliary.E.EvaluationBoundsFromPrimeValuations
import P.Auxiliary.H.HasseDerivativeJetBounds
import P.PrimeCoordinates.F.FixedConeProjectionsAndRenamingAverages
import P.Auxiliary.W.WindowSplittingOfStepFiltrations
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts
import P.ExplicitBounds.L.LatticeReductionEstimateStatements

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithBounds.LocalDegreeBounds
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A)

def adjustedDegree3 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ :=
  d.deg T + Real.log q * A.localHeight q T n

def adjustedFiltrationDegree (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ :=
  d.D y - Real.log q * (A.pl q).b y n

def joinDefectAway (A : ArithmeticModel) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  LatticeReductionBounds.totalJoinDefect A U U' - Real.log q * A.localJoinDefect q U U'

def supportDefectBound {k : ℕ} (E : IntegralSupportData A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.eval2 (0, 1)) + 186 * (E.totalRadius : ℝ) ^ 2 * Real.log (2 * E.H * E.totalRadius)

abbrev renameSubobject (A : ArithmeticModel) (g : finiteRenamingGroup CoordSlot) (T : A.M.Sub Unit) : A.M.Sub Unit :=
  (A.act.hom g).app Unit T

def busemannGramGap {A : ArithmeticModel} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).centeredLift x) - pairing2 x.centerByFirstMoment z.centerByFirstMoment

def SupportStepBound : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (k : ℕ) (E : IntegralSupportData A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
    (u : ℤ) ∣ s → E.IsAdapted (0, 1) → E.IsAdapted ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * LatticeReductionBounds.shiftedRelation A u G ((E.eval2 (0, 1)).step a) ((E.eval2 ((s : ℚ), 1)).step ((a : ℝ) -
          G * k)) ≤
        supportDefectBound d E

def RenamingInvariance2 : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (g : finiteRenamingGroup CoordSlot) (n : A.X q),
    (∀ T, A.localHeight q (renameSubobject A g T) (g • n) = A.localHeight q T n) ∧
    (∀ T, A.Generated T → adjustedDegree3 d q (g • n) (renameSubobject A g T) = adjustedDegree3 d q n T) ∧
    (∀ y, A.isFiniteBasic y → adjustedFiltrationDegree d q (g • n) (A.toEquivariantModel.actOn g y) = adjustedFiltrationDegree d q n y) ∧
    ∀ y z, A.localBoxDefect q (A.toEquivariantModel.actOn g y) (A.toEquivariantModel.actOn g z) = A.localBoxDefect q y z

def LocalLipschitzBounds : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).relativeVolume n = 0 →
    (A.pl q).relativeVolume n' = 0 →
    (∀ T, |adjustedDegree3 d q n T - adjustedDegree3 d q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |adjustedFiltrationDegree d q n y - adjustedFiltrationDegree d q n' y| ≤ Real.log q * (norm2 y.centerByFirstMoment * dist n n')) ∧
    (∀ S T : A.M.Sub Unit, |A.localHeight q S n - A.localHeight q T n| ≤ √(ValuedLattice.dist2 S T) * dist n IntegrableChain.o) ∧
    (∀ y, A.isFiniteBasic y → -adjustedFiltrationDegree d q n y ≤ Real.log q * dist n IntegrableChain.o * norm2 y.centerByFirstMoment) ∧
    ∀ y w : A.M.F, adjustedFiltrationDegree d q ((A.pl q).centeredLift w) y ≤ d.D y - Real.log q * pairing2 y.centerByFirstMoment w.centerByFirstMoment

def IndicatorAndBoxSumBounds : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q), (A.pl q).relativeVolume n = 0 →
    (∀ (T : A.M.Sub Unit) (c : ℝ≥0),
      adjustedFiltrationDegree d q n (c • Filtration2.indicator2 T) = -(c * adjustedDegree3 d q n T)) ∧
    ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.BoxDefectLowerBound C → 1 ≤ R → A.isFiniteBasic y → A.isFiniteBasic z → LocalModels.IsIntegerStep y R →
      LocalModels.IsIntegerStep z R →
      adjustedFiltrationDegree d q n (y ⊞₂ z) ≤
        adjustedFiltrationDegree d q n y + adjustedFiltrationDegree d q n z + C * R * Real.log (2 * R)

def AdjustedDegreeJoinMeetBound : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q)
    (S T : A.M.Sub Unit), A.Generated S → A.Generated T → 0 ≤ joinDefectAway A q S T ∧
    adjustedDegree3 d q n S + adjustedDegree3 d q n T + joinDefectAway A q S T ≤
      adjustedDegree3 d q n (S ⊔ T) + adjustedDegree3 d q n (S ⊓ T) + 4

def IntervalRemovalBounds : Prop :=
  ∀ (A : ArithmeticModel) (d : DegreeTheory A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
    (A.pl q).relativeVolume n = 0 → A.isFiniteBasic y → LocalModels.IsIntegerStep y R → 0 < L →
    A.isFiniteBasic (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) ∧
    LocalModels.IsIntegerStep (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
    d.D (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
    norm2 (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y).centerByFirstMoment ≤ norm2 y.centerByFirstMoment ∧
    (∀ P, A.reduceFiltration P (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) =
      GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) (A.reduceFiltration P y)) ∧ ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
      adjustedFiltrationDegree d q n (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) - adjustedFiltrationDegree d q n y ≤
        L * adjustedDegree3 d q n (y.step c)

def ShiftedRelationBounds : Prop :=
  ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.Generated U → A.Generated U' →
    (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → LatticeReductionBounds.shiftedRelation A m φ U U' ≤ LatticeReductionBounds.shiftedRelation
        A m φ' U U') ∧
    (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m → LatticeReductionBounds.shiftedRelation A m φ (U ⊔
        U') V ≤
          LatticeReductionBounds.shiftedRelation A m φ U V + LatticeReductionBounds.shiftedRelation A m φ U' V + joinDefectAway A q U
              U' ∧
        LatticeReductionBounds.shiftedRelation A m φ V (U ⊓ U') ≤
          LatticeReductionBounds.shiftedRelation A m φ V U + LatticeReductionBounds.shiftedRelation A m φ V U' + joinDefectAway A q U
              U') ∧
    ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
      Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
      ∑ f, (Real.log (m f) * φ f * ValuedLattice.rel U U' - LatticeReductionBounds.shiftedRelation A (m f) (φ f) U U') ≤
        joinDefectAway A q U U'

def ShiftedRelationInvariance : Prop :=
  ∀ (A : ArithmeticModel) (g : finiteRenamingGroup CoordSlot) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
    LatticeReductionBounds.shiftedRelation A m φ (renameSubobject A g U) (renameSubobject A g U') = LatticeReductionBounds.shiftedRelation
        A m φ U U'

def BusemannBoxSumLowerBound : Prop :=
  ∀ (A : ArithmeticModel) (q : Nat.Primes) (x Θ T : A.M.F),
    (A.pl q).b T ((A.pl q).centeredLift x) + pairing2 T.centerByFirstMoment Θ.centerByFirstMoment - norm2 T.centerByFirstMoment * √(2 * busemannGramGap q Θ x) ≤
      (A.pl q).b T ((A.pl q).centeredLift (x ⊞₂ Θ))

def ScaledBusemannGapBound : Prop :=
  ∀ (A : ArithmeticModel) (_ : DegreeTheory A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ)
    (m : ℝ≥0), A.isFiniteBasic w → A.isFiniteBasic Θ → LocalModels.IsIntegerStep w R → LocalModels.IsIntegerStep Θ R → 0 < N →
    busemannGramGap q (m • Θ) (m • w) ≤ m * (A.localBoxDefect q ((N : ℝ≥0) • w) Θ + m * norm2 Θ.centerByFirstMoment ^ 2 / (2 * N))

structure LocalDegreeEstimates : Prop where
  supportStepBound : SupportStepBound
  action_property : RenamingInvariance2
  lipschitz : LocalLipschitzBounds
  boxSum : IndicatorAndBoxSumBounds
  adjustedDegreeJoinMeetBound : AdjustedDegreeJoinMeetBound
  interval_removal_bounds : IntervalRemovalBounds
  shiftedRelation : ShiftedRelationBounds
  shifted_relation_invariance : ShiftedRelationInvariance
  busemannBoxSumLowerBound : BusemannBoxSumLowerBound
  busemannGramGap : ScaledBusemannGapBound

end ArithBounds.LocalDegreeBounds
