/- Reading edition
Specifies bounds for local heights and filtration values under group actions, scaling, box
sums, and interval transformations, together with inequalities involving the Busemann Gram
gap.
-/

import P.NumberFields.B.BoxTwistAndLengthLaws

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

def LocalValueInvariance : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (g : finiteRenamingGroup) (n : A.X q),
      (∀ T, A.Generated T → A.constrainedValue q (g • n) (A.actOnSub g T) = A.constrainedValue q n T) ∧
    ∀ y, A.isFiniteBasic y → A.localFiltrationValue q (g • n) (g • y) = A.localFiltrationValue q n y

def LocalContinuityBounds : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (n n' : A.X q), (A.bracket2 q).relativeVolume n = 0 → (A.bracket2 q).relativeVolume n' = 0 →
    (∀ T, |A.constrainedValue q n T - A.constrainedValue q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.localFiltrationValue q n y - A.localFiltrationValue q n' y| ≤ Real.log q * (norm2 y.centerByFirstMoment * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.localHeight q S n - A.B.localHeight q T n| ≤ √(ValuedLattice.dist2 S T) * dist n IntegrableChain.o

def LocalValueScaledIndicator : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.bracket2 q).relativeVolume n = 0 →
    A.localFiltrationValue q n (x • Filtration2.indicator2 T) = -(x * A.constrainedValue q n T)

def LocalValueBoxSumUpperBound : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.bracket2 q).relativeVolume n = 0 → 1 ≤ R →
      A.isFiniteBasic y →
    A.isFiniteBasic z → LocalModels.IsIntegerStep y R → LocalModels.IsIntegerStep z R →
    A.localFiltrationValue q n (y ⊞₂ z) ≤ A.localFiltrationValue q n y + A.localFiltrationValue q n z + 2000 * R * Real.log (2 * R)

def ConstrainedValueJoinDefectBound : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.Generated S → A.Generated T → 0 ≤
      A.B.joinDefectAwayFrom q S T ∧
    A.constrainedValue q n S + A.constrainedValue q n T + A.B.joinDefectAwayFrom q S T ≤ A.constrainedValue q n (S ⊔ T) + A.constrainedValue q n (S ⊓ T) + 4

def IntervalFiltrationValueBound : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.bracket2 q).relativeVolume n = 0 →
      A.isFiniteBasic y →
    LocalModels.IsIntegerStep y R → 0 < L → A.AdmissibleData (R + L) (A.D y) (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) ∧
    norm2 (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y).centerByFirstMoment ≤ norm2 y.centerByFirstMoment ∧
    (∀ P, A.reduceFiltration P (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) =
        GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) (A.reduceFiltration P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.localFiltrationValue q n (GrowthScaleModels.UnitIntervalModel.outerFold (a : ℝ) (L : ℝ≥0) y) - A.localFiltrationValue q n y ≤ L * A.constrainedValue q n (y.step l)

def BusemannBoxSumLowerBound2 : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (x Θ T : A.M.F), (A.bracket2 q).b T ((A.bracket2 q).centeredLift x) + pairing2 T.centerByFirstMoment Θ.centerByFirstMoment -
    norm2 T.centerByFirstMoment * √(2 * A.B.localPairingDefect q Θ x) ≤ (A.bracket2 q).b T ((A.bracket2 q).centeredLift (x ⊞₂ Θ))

def ScaledBusemannGramGapBound : Prop :=
  ∀ (A : LocalExpansionData) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.isFiniteBasic w → A.isFiniteBasic Θ →
      LocalModels.IsIntegerStep w R →
    LocalModels.IsIntegerStep Θ R → 0 < N →
    A.B.localPairingDefect q (m • Θ) (m • w) ≤ m *
        (A.B.mapVector q ((N : ℝ≥0) • w) Θ + m * norm2 Θ.centerByFirstMoment ^ 2 / (2 * N))

end ArithmeticCore.NumberFields.BoxEstimates
