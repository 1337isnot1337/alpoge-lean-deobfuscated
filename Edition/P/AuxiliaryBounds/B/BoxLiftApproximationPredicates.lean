/- Reading edition
Defines eventual approximation predicates over scale filters, asserting that level
functions on coordinate boxes admit rational points whose reductions modulo most good
primes lie close to the lifted values.
-/

module

public import P.AuxiliaryBounds.G.GoodApproximationTransferLemmas

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (BoxLaw IsBoundedBy IsRat ForMostGoodPrimes)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A) (n C₀ : ℕ)

def BoundedGrowthApproximation (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter,
  ∀ (𝒮 : StructuralData A n C₀ s) (V : SampleDomain → ℤ), SizeParams s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.basePowAddTwo n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧
    ApproximatesForMostGoodPrimes 𝒮 (s.invLogPow a) (s.invLogPow a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev BudgetBox (s : Sc) (n C₀ j : ℕ) := Box (s.basePowAddTwo n C₀ (ex n j + 1)) (s.basePowAddTwo n C₀ (ex n j))
structure OffCoordinateLift {s : Sc} (𝒮 : StructuralData A n C₀ s) {j : ℕ} (B : BudgetBox s n C₀ j) (G : A.M.F)
    (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : ApproximatesForMostGoodPrimes 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lift2 B.Y)
  off : ∃ I, SupportedOn I G ∧ digitIndex (s.basePowAddTwo n C₀ (ex n j + 1)) B.firstIndex ∉ I
structure SumProductState {s : Sc} (𝒮 : StructuralData A n C₀ s) {j : ℕ} (B : BudgetBox s n C₀ j) (y : A.M.F)
    (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistLe37 : dist y (stabilizerProj B.X y) ≤ s.invLambdaPow 2
  shadow : ForMostGoodPrimes ε fun p => ∃ yo, IsShiftCompatible (𝒮 p).T j (ε * s.lam) yo ∧ IsBoundedBy (yo B.X) R ∧
    dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo B.X)) ≤ ε * s.lam
def HasLabelSymmetry {s : Sc} {j : ℕ} (B : BudgetBox s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  ForMostGoodPrimes ς fun p : PowerOfTwoConstraints C₀ s.J =>
    dist (B.g p.1 • (A.restrictValue p.1 y ⊞₂ hiNNReal s.etaOfScale s.lam • A.restrictValue p.1 G))
      (A.restrictValue p.1 y ⊞₂ hiNNReal s.etaOfScale s.lam • A.restrictValue p.1 G) ≤ e
variable (n C₀)
def CoordinateShiftApproximation (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ ForMostGoodPrimes (s.invLogPow a) fun p =>
    ∃ yo, IsShiftCompatible (𝒮 p).T j (s.invLogPow a * s.lam) yo ∧
    PrimePowerShiftStability (𝒮 p).T s j (s.invLogPow a * s.lam) (s.basePowAddTwo n C₀ (ex n j)) yo ∧
    dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo (coord2 (s.basePowAddTwo n C₀ (ex n j + 1)) l))) ≤
      s.invLogPow a * s.lam
def PrimePowerShiftApproximation (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ ForMostGoodPrimes (s.invLogPow a) fun p =>
    ∃ yh, ApproximateGrowthBounds (𝒮 p).T j (s.invLogPow a * s.lam) yh ∧
    ∀ E, PrimePowerApproximation s E (lift2 (coord2 (s.basePowAddTwo n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yh E)) ≤ s.invLogPow a * s.lam
def FourPointHypotheses (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    ApproximatesForMostGoodPrimes 𝒮 (s.invLogPow a) (s.invLogPow a * s.lam) y (fun p => (𝒮 p).T.q j)
      (lift2 (coord2 (s.basePowAddTwo n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def BoxLawApproximation {s : Sc} (𝒮 : StructuralData A n C₀ s)
    (x : ∀ p : PowerOfTwoConstraints C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, BoxLaw s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ ApproximatesForMostGoodPrimes 𝒮 ε ε y x L
def Sc.growthSlope (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.etaOfScale s.lam * logWindowWidth s.etaOfScale
variable (n C₀)
def GrowthBoxApproximationBound (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter,
  ∀ (𝒮 : StructuralData A n C₀ s) (z : ℝ), 10 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J →
  BoxLawApproximation d 𝒮 (fun p => (𝒮 p).T.G j) z (s.invLogPow a) (s.growthSlope * j * z + s.lam ^ c)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
