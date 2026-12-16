/- Reading edition
Define rational lift conditions for integer inputs, boxes and coordinates. The
prime shift condition asks for one coordinate and rational lift per system that
work for most good primes. The box degree bound is affine in the radius.
-/

module

public import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A) (n C₀ : ℕ)

def HasBoundedInputLifts (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (V : SampleDomain → ℤ), HasUniformPrimePowerApproximations s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.budget n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ GoodApprox 𝒮 (s.invLogPow a) (s.invLogPow a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev BudgetBox (s : Sc) (n C₀ j : ℕ) := Box (s.budget n C₀ (ex n j + 1)) (s.budget n C₀ (ex n j))
structure OffCoordinateLift {s : Sc} (𝒮 : StructuralData A n C₀ s) {j : ℕ} (B : BudgetBox s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : GoodApprox 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lift2 B.Y)
  off : ∃ I, SupportedOn I G ∧ digitIndex (s.budget n C₀ (ex n j + 1)) B.firstIndex ∉ I
structure RationalLiftState {s : Sc} (𝒮 : StructuralData A n C₀ s) {j : ℕ} (B : BudgetBox s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistLeInvLamSq : dist y (stabilizerProj B.X y) ≤ s.invLambdaPow 2
  shadow : ForMostGoodPrimes ε fun p => ∃ yo, TowerApproxBounds (𝒮 p).T j (ε * s.lam) yo ∧ IsBoundedBy (yo B.X) R ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (yo B.X)) ≤ ε * s.lam
def ApproxBoxInvariance {s : Sc} {j : ℕ} (B : BudgetBox s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  ForMostGoodPrimes ς fun p : PrimeInDyadicInterval C₀ s.J => dist (B.g p.1 • (A.reduceFiltration p.1 y ⊞₂ upperScaleNN s.etaOfScale s.lam • A.reduceFiltration p.1 G))
    (A.reduceFiltration p.1 y ⊞₂ upperScaleNN s.etaOfScale s.lam • A.reduceFiltration p.1 G) ≤ e
variable (n C₀)
def HasRationalPrimeShiftApproximation (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ ForMostGoodPrimes (s.invLogPow a) fun p => ∃ yo, TowerApproxBounds (𝒮 p).T j (s.invLogPow a * s.lam) yo ∧
    ApproxPrimeShift (𝒮 p).T s j (s.invLogPow a * s.lam) (s.budget n C₀ (ex n j)) yo ∧
    dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (yo (coord2 (s.budget n C₀ (ex n j + 1)) l))) ≤ s.invLogPow a * s.lam
def HasUniformCoordinateApproximation (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ ForMostGoodPrimes (s.invLogPow a) fun p => ∃ yh, TowerSandwichBounds (𝒮 p).T j (s.invLogPow a * s.lam) yh ∧
    ∀ E, PrimePowerApproximation s E (lift2 (coord2 (s.budget n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (yh E)) ≤ s.invLogPow a * s.lam
def HasLevelCoordinateLift (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    GoodApprox 𝒮 (s.invLogPow a) (s.invLogPow a * s.lam) y (fun p => (𝒮 p).T.q j) (lift2 (coord2 (s.budget n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def HasBoxLawLifts {s : Sc} (𝒮 : StructuralData A n C₀ s) (x : ∀ p : PrimeInDyadicInterval C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, BoxLaw s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ GoodApprox 𝒮 ε ε y x L
def Sc.degreeSlope (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.etaOfScale s.lam * windowLogWidth s.etaOfScale
variable (n C₀)
def HasLinearBoxLiftBound (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (z : ℝ), 10 * s.logSizeBound n C₀ ≤ z →
  z ≤ C₁ * s.J → HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z (s.invLogPow a) (s.degreeSlope * j * z + s.lam ^ c)

end AuxiliaryTheory.PrimeCoordinates
