/- Reading edition
Specify the coordinate and frame estimates required to build a prime system. For
J¹⁰ ≤ p ≤ 2J¹⁰ the setup compares two prime-power combinations on a geometric grid.
-/

import P.Arithmetic.S.ScaleApproximationCertificates
import P.ExplicitBounds.C.CoordinateUpdateGramBounds
import P.ExplicitBounds.P.PrimeFrameEstimateParameters
import P.ExplicitBounds.P.PrimeWindowCounting

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.ScaleApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
    AuxiliaryTheory.GrowthScaleModels.ScaleAssembly MetricCone

structure Setup2 {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  t : ℝ
  hA : d.DegreeEstimates c₀
  explicitBounds : ArithBounds.LargeScaleConditions n b C c₀ J t
  ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  scaleHyp : ScaleHypotheses d b C J t (geometricGrid (1 / 2) (etaOfScale t) (t ^ b)) ζ
  frameApproximation : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    CoordinateModels.FrameApproximation.FrameApproximationData (etaOfScale t) (geometricGrid (1 / 2) (etaOfScale t)
        (t ^ b)) (ceilScalePow b t) (ζ' P) (ζ P)

def Setup2.Λ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) : Finset ℝ :=
    geometricGrid (1 / 2) (etaOfScale W.t) (W.t ^ W.b)

def centeredCoordinateCertificates : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (badLocus : Finset ℕ) (err : Nat.Primes → ℝ),
    (A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y ⌊W.t ^ (W.b + 5)⌋₊) ∧
        ApproxCertificate d W.c₀ W.b W.C W.J W.t (quadraticScaleSum W.t W.Λ) W.ζ j z
        (PrimeCoordinates.centeredCoord z 0) y badLocus err

def scaleMomentBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n),
  ((ceilScalePow W.b W.t : ℕ) : ℝ) ^ 2 / 3 ≤ quadraticScaleSum W.t W.Λ ∧ quadraticScaleSum W.t W.Λ ≤
      CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ∧
  CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * quadraticScaleSum W.t W.Λ ∧
  CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ ≤ 2 / 5 * ((ceilScalePow W.b W.t : ℕ) : ℝ) ^ 2

namespace Setup2
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n)
def stepRadius : ℕ := ⌊W.t ^ (W.b + 5)⌋₊
def relativeDegreeError : ℝ := 3 / √W.t
def additiveDegreeError : ℝ := 2 * W.t ^ 2 * (W.t ^ (W.b + W.C) + 2 * W.c₀ * W.t ^ (2 * W.b + 10))
def reductionError : ℝ := 2 * W.t ^ 2 * (3 + 2 * W.t ^ (W.b - 5))
def frameDistanceFactor : ℝ := √(2 * n) * etaOfScale W.t * (ceilScalePow W.b W.t : ℝ)
def coordinateGramError (k : ℕ) (s : ℝ) : ℝ := etaOfScale W.t * (n * quadraticScaleSum W.t W.Λ) +
  2 * n * k * (2 + 2 * n + n * s) * (W.Λ.card + 1) ^ 2 * (ceilScalePow W.b W.t : ℝ) ^ 2 / ⌈W.J ^ 10⌉₊
end Setup2

def centeredCoordinateApproximation : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) (j : Fin n) (z : ℝ),
  W.t ^ 2 ≤ z → z ≤ 2 * W.J → ∃ (y : A.M.F) (B : Finset Nat.Primes),
    A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y W.stepRadius ∧ d.D y ≤ (1 + W.relativeDegreeError) * ((j :
        ℕ) + 1) * quadraticScaleSum W.t W.Λ * z + W.additiveDegreeError ∧
    (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primeCountDyadicTen W.J + 2 * W.J ^ 4 ∧
    ∀ P ∈ ArithBounds.scalePrimes W.J, P ∉ B → ∃ E, ArithBounds.NondegenerateModApprox ((P : ℕ) ^ n) (fun _ : Unit =>
        PrimeCoordinates.centeredCoord z 0) E (W.J⁻¹ ^ 4) ∧
      dist (A.reduceFiltration P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.reductionError
def certificateToCoordinateApprox : Prop := centeredCoordinateCertificates → centeredCoordinateApproximation

def coordinateUpdateBounds : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n),
  (∀ P ∈ ArithBounds.scalePrimes W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    CoordinateUpdateGramBound (W.ζ P) (quadraticScaleSum W.t W.Λ) α γ a k (W.coordinateGramError k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.J → 0 ≤ s → s ≤ W.J →
    0 ≤ W.coordinateGramError k s ∧ W.coordinateGramError k s ≤ n * ((ceilScalePow W.b W.t : ℕ) : ℝ) ^ 2 / (2 * W.t ^ 2)
def coordinateUpdateReduction : Prop := ArithBounds.GramBoundGeneric → coordinateUpdateBounds

def primeFrameProperties : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n),
    ∀ P ∈ ArithBounds.scalePrimes W.J,
  PrimePowerCombinationLaws (W.ζ P) (quadraticScaleSum W.t W.Λ) (linearBudget W.t W.Λ) (ceilScalePow W.b W.t) ∧
  CoordinateModels.IsAdmissibleZeta (W.ζ' P) (CoordinateModels.intervalFirstMomentSum (etaOfScale W.t) W.Λ) ∧
  (∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Uniform2 (fun ω α => E α ω) → dist (W.ζ' P E a) (W.ζ P E a) ≤ W.frameDistanceFactor * ∑ q, (a q : ℝ)) ∧
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    Uniform2 (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

def goodSystemExistence : Prop := ∀ {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (W : Setup2 d n) (𝔖 : Finset ℝ),
  (∀ z ∈ 𝔖, W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J) → 100 * (n : ℝ) * 𝔖.card ≤ W.t ^ 3 →
  ∃ S : ArithBounds.PrimeFrameData d n, ArithBounds.PrimeFrameScaleBounds S W.b W.J W.t ∧ S.sizes = 𝔖 ∧
      S.degreeEstimateConstant = W.c₀ ∧ S.primePowerCombination = W.ζ ∧ S.admissibleFamily = W.ζ'

def goodSystemAssembly : Prop := ArithBounds.PrimeWindowAvoidsSmallSet → centeredCoordinateApproximation →
    coordinateUpdateBounds → primeFrameProperties → scaleMomentBounds → goodSystemExistence

end ArithmeticCore.E.ScaleApproximation
