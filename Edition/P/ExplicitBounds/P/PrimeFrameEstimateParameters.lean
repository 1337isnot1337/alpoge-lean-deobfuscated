/- Reading edition
The scale bounds require at least J⁹/2 candidate primes between J¹⁰ and 2J¹⁰. For each size
and level, one global lift approximates the prescribed combination at every candidate prime.
-/

import P.ExplicitBounds.I.IntegerRandomFamilyApproximations
import P.ExplicitBounds.E.ExplicitScaleAndFrameErrorData
import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
import P.Auxiliary.D.DisjointPrimeBlocksWithBoundedLog
import P.Auxiliary.Z.ZetaSingletonAndTruncationLemmas
import P.Auxiliary.F.FiniteFieldSchemeShearEstimates
import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
    AuxiliaryTheory.GrowthScaleModels.ScaleAssembly MetricCone

structure PrimeFrameData {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  degreeEstimateConstant : ℝ
  degreeEstimates : d.DegreeEstimates degreeEstimateConstant
  candidatePrimes : Finset Nat.Primes
  primeLowerBound : ℕ
  logPrimeUpperBound : ℝ
  primeBounds : ∀ P ∈ candidatePrimes, primeLowerBound ≤ (P : ℕ) ∧ Real.log (P : ℕ) ≤ logPrimeUpperBound
  lam : ℝ≥0
  κ : ℝ
  κ₁ : ℝ
  κ' : ℝ
  kappaNonneg : 0 ≤ κ
  frameApproximationError : ℝ
  primePowerCombination : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  admissibleFamily : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  primePowerCombinationLaws : ∀ P ∈ candidatePrimes, PrimePowerCombinationLaws (primePowerCombination P) κ κ₁ lam
  unitScalingInvariant : ∀ P ∈ candidatePrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    Uniform2 (fun ω α => E α ω) → primePowerCombination P (fun α ω => β α * E α ω) a = primePowerCombination P E a
  isExact : ∀ P ∈ candidatePrimes, CoordinateModels.IsAdmissibleZeta (admissibleFamily P) κ'
  frameApproximationBound : ∀ P ∈ candidatePrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
    Uniform2 (fun ω α => E α ω) → dist (admissibleFamily P E a) (primePowerCombination P E a) ≤ frameApproximationError * ∑ q, (a q : ℝ)
  frameErrorBound : ℕ → ℝ → ℝ
  coordinateUpdateGramBound : ∀ P ∈ candidatePrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ primeLowerBound → CoordinateUpdateGramBound (primePowerCombination P) κ α γ a k (frameErrorBound k (∑ q, (a q : ℝ)))
  sizes : Finset ℝ
  sizesNonneg : ∀ z ∈ sizes, 0 ≤ z
  liftStepRadius : ℕ
  relativeLiftDegreeError : ℝ
  degreeBudget : ℝ
  liftReductionError : ℝ
  sampleMismatchBound : ℝ
  lift : ℝ → Fin n → A.M.F
  lift_spec : ∀ z ∈ sizes, ∀ j : Fin n, A.isFiniteBasic (lift z j) ∧ LocalModels.IsIntegerStep (lift z j) liftStepRadius ∧
    d.D (lift z j) ≤ (1 + relativeLiftDegreeError) * ((j : ℕ) + 1) * κ * z + degreeBudget ∧
    ∀ P ∈ candidatePrimes, ∃ E, NondegenerateModApprox ((P : ℕ) ^ n) (fun _ : Unit => PrimeCoordinates.centeredCoord z 0) E sampleMismatchBound ∧
      dist (A.reduceFiltration P (lift z j)) (primePowerCombination P E (Pi.single ((), j) 1)) ≤ liftReductionError
  quarterRootScale : ℕ
  cutoffAt : ℝ
  η : ℝ
  oneLeQuarterRootScale : 1 ≤ quarterRootScale
  etaPos : 0 < η

namespace PrimeFrameData
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n)

def IsBoundedFiniteIntegerStep (y : A.M.F) : Prop := A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y S.quarterRootScale ∧
    d.D y ≤ S.cutoffAt

def degreeErrorBudget : ℝ := 4 * (S.cutoffAt + S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2) / S.η

def stepApproximationError : ℝ := √(8 * S.quarterRootScale * S.η)

def entropyErrorBound (p : ℝ) : ℝ := 4 * S.lam * √(Real.binEntropy p + p * (n * S.logPrimeUpperBound))

def HoldsOutsideExceptions (m : ℝ) (q : Nat.Primes → Prop) : Prop :=
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ m ∧ ∀ P ∈ S.candidatePrimes, P ∉ B → q P

end PrimeFrameData

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}

structure PrimeFrameScaleBounds (S : PrimeFrameData d n) (b : ℕ) (J t : ℝ) : Prop where
  cardLower : J ^ 9 / 2 ≤ S.candidatePrimes.card
  primesInWindow : ∀ P ∈ S.candidatePrimes, J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10
  primeLowerBound : J ^ 10 ≤ S.primeLowerBound
  logPrimeUpperBound : S.logPrimeUpperBound = 11 * t
  degreeEstimateConstant : S.degreeEstimateConstant ≤ t ^ 2
  lam : (S.lam : ℝ) = (⌈t ^ b⌉₊ : ℕ)
  kappaBounds : (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ S.κ' ∧ S.κ' ≤ (1 + 3 / t ^ 2) * S.κ ∧
    S.κ' ≤ 2 / 5 * (S.lam : ℝ) ^ 2
  frameApproximationError : 0 ≤ S.frameApproximationError ∧ S.frameApproximationError ≤ √(2 * n) * S.lam / t ^ 2
  frameErrorBound : ∀ (k : ℕ) (s : ℝ), k ≤ J → 0 ≤ s → s ≤ J →
    0 ≤ S.frameErrorBound k s ∧ S.frameErrorBound k s ≤ n * (S.lam : ℝ) ^ 2 / (2 * t ^ 2)
  liftStepRadius_le : (S.liftStepRadius : ℝ) ≤ t ^ (b + 5)
  relativeLiftDegreeError_eq : S.relativeLiftDegreeError = 3 / √(t)
  degreeBudget : 0 ≤ S.degreeBudget ∧ S.degreeBudget ≤ (S.lam : ℝ) ^ 2 * J / t ^ 17
  liftReductionError_le : S.liftReductionError ≤ S.lam * (4 / t ^ 3 + 1 / t ^ 5)
  sampleMismatchBound : 0 ≤ S.sampleMismatchBound ∧ S.sampleMismatchBound ≤ J⁻¹ ^ 4
  sizes : ∀ z ∈ S.sizes, t ^ 2 ≤ z ∧ z ≤ 2 * J
  quarterRootScale : S.quarterRootScale = ⌊J ^ (1 / 4 : ℝ)⌋₊
  cutoffAt : S.cutoffAt = J ^ 3
  η : S.η = J⁻¹ ^ 2

end ArithBounds
