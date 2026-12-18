/- Reading edition
Defines ScaleParameters and their numerical bounds. RepresentationHypotheses
combines ScaleInequalities with small representatives and both positive and negative
shear families. CanonicalScaleConditions specifies bounds for canonicalParameters.
-/

import P.Arithmetic.S.SignedDigitScaleLatticeEncoding
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts
import P.ExplicitBounds.L.LatticeReductionEstimateStatements
import P.ExplicitBounds.P.PrimeBlockTowerApproximation

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

structure ScaleParameters {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  level : PrimeFrameData d n
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  scaleSq : ℝ
  chainStart : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  k : ℕ

def transformFrame {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → IntRandomVariable) : τ → IntRandomVariable :=
  fun β ω => φ (fun α => Z α ω) β

def coordinateShear {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ)
    (v : σ → ℤ) : σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0

def separatedShearIndices {B σ : Type} (top bot : B → σ) : Prop :=
  Function.Injective top ∧ ∀ β β', top β ≠ bot β'

def realizesMove {A : ArithmeticModel} {q : Nat.Primes} {σ : Type} [Fintype σ] (Z : σ → IntRandomVariable)
    (pt : A.X q) (φ : (σ → ℤ) → σ → ℤ) (p δ : ℝ) : Prop :=
  ∃ g : finiteRenamingGroup, FamilyDisagreementBound (renameFamily g Z) (transformFrame φ Z) p ∧ dist (g • pt) pt ≤ δ

namespace ScaleParameters
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (K : ScaleParameters d n)

def lambdaScale : ℝ := K.level.lam

def levelLambdaDivPow (i : ℕ) : ℝ := K.level.lam / (K.Q : ℝ) ^ i

def chainSpacing : ℝ := K.J / (K.Q : ℝ) ^ 13

def levelScale : ℝ := √K.level.κ'

def boundedFiltration (c : ℕ) (y : A.M.F) : Prop :=
  A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (c * K.ρ) ∧ d.D y ≤ c * K.D₀

def smallFiltration (y : A.M.F) : Prop := LocalModels.IsIntegerStep y K.ρ₀ ∧ d.D y ≤ K.D₁

def testFiltration (y : A.M.F) : Prop :=
  A.isFiniteBasic y ∧ LocalModels.IsIntegerStep y (K.Q ^ 10 * K.ρ) ∧ d.D y ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀

def representsWeights {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop :=
  K.boundedFiltration c y ∧ TowerApproximation2.towerApproximation K.level Z a y e (i * K.π) (c * K.μ)

def weightedMass {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, GrowthScaleModels.weightedLevelMass n K.level.κ (fun j => a (α, j)) * z α

structure ScaleInequalities : Prop where
  Q_lower_bound : 100 ≤ K.Q
  n_pos : 0 < n
  n_le_Q : n ≤ K.Q
  Q_pow_sixty_le_J : (K.Q : ℝ) ^ 60 ≤ K.J
  Q_pow_sixty_le_lambdaScale : (K.Q : ℝ) ^ 60 ≤ K.lambdaScale
  kappaBounds : K.lambdaScale ^ 2 / 3 ≤ K.level.κ ∧ K.level.κ ≤ K.level.κ' ∧
    K.level.κ' ≤ 2 / 5 * K.lambdaScale ^ 2
  frameApproximationBounds : 0 ≤ K.level.frameApproximationError ∧ K.level.frameApproximationError * (K.Q : ℝ) ^ 2 ≤ K.levelLambdaDivPow 60
  trace : K.level.stepApproximationError ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.level.η ≤ 1 / (K.Q : ℝ) ^ 60
  degreeEstimate_bound : 2 * K.level.degreeEstimateConstant * (K.level.quarterRootScale : ℝ) ^ 2 ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 60 * K.ρ ≤ K.level.quarterRootScale ∧ (K.Q : ℝ) ^ 60 * K.ρ * K.D₀ ≤ K.level.cutoffAt ∧
      K.J ≤ K.D₀ ∧
    K.lambdaScale ≤ K.ρ
  budgetBounds : 0 ≤ K.level.degreeErrorBudget ∧ K.level.degreeErrorBudget ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.level.η * K.μ
  cardLarge : (K.Q : ℝ) ^ 60 * K.μ < K.level.candidatePrimes.card
  pi_lower_bounds : 0 < K.π ∧ (K.Q : ℝ) ^ 60 * Real.exp (-K.scaleSq) ≤ K.π ∧
    (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.logPrimeUpperBound - K.scaleSq) ≤ K.π
  scaleWidthBound : 0 ≤ K.scaleSq ∧ 0 ≤ K.level.logPrimeUpperBound ∧ K.scaleSq + K.level.logPrimeUpperBound ≤ K.J / (K.Q
      : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 2 * K.scaleSq ≤ K.chainStart ∧ K.chainStart ≤ 2 * (K.J / (K.Q : ℝ) ^ 12)
  sizesMem : K.scaleSq ∈ K.level.sizes ∧
    ∀ i : ℕ, i ≤ K.Q ^ 13 + 1 → K.chainStart + i * K.chainSpacing ∈ K.level.sizes
  parameter_bounds : ∀ P ∈ K.level.candidatePrimes, K.lambdaScale ^ 3 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : 2 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀

def hasSmallRepresentatives : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntRandomVariable) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0),
    (∀ α, z α ∈ K.level.sizes ∧ ApproxUniform (Z α) (z α) 0) → Fintype.card σ ≤ K.Q ^ 15 →
    ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28 →
    ∃ y, K.smallFiltration y ∧ K.representsWeights Z a y (K.levelLambdaDivPow 60) 100 1 ∧
      d.D y ≤ K.weightedMass z a + K.levelLambdaDivPow 60 * K.lambdaScale * K.J

structure ShearConditions {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntRandomVariable) (z : σ → ℝ)
    (α γ : σ) (a : σ × Fin n → ℝ≥0) (y : A.M.F) : Prop where
  hCoordFamily : ApproxProductUniform Z z 0
  scaleSq_le_z : ∀ δ, K.scaleSq ≤ z δ
  card : Fintype.card σ ≤ K.Q ^ 15
  ne : α ≠ γ
  z_gap : z γ + K.scaleSq ≤ z α
  isSmallFiltration : K.smallFiltration y
  rep : K.representsWeights Z a y (K.levelLambdaDivPow 60) 100 1
  interlacingTails : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)
  sum_le : ∑ x, (a x : ℝ) ≤ (K.Q : ℝ) ^ 28

def hasPositiveShearFamily : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntRandomVariable) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.ShearConditions Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ u : ℕ, (u : ℝ) ≤ Real.exp K.J →
      K.representsWeights (updateLinearCombination Z α γ 1 u) ((K.k : ℝ≥0) • a) (h u) (K.k * (2 * K.levelLambdaDivPow 60)) 98 2)
          ∧
    K.level.HoldsOutsideExceptions K.μ fun q => ∀ m : ℕ, dist ((A.pl q).centeredLift ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h 0))
      ((A.pl q).centeredLift ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • h ((q : ℕ) ^ m))) ≤ m * K.levelLambdaDivPow 60

def hasNegativeShearFamily : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntRandomVariable) (z : σ → ℝ) (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (y : A.M.F), K.ShearConditions Z z α γ a y → ∃ h : ℕ → A.M.F,
    (∀ s : ℕ, (s : ℝ) ≤ Real.exp (3 * K.J) →
      K.representsWeights (updateLinearCombination Z α γ 1 (-(s : ℤ))) ((K.k : ℝ≥0) • a) (h s)
        (K.k * (2 * K.levelLambdaDivPow 60)) 98 2) ∧
    ∀ (s u G L : ℕ) (a₀ : ℤ), 0 < s → u ∣ s → 0 < L → ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + L ∧
      L * LatticeReductionBounds.shiftedRelation A u G ((h 0).step c) ((h s).step ((c : ℝ) - G * K.k)) ≤
        K.k * d.D y - d.D (h 0) + K.J

structure RepresentationHypotheses : Prop where
  numerical_bounds : K.ScaleInequalities
  smallRepresentatives : K.hasSmallRepresentatives
  positiveShearFamily : K.hasPositiveShearFamily
  negativeShearFamily : K.hasNegativeShearFamily

end ScaleParameters

def initialChainSize (J t : ℝ) (Q : ℕ) : ℝ := J / (Q : ℝ) ^ 12 + 2 * t ^ 2

open Classical in
def scaleSizes (J t : ℝ) (Q : ℕ) : Finset ℝ :=
  insert (t ^ 2) ((Finset.range (Q ^ 13 + 2)).image
    fun i : ℕ => initialChainSize J t Q + i * (J / (Q : ℝ) ^ 13))

def canonicalParameters {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (b : ℕ) (J t : ℝ) (Q : ℕ)
    :
    ScaleParameters d n where
  level := S
  J := J
  Q := Q
  π := J ^ (-1 / 2 : ℝ)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  scaleSq := t ^ 2
  chainStart := initialChainSize J t Q
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := ⌊t ^ (b + 16)⌋₊
  k := Q ^ 122

structure CanonicalScaleConditions {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} (S : PrimeFrameData d n) (b C : ℕ) (J t : ℝ)
    (Q : ℕ) : Prop where
  num : PrimeFrameScaleBounds S b J t
  largeScaleConditions : LargeScaleConditions n b C S.degreeEstimateConstant J t
  Q_lower_bound : 100 ≤ Q
  n_pos : 0 < n
  n_le_Q : n ≤ Q
  t_lower_bound : (Q : ℝ) ^ 200 ≤ t
  sizes : S.sizes = scaleSizes J t Q

end ArithBounds.PrimeFrameApproximation
