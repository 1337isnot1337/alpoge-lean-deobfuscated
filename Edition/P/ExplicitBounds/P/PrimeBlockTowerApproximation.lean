/- Reading edition
Defines prime block approximation and renaming equivariance for residue data, together
with a block Gram form, coefficient distance and weighted error expression.
-/

import P.ExplicitBounds.P.PrimeFrameEstimateParameters

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.TowerApproximation2

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

def primeBlockLiftExistence (S : PrimeFrameData d n) (Z : σ → IntRandomVariable) (p m : ℝ) : Prop :=
  S.HoldsOutsideExceptions m fun P => ∃ E, NondegenerateModApprox ((P : ℕ) ^ n) Z E p

abbrev ResidueFamily (A : ArithmeticModel) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → SampleDomain → ZMod ((P : ℕ) ^ n)) → (A.res P).M.F

def renamingEquivariant (S : PrimeFrameData d n) (w : ResidueFamily A n σ) : Prop :=
  ∀ P ∈ S.candidatePrimes, ∀ E (g : finiteRenamingGroup), Uniform2 (fun ω α => E α ω) → g • w P E = w P fun α => rename2 g (E α)

def approximatesResidues (S : PrimeFrameData d n) (Z : σ → IntRandomVariable) (w : ResidueFamily A n σ) (y : A.M.F) (e p m : ℝ) :
    Prop :=
  S.HoldsOutsideExceptions m fun P => ∀ E, NondegenerateModApprox ((P : ℕ) ^ n) Z E p → dist (A.reduceFiltration P y) (w P E) ≤ e

def towerApproximation (S : PrimeFrameData d n) (Z : σ → IntRandomVariable) (a : σ × Fin n → ℝ≥0) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  approximatesResidues S Z (fun P E => S.primePowerCombination P E a) y e p m

def blockGramForm (S : PrimeFrameData d n) (a b : σ × Fin n → ℝ) : ℝ :=
  ∑ x, ∑ y, a x * blockMinGram σ n S.κ x y * b y

def coefficientDistance (S : PrimeFrameData d n) (a b : σ × Fin n → ℝ≥0) : ℝ :=
  √(blockGramForm S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x)

def weightedErrorBound (S : PrimeFrameData d n) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ x, (a x : ℝ) * ((1 + S.relativeLiftDegreeError) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.degreeBudget) +
    Fintype.card (σ × Fin n) * (2 * S.degreeEstimateConstant * (S.quarterRootScale : ℝ) ^ 2)

end ArithBounds.TowerApproximation2
