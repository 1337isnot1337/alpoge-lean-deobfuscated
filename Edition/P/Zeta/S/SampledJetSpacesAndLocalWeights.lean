/- Reading edition
Defines jet spaces sampled at multiples of a block size, their dimension losses against
filtration steps, weighted growth sums and local valuation factors.
-/

module

public import P.Zeta.U.UniformRadiusIntegralNodeData
public import P.ZeroEstimates.T.TruncatedSymmetricPowerDefects

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

section ImportedGeneralCase

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def sampledJetOrders (radius8 b : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * radius8 / b)).image (· * b)

def sampledJetSpace (g : Matrix (Fin 2) (Fin 2) K) (radius8 b : ℕ) (B : ℕ → SaturatedFamily M) : M.Sub (Fin (2 * radius8)) :=
  ⨆ i ∈ sampledJetOrders radius8 b, ((B i).jets g i).map (multMatrix ((Polynomial.X : K[X]) ^ (2 * radius8 - i)) i (2 * radius8))

def sampledJetDimLoss (g : Matrix (Fin 2) (Fin 2) K) (radius8 b : ℕ) (B : ℕ → SaturatedFamily M) (z : M.F) : ℝ :=
  FiniteRankModel.size2 (sampledJetSpace g radius8 b B) - FiniteRankModel.size2 (sampledJetSpace g radius8 b B ⊓ jetStepSpace z radius8)

def weightedGrowthSum (radius8 b : ℕ) (B : ℕ → SaturatedFamily M) : ℝ :=
  ∑ i ∈ sampledJetOrders radius8 b, (B i).growthRate * (2 * (i : ℝ) * b - (b : ℝ) ^ 2)

end ImportedGeneralCase

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def nodeJetSubspace (b : ℕ) (B : ℕ → SaturatedFamily A.M) (v : Fin k) : A.M.Sub (Fin (2 * F.radius8)) := sampledJetSpace (F.E.g v) F.radius8 b B

def stackedSampledJets (b : ℕ) (B : ℕ → SaturatedFamily A.M) : A.M.Sub (Fin (2 * F.radius8) × Fin k) := SubmoduleModel.Sub.stack (F.nodeJetSubspace b B)

def delta (b : ℕ) (B : ℕ → SaturatedFamily A.M) (v : Fin k) : ℝ := sampledJetDimLoss (F.E.g v) F.radius8 b B (F.E.z v)

def localValuationWeight (ℓ : Nat.Primes) (v : Fin k) : ℝ := 2 * (2 * F.radius8 : ℕ) * padicValInt ℓ (F.nodePolyExceptEval v)

def taylorCoeffMatrix2 (b e : ℕ) : Matrix (Fin b × Fin k) (Fin e) ℤ :=
  Matrix.of fun rowIdx n => ((n : ℕ).choose (rowIdx.1 : ℕ) : ℤ) * F.node rowIdx.2 ^ ((n : ℕ) - rowIdx.1)

end UniformNodeData

end ZetaTheory.Probabilistic
