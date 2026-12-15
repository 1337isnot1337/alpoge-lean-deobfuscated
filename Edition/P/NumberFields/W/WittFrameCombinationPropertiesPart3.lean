/- Reading edition
Defines weight linearity, Gram identities, row restriction, Gaussian limits, row
invariance, continuity estimates and approximate transport for Witt frame combinations.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

def FrameWeightAdditivity (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) a b,
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def FrameWeightHomogeneity (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p))
    (t : ℝ≥0) a, Uniform2 (fun ω α => Z α ω) → IsFrame2 w → ξ Z w (t • a) = t • ξ Z w a

def FrameGramFormula (ξ : WittFrameCombination W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) a b, Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
    pairing2 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b y

def FrameRowRestriction (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) (i : τ ↪ σ) a, Uniform2 (fun ω α => Z α ω) → IsFrame2 w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def GaussianLimits (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) a,
    Uniform2 (fun ω α => Z α ω) → IsFrame2 w → MatchedGenerated (ξ Z w a)

def FrameUnitRowInvariance (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) a
    (u : σ → ResidueClosureWittVectors p), Uniform2 (fun ω α => Z α ω) → IsFrame2 w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def IsInvariantUnderAdmissibleRowAddition (ξ : WittFrameCombination W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (ResidueClosureWittVectors p)) a (α γ : σ) (i : ℕ) (χ : ResidueClosureWittVectors p), α ≠ γ → Uniform2 (fun ω α => Z α ω) → IsFrame2 w →
    (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : ResidueClosureWittVectors p) ^ i * χ) • w γ)) a = ξ Z w a

def SingleRowDistanceBound (ξ : WittFrameCombination W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → SampleDomain → ZMod (p ^ n)) (v : Matrix Unit A (ResidueClosureWittVectors p)) (j : Fin n),
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → IsFrame2 v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω)

def teichmullerPairRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : PrimeCoordinates.PrimeFieldClosure p) :
    Matrix Unit (A ⊕ B) (ResidueClosureWittVectors p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t else 0

def HasLabelSymmetry (ξ : WittFrameCombination W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (ResidueClosureWittVectors p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → SampleDomain → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (ResidueClosureWittVectors p)) (a : ∀ i, τ i × Fin n → ℝ≥0), Uniform2 (fun ω α => Z α ω) → (∀ i, IsFrame2 (L i)) →
    ∃ E : B → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hΦ : FiniteRankModel.PreservesDim Φ) (hΨ : FiniteRankModel.PreservesDim Ψ),
        (∀ y, mapFilt hΦ (mapFilt hΨ y) = y) ∧ ∀ i, ControlledApprox (mapFilt hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
