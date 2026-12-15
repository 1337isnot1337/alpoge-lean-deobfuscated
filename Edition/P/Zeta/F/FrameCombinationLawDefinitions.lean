/- Reading edition
Defines additivity, homogeneity, Gram formula, row restriction, Gaussian limits, unit row
invariance, coordinate shift and label symmetry laws for Witt frame combinations of
weighted filtrations.
-/

module

public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.P.ProjectiveInterpolationClosedCones
public import P.Auxiliary.H.HeightModelAndLocalPointAxiomsPart2
public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

def FrameWeightAdditivity (ξ : WittMatrixFiltrationFamily W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) a b,
    Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b

def FrameWeightHomogeneity (ξ : WittMatrixFiltrationFamily W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p))
    (t : ℝ≥0) a, Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → ξ Z w (t • a) = t • ξ Z w a

def FrameGramFormula (ξ : WittMatrixFiltrationFamily W n) (κ : ℝ) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (WittRing2 p)) a b, Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w →
    pairing2 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b y

def SubframeRestriction (ξ : WittMatrixFiltrationFamily W n) : Prop :=
  ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (WittRing2 p)) (i : τ ↪ σ) a, Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)

def GaussianLimits (ξ : WittMatrixFiltrationFamily W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) a,
    Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → MatchedGenerated (ξ Z w a)

def UnitRowScalingInvariance (ξ : WittMatrixFiltrationFamily W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) a
    (u : σ → WittRing2 p), Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a

def FrameRowShearInvariance (ξ : WittMatrixFiltrationFamily W n) : Prop :=
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (WittRing2 p)) a (α γ : σ) (i : ℕ) (χ : WittRing2 p), α ≠ γ → Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w →
    (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittRing2 p) ^ i * χ) • w γ)) a = ξ Z w a

def SingleRowDistanceBound (ξ : WittMatrixFiltrationFamily W n) (l : ℝ≥0) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z Z' : A → SampleDomain → ZMod (p ^ n)) (v : Matrix Unit A (WittRing2 p)) (j : Fin n),
    Uniform2 (fun ω α => Z α ω) → Uniform2 (fun ω α => Z' α ω) → HasIndependentResidueRows v →
    dist (ξ Z v (Pi.single ((), j) 1)) (ξ Z' v (Pi.single ((), j) 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω)

def teichmullerShearRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (c : ℕ) (t : PrimeCoordinates.PrimeFieldClosure p) :
    Matrix Unit (A ⊕ B) (WittRing2 p) :=
  Matrix.of fun _ x => if x = Sum.inr b then 1 else if x = Sum.inl l then (p : WittRing2 p) ^ c * WittVector.teichmuller p t else 0

def HasLabelSymmetry (ξ : WittMatrixFiltrationFamily W n) {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittRing2 p)) : Prop :=
  IsUnit g.det ∧ ∀ (Z : B → SampleDomain → ZMod (p ^ n)) {I : Type} {τ : I → Type} [∀ i, Fintype (τ i)] [Finite I]
    (L : ∀ i, Matrix (τ i) B (WittRing2 p)) (a : ∀ i, τ i × Fin n → ℝ≥0), Uniform2 (fun ω α => Z α ω) → (∀ i, HasIndependentResidueRows (L i)) →
    ∃ E : B → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hΦ : FiniteRankModel.PreservesDim Φ) (hΨ : FiniteRankModel.PreservesDim Ψ),
        (∀ y, mapFilt hΦ (mapFilt hΨ y) = y) ∧ ∀ i, ControlledApprox (mapFilt hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
