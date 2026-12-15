/- Reading edition
Defines frame combinations sending coordinate data and Witt matrices to field elements,
primitive matrices with linearly independent residues, elementary row additions, and
transport through dimension-preserving maps up to controlled approximation.
-/

module

public import P.CoordinateModels.W.WittOperatorExpansionExistence
public import P.CoordinateModels.W.WittTorusProductExpansion
public import P.CoordinateModels.S.SeparatedIntervalFrameApproximationPart2
public import P.Zeta.W.WittVectorsOverResidueClosure
public import P.Auxiliary.O.OrthogonalBoxCommutation

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone
open AuxiliaryTheory.CoordinateModels (MatchedGenerated BlockData ControlledApprox unitAction2)

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def WittMatrixFiltrationFamily (W : PrimeCoordinates.ResidueClosureModel p) (n : ℕ) : Type 1 :=
  ∀ {A σ : Type} [Fintype A] [Fintype σ], (A → SampleDomain → ZMod (p ^ n)) → Matrix σ A (WittRing2 p) → (σ × Fin n → ℝ≥0) → W.M.F

def HasIndependentResidueRows {A σ : Type} (w : Matrix σ A (WittRing2 p)) : Prop :=
  LinearIndependent (PrimeCoordinates.PrimeFieldClosure p) fun α l => (w α l).coeff 0

def addScaledRows {A σ B : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (s : WittRing2 p) (w : Matrix σ A (WittRing2 p)) :
    Matrix σ A (WittRing2 p) := fun α l => w α l + ∑ β, if top β = α then s * w (bot β) l else 0

def adjacentDigitWeights {n : ℕ} (j : Fin n) : Bool × Fin n → ℝ≥0 := fun x =>
  if x.1 then (if (x.2 : ℕ) + 1 = j then 1 else 0) else if x.2 = j then 1 else 0

def residuePoint (s : WittRing2 p) : OnePoint (PrimeCoordinates.PrimeFieldClosure p) := (s.coeff 0 : PrimeCoordinates.PrimeFieldClosure p)

variable {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ}

structure IsCompatibleWittMatrixExtension (ζ : PrimePowerCombination W n) (ξ : WittMatrixFiltrationFamily W n) (κ : ℝ) : Prop where
  base : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → SampleDomain → ZMod (p ^ n)) a, Uniform2 (fun ω α => E α ω) →
    ξ E 1 a = ζ E a
  pull : ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A'] [Fintype σ]
    (Z : A' → SampleDomain → ZMod (p ^ n)) (L : Matrix A A' ℤ) (w : Matrix σ A (WittRing2 p)) a, Uniform2 (fun ω α => Z α ω) →
    Uniform2 (fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) → HasIndependentResidueRows w →
    ξ (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) w a = ξ Z (w * L.map (Int.cast : ℤ → WittRing2 p)) a
  hEquivariant : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) a
    (g : finiteRenamingGroup), Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → g • ξ Z w a = ξ (fun α => rename2 g (Z α)) w a
  add : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) a b,
    Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → ξ Z w (a + b) = ξ Z w a ⊞₂ ξ Z w b
  smul : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p))
    (t : ℝ≥0) a, Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → ξ Z w (t • a) = t • ξ Z w a
  gram : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (WittRing2 p)) a b, Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w →
    pairing2 (ξ Z w a) (ξ Z w b) = ∑ x, ∑ y, (a x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * b y
  sub : ∀ {A σ τ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [Fintype τ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (WittRing2 p)) (i : τ ↪ σ) a, Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → (∀ q, q.1 ∉ Set.range i → a q = 0) →
    ξ Z w a = ξ Z (w.submatrix i id) fun q => a (i q.1, q.2)
  normal : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) a,
    Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → MatchedGenerated (ξ Z w a)
  unit : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) a
    (u : σ → WittRing2 p), Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → (∀ α, IsUnit (u α)) →
    ξ Z (Matrix.of fun α l => u α * w α l) a = ξ Z w a
  shearMatrix : ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → SampleDomain → ZMod (p ^ n))
    (w : Matrix σ A (WittRing2 p)) a (α γ : σ) (i : ℕ) (χ : WittRing2 p), α ≠ γ → Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w →
    (∀ m, level2 (fun j => a (α, j)) (m + i) ≤ level2 (fun j => a (γ, j)) m) →
    ξ Z (w.updateRow α (w α + ((p : WittRing2 p) ^ i * χ) • w γ)) a = ξ Z w a

def frameTransport (ξ : WittMatrixFiltrationFamily W n) : Prop :=
  ∀ {A σ I : Type} {τ : I → Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [∀ i, Fintype (τ i)] [Finite I]
    (Z : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (WittRing2 p)) (L : ∀ i, Matrix (τ i) σ (WittRing2 p)) (a : ∀ i, τ i × Fin n → ℝ≥0),
    Uniform2 (fun ω α => Z α ω) → HasIndependentResidueRows w → (∀ i, HasIndependentResidueRows (L i)) →
    ∃ E : σ → SampleDomain → ZMod (p ^ n), Uniform2 (fun ω α => E α ω) ∧ ∀ ε > 0,
      ∃ (Φ Ψ : W.M.toSubmoduleModel.Hom W.M.toSubmoduleModel) (hΦ : FiniteRankModel.PreservesDim Φ) (hΨ : FiniteRankModel.PreservesDim Ψ),
        (∀ y, CoordinateModels.mapFilt hΦ (CoordinateModels.mapFilt hΨ y) = y) ∧
        ∀ i, ControlledApprox (CoordinateModels.mapFilt hΦ (ξ E (L i) (a i))) (ξ Z (L i * w) (a i)) ε

end ZetaTheory.WittFrameConstruction
