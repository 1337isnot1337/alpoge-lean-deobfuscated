/- Reading edition
P.M97218 · What does it mean to reduce a positive definite matrix over the integers?

congr U Y (source line 17) is UᵀYU, the quadratic form of Y written in the basis given by
the columns of U. The condition IsUnit U.det says det U = ±1, so the columns are a basis
of ℤᵍ. Two statements concern every positive definite Y.

ReducedDecompositionExists (lines 20–25). Some such U gives UᵀYU = NᵀDN. Here N is upper
triangular with ones on the diagonal and all other entries at most 1/2 in absolute value.
D is diagonal with positive entries and dᵢ ≤ 2dᵢ₊₁. P.M20817 proves this by induction on g.

ReducedBasisExists (lines 27–32). Some such U gives a matrix B = UᵀYU whose diagonal does
not decrease, with 2|Bᵢⱼ| ≤ Bᵢᵢ for i < j and mᵀBm ≥ c Σ Bᵢᵢmᵢ² for all real m. The positive
constant c is chosen before Y, so it depends only on g. P.M37766 derives this from the
first statement.

Lines 34–56 define τ ↦ (Aτ + B)(Cτ + D)⁻¹. P.M32865 constructs integral symplectic matrices
that add an integer k to τ₀₀, send τ to UᵀτU or implement the partial inversion of lines
42–44. In the last case det(Cτ + D) = τ₀₀ for every τ. The formula for the transformed
matrix requires τ₀₀ ≠ 0.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace PolynomialHeightBounds.levelReduction2

open Matrix

def congr {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (Y : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  (U.map ((↑) : ℤ → ℝ))ᵀ * Y * U.map ((↑) : ℤ → ℝ)

def ReducedDecompositionExists : Prop :=
  ∀ (g : ℕ) (Y : Matrix (Fin g) (Fin g) ℝ), Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      ∃ (N : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, N i i = 1) ∧ (∀ i j, j < i → N i j = 0) ∧
        (∀ i j, i < j → |N i j| ≤ 1 / 2) ∧ (∀ i, 0 < d i) ∧
        (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 2 * d j) ∧ congr U Y = Nᵀ * diagonal d * N

def ReducedBasisExists : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ Y : Matrix (Fin g) (Fin g) ℝ, Y.PosDef →
    ∃ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det ∧
      (∀ i j, i ≤ j → congr U Y i i ≤ congr U Y j j) ∧
      (∀ i j, i < j → 2 * |congr U Y i j| ≤ congr U Y i i) ∧
      ∀ m : Fin g → ℝ, c * ∑ i, congr U Y i i * m i ^ 2 ≤ m ⬝ᵥ congr U Y *ᵥ m

def automorphyFactor7 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₂₂.map ((↑) : ℤ → ℂ)

def act2 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ :=
  (γ.toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + γ.toBlocks₁₂.map ((↑) : ℤ → ℂ)) * (automorphyFactor7 γ τ)⁻¹

def inversionAction {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then (if j = 0 then -1 / τ 0 0 else τ 0 j / τ 0 0)
    else if j = 0 then τ i 0 / τ 0 0 else τ i j - τ i 0 * τ 0 j / τ 0 0

def TranslationRealized : Prop :=
  ∀ (g : ℕ) (k : ℤ), ∃ γ ∈ symplecticGroup (Fin (g + 1)) ℤ,
    ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, act2 γ τ = τ + Matrix.single 0 0 (k : ℂ)

def UnimodularActionRealized : Prop :=
  ∀ (g : ℕ) (U : Matrix (Fin g) (Fin g) ℤ), IsUnit U.det → ∃ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, act2 γ τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ)

def QuarterTurnSymplectic : Prop :=
  ∀ g : ℕ, ∃ γ ∈ symplecticGroup (Fin (g + 1)) ℤ, ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ,
    (automorphyFactor7 γ τ).det = τ 0 0 ∧ (τ 0 0 ≠ 0 → act2 γ τ = inversionAction τ)

end PolynomialHeightBounds.levelReduction2
