/- Reading edition
Defines a chain of rectangle representations indexed by steps and automorphisms, where
each step increments the active automorphism's counts on a window, with a monotonicity
lemma for the exponential threshold.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def activeAutomorphism (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (r : ℕ) : L ≃ₐ[ℚ] L := if r + 1 = R then τ₀ else τ₁

structure ImportedChain (g : ExtendedGridPoint) (n R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → RectangleRepresentation g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  hPointwiseEq3 : ∀ r τ' i, (S r τ').φ i = 1
  bounded9 : ∀ r τ' i, (S r τ').f i ≤ n
  hInitZero : ∀ τ' i, (S 0 τ').f i = 0
  parameter_bounds : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  hStepUpdate : ∀ r < R, ∀ i, (S (r + 1) (activeAutomorphism R τ₀ τ₁ r)).f i =
    (S r (activeAutomorphism R τ₀ τ₁ r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  hOtherFixed : ∀ r < R, ∀ τ', τ' ≠ activeAutomorphism R τ₀ τ₁ r → (S (r + 1) τ').f = (S r τ').f

def ImportedChain.mono {g : ExtendedGridPoint} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ outerShift : ℝ} (C : ImportedChain g n R τ₀ τ₁ ϑ) (h : ϑ ≤ outerShift) :
    ImportedChain g n R τ₀ τ₁ outerShift :=
  { C with parameter_bounds := fun r hr => (C.parameter_bounds r hr).trans h }

end ZeroEstimates.Field.Quantitative2
