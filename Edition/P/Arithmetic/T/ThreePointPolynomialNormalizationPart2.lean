/- Reading edition
Defines a local centered coefficient radius and a three-point normalization statement
preserving transformed heights while sending two chosen power arguments to zero and one.
-/

module
public import P.Arithmetic.L.LargeHeightSuperellipticPointReductionPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
open Polynomial NumberField Height Module ArithmeticCore.ReciprocalDifferenceHeights.Frame

def reciprocalTaylorHeight {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  centeredPolynomialHeight (C (f.eval t)⁻¹ * reflect M (taylor t f))

def centeredCoefficientRadius {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((centeredPolynomial g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))

def ThreePointFrameNormalization : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ nonzeroPowerArguments N f → s₂ ∈ nonzeroPowerArguments N f → s₃ ∈ nonzeroPowerArguments N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          binaryFormTransform (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            centeredPolynomialHeight g = reciprocalTaylorHeight (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (nonzeroPowerArguments N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ nonzeroPowerArguments N f, t ≠ s₁ →
                φ t ∈ nonzeroPowerArguments N g ∧ mordell_two_step_corollary g (φ t) = reciprocalTaylorHeight (a * N) f t

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.EffectiveMixedShimuraModelForm
