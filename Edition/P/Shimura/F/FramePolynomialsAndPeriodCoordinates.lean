/- Reading edition
States hypotheses for period domains asserting existence of equivariant polynomial
invariants of frames, uniqueness of frames up to invertible change with polynomial frame
families, and a linear coordinate decomposition with bounded imaginary part.
-/

import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 MixedDatum
def evalMatrix2 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := MvPolynomial.eval (fun p => F p.1 p.2) s
def ThetaHeightBoundOfGeneratingSet : Prop := forAllCoordinateEmbeddings fun n D μ₀ g r B _ e => ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (complexDimension2 D μ₀)) ℂ), 0 < q ∧
  (∀ (F : Matrix _ _ ℂ) (u : SquareMatrix (complexDimension2 D μ₀) ℂ), evalMatrix2 s (F * u) = u.det ^ q * evalMatrix2 s F) ∧ ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → evalMatrix2 s (of F) ≠ 0 ∧
    ∀ (γ : IntGL n) (β : Siegel2.SubFamily (g + r)) (δ : IntGL B.D.n), MixedShimura2.FixesLowVectors β → PureShimura2.IsAut2 B.D.L B.D.y₀ δ →
      e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * Siegel2.intToRat β.1 = Siegel2.intToRat β.1 * e.ρ x) →
      ∀ μ' ∈ hermitianDomain2 D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = modularAction β δ (e.σ μ') ∧
        evalMatrix2 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (Siegel2.den β.1 (e.σ μ').1).det *
          B.D.idx5 (δ.1.map (Int.cast : ℤ → ℂ)) (e.σ μ').2 ^ q = evalMatrix2 s (of F)
def polynomialFrameExists : Prop := forAllCoordinateEmbeddings fun n D μ₀ g r B _ e => ∀ μ₁ ∈ hermitianDomain2 D μ₀,
  (∀ F F', IsAdaptedFrame2 D μ₀ μ₁ F → IsAdaptedFrame2 D μ₀ μ₁ F' → ∃ u : SquareMatrix (complexDimension2 D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u) ∧
  ∃ L : Matrix (Fin n) (Fin (complexDimension2 D μ₀)) (MvPolynomial (MixedShimura2.EuclideanPlane (g + r) ⊕ Fin B.D.n) ℂ),
    IsAdaptedFrame2 D μ₀ μ₁ (L.map (MvPolynomial.eval (lexKey (e.σ μ₁))) :) ∧ ∀ μ ∈ hermitianDomain2 D μ₀,
      (ad D.L ℂ μ)ᵀ * L.map (MvPolynomial.eval (lexKey (e.σ μ))) = -L.map (MvPolynomial.eval (lexKey (e.σ μ)))
def linearPeriodDecomposition : Prop := forAllCoordinateEmbeddings fun n D μ₀ g r B _ e => ∃ (l : Siegel2.MatrixFamily (g + r) ℂ × Vec2 B.D.n ℂ →ₗ[ℂ] Vec2 n ℂ) (C : ℝ), ∀ μ ∈ hermitianDomain2 D μ₀,
  μ = l (MixedShimura2.inducedMap (e.σ μ).1, permutationTags (e.σ μ).2) ∧ ∃ a t, IsAut2 D μ₀ a ∧ t ∈ inducedMap D.L D.w ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • permutationTags t ∧
    ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(MixedShimura2.hSignSq (e.σ μ).1 i j).im|) ∧ ∀ F, IsAdaptedFrame2 D μ₀ μ₀ F → IsAdaptedFrame2 D μ₀ (a.map ofReal *ᵥ μ₀)
      ((a⁻¹.map ofReal)ᵀ * of F :) ∧ IsAdaptedFrame2 D μ₀ μ ((1 + ad D.L ℂ (-(I • permutationTags t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :)
end MixedShimura3
