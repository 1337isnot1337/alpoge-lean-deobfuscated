/- Reading edition
States three inputs, a local uniformizer for a prime lying over a principal prime, a
nonzero square minor when the solution space has small rank, and nondivision of prime
polynomials by some partial.
-/

module
public import P.AbelianHeights.P.ProjectionLiftInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor

open MvPolynomial Module Fintype

def LocalUniformizerExists : Prop := ∀ (K κ σ : Type) [Field K] [CharZero K] [Fintype κ] [Fintype σ]
  (z : κ → K) (t : σ → κ) (q : Ideal (MvPolynomial κ ℚ)) (f : MvPolynomial σ ℚ),
  AlgebraicIndependent ℚ (z ∘ t) → (∀ k, IsIntegral (Specialization12.rationalAdjoin (z ∘ t)) (z k)) →
  IsIntegrallyClosed (Specialization12.rationalAdjoin z) → q.IsPrime → RingHom.ker (aeval (R := ℚ) z) ≤ q → Prime f →
  q.comap (rename t) = Ideal.span {f} →
    ∃ π ∈ q, ∀ a ∈ q, ∃ s ∉ q, ∃ b, s * a - b * π ∈ RingHom.ker (aeval (R := ℚ) z)

def NonvanishingMinorExists : Prop := ∀ (L κ μ : Type) [Field L] [Fintype κ] [DecidableEq κ] (r : μ → κ → L) (n : ℕ)
  (V : Submodule L (κ → L)), n ≤ card κ → (∀ v : κ → L, (∀ i, ∑ j, r i j * v j = 0) → v ∈ V) →
  finrank L V ≤ n →
    ∃ (B : Finset κ) (e : B → μ), B.card + n = card κ ∧ (Matrix.of fun i j : B => r (e i) j).det ≠ 0

def PrimeNotDividesPartial : Prop := ∀ (σ : Type) (f : MvPolynomial σ ℚ), Prime f → ∃ j, ¬ f ∣ pderiv j f

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primeAvoidsJacobianMinor
