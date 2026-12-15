/- Reading edition
Defines homogeneous coordinate refinements that cover each original chart, span all
monomials of a fixed degree modulo the equations, and retain finitely many defining
equations.
-/

module
public import P.Consequences.P.ProjectiveGroupFunctorCotangentCriteria

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type}

structure HomogeneousChartCover (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  r₁ : ℕ
  D : ℕ
  Φ : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  chart2 : Fin (r₁ + 1) → Fin (r + 1)
  deflatedFiber : Fin (r₁ + 1) → MvPolynomial (Fin (r + 1)) k
  n₀ : ℕ
  eqn : Fin n₀ → ι
  pos : 0 < D
  isHomog : ∀ d, (deflatedFiber d).IsHomogeneous (D - 1)
  eq_mul : ∀ d, Φ d = X (chart2 d) * deflatedFiber d
  coeffs_eq_zero : ∀ ν : Fin (r + 1) →₀ ℕ, ν.degree = D → ∃ p : MvPolynomial (Fin (r₁ + 1)) k, p.IsHomogeneous 1 ∧
    aeval Φ p - monomial ν 1 ∈ Ideal.span (Set.range ρ)
  mem_span : ∀ j, ρ j ∈ Ideal.span (Set.range fun i => ρ (eqn i))
  cover : ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), x b = 1 →
    (∀ j, aeval x (ρ j) = 0) → ∃ d, chart2 d = b ∧ aeval x (Φ d) ≠ 0

end ArithmeticResults.LogCotangent2
