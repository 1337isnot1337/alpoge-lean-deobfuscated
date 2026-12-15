/- Reading edition
Defines Jacobian minor polynomials and states an elimination polynomial existence claim
plus an effective Nullstellensatz claim bounding heights of integer elimination
polynomials by iterated growth functions.
-/

module
public import P.AbelianHeights.P.ProjectionLiftInterfaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SmoothResultantExists

open MvPolynomial ArithmeticCore.V.Vojta Fintype

def jacobianMinor3 {N : ℕ} {μ : Type} (rel : μ → MvPolynomial (Fin N) ℤ) (B : Finset (Fin N)) (e : B → μ) :
    MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i))).det

def JacobianEliminationCriterion : Prop := primeAvoidsJacobianMinor → ∀ (K : Type) [Field K] [CharZero K] (N n : ℕ) (z : Fin N → K)
  (b : Fin (n + 2) → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ) (Δ : MvPolynomial (Fin (n + 2)) ℤ),
  AlgebraicIndependent ℚ (z ∘ b) → (∀ k, IsIntegral (Specialization12.rationalAdjoin (z ∘ b)) (z k)) →
  IsIntegrallyClosed (Specialization12.rationalAdjoin z) →
  RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) →
  Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    ∃ r : MvPolynomial (Fin (n + 1)) ℚ, r ≠ 0 ∧ rename (b ∘ Fin.succ) r ∈
      Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪
        {map (Int.castRingHom ℚ) (rename b Δ)} ∪
        {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (jacobianMinor3 rel B e)})

def EffectiveNullstellensatzBound : Prop := ∀ G, Good G → Specialization12.PolynomialBoundProperties2 G → ∀ (g N m : ℕ) (κ : Type) [Fintype κ]
  (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N), N + m + card κ ≤ g → (∀ j, Bounded2 g (f j)) →
  (∃ r : MvPolynomial (Fin m) ℚ, r ≠ 0 ∧ rename b r ∈ Specialization12.castIdeal ℚ f) →
    ∃ r : MvPolynomial (Fin m) ℤ, r ≠ 0 ∧ Bounded2 (G^[9] g) r ∧ rename b r ∈ Ideal.span (Set.range f)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.SmoothResultantExists
