/- Reading edition
Defines two propositions, one asserting integral points of polynomial systems specialize
to algebraic points preserving units, the other a Hensel-type approximation of roots of
monic integral polynomials.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.IntegralSpecialization
open Polynomial
open scoped NNReal

def integralPointSpecializes : Prop := ∀ (F : Type) [Field F] [Algebra AlgebraicNumbers3 F] (s : FinitePlace5) (v : Valuation F ℝ≥0) (g : ℕ)
  (T : Fin g → F) (y : F) (Q G : (MvPolynomial (Fin g) AlgebraicNumbers3)[X]),
  (∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) → (∀ i, v (T i) ≤ 1) → v y ≤ 1 →
  (∀ k d, s.v ((Q.coeff k).coeff d) ≤ 1) → (∀ k d, s.v ((G.coeff k).coeff d) ≤ 1) →
  Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 → v (MvPolynomial.aeval T Q.leadingCoeff) = 1 →
  v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 →
  ∃ (t : Fin g → AlgebraicNumbers3) (η : AlgebraicNumbers3), (∀ i, s.v (t i) ≤ 1) ∧ s.v η ≤ 1 ∧ (Q.map (MvPolynomial.eval t)).eval η = 0 ∧
    s.v (MvPolynomial.eval t Q.leadingCoeff) = 1 ∧ s.v ((G.map (MvPolynomial.eval t)).eval η) = 1

def henselRootApproximation : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (w : Valuation L ℝ≥0) (q : L[X]) (e : L) (ρ : ℝ≥0),
  q.Monic → (∀ i, w (q.coeff i) ≤ 1) → w e ≤ 1 → w (q.eval e) ≤ ρ → ρ < 1 → w (q.derivative.eval e) = 1 →
  ∃ z, q.IsRoot z ∧ w (e - z) ≤ ρ ∧ w (q.derivative.eval z) = 1

end ArithmeticCore.AbelianHeights2.Dual.IntegralSpecialization
