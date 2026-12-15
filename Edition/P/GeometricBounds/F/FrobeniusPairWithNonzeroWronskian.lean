/- Reading edition
Given a nonzero polynomial relation in u and independent coordinates, produces a single
variable relation for u over polynomial coefficients whose derivative does not vanish
identically along the data.
-/

import P.GeometricBounds.A.AnalyticAndAlgebraicEstimateDependencies

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace AlgebraicDependence3

theorem exists_relation_derivative_ne_zero {Y : Type} {n : ℕ} (t : Y → Fin n → ℂ) (u : Y → ℂ)
    (hind : ∀ q : MvPolynomial (Fin n) ℂ, q ≠ 0 → ∃ y, MvPolynomial.eval (t y) q ≠ 0)
    {Q : MvPolynomial (Fin (n + 1)) ℂ} (hQ : Q ≠ 0) (h : ∀ y, MvPolynomial.eval (Fin.cons (u y) (t y)) Q = 0) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), (∀ y, P.eval₂ (MvPolynomial.eval (t y)) (u y) = 0) ∧
      ∃ y, P.derivative.eval₂ (MvPolynomial.eval (t y)) (u y) ≠ 0 := by
  have key : ∀ (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) ℂ)), P.natDegree = d → P ≠ 0 →
      (∀ y, P.eval₂ (MvPolynomial.eval (t y)) (u y) = 0) →
      ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), (∀ y, P.eval₂ (MvPolynomial.eval (t y)) (u y) = 0) ∧
        ∃ y, P.derivative.eval₂ (MvPolynomial.eval (t y)) (u y) ≠ 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro P hd hP hz
      by_cases h0 : P.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hP hz
        obtain ⟨y, hy⟩ := hind (P.coeff 0) fun e => hP (by rw [e, map_zero])
        exact absurd (by simpa using hz y) hy
      · by_cases hDerivVanish2 : ∀ y, P.derivative.eval₂ (MvPolynomial.eval (t y)) (u y) = 0
        · refine ih _ (hd ▸ Polynomial.natDegree_derivative_lt h0) P.derivative rfl (fun e => h0 ?_) hDerivVanish2
          exact Polynomial.derivative_eq_zero.mp e
        · exact ⟨P, hz, not_forall.mp hDerivVanish2⟩
  refine key _ (MvPolynomial.finSuccEquiv ℂ n Q) rfl (by simpa using hQ) fun y => ?_
  rw [← h y, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map]

end AlgebraicDependence3

end ArithmeticCore.MilnorWood2.ChartCover2
