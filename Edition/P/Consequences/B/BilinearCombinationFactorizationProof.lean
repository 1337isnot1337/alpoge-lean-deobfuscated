/- Reading edition
Proves that for small parameters the bilinear torsion combination factors as the damping
terms times the auxiliary Weierstrass product at a shifted half period point, using
lattice avoidance.
-/

module
public import P.Consequences.W.WeierstrassAuxiliaryTaylorBounds

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality

open StatementData

theorem factorization_from_lattice_avoidance : FactorizationFromLatticeAvoidance := by
  intro baseRing p _ Λ l Y S S' G G' c t s hp hΛ hY hG hG' ht hDegBound
  have hImBound : ∀ u : ℂ, ‖u‖ ≤ 1 / 4 → |u.im| ≤ Y + 1 := fun u hu =>
    (Complex.abs_im_le_norm u).trans (hu.trans (by linarith))
  unfold bilinearCombination weightedWeierstrassPProductSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h0 := baseRing p Λ 0 t (m 0) hp hΛ ht
  have h1 := baseRing p Λ 1 (t + s) (m 1) hp hΛ hDegBound
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  rw [((hG.2.2 (m 0)).2 t (hImBound t ht)).2 h0,
    ((hG'.2.2 (m 1)).2 (t + s) (hImBound _ hDegBound)).2 h1]
  simp only [Fin.prod_univ_two, shiftedHalfPeriodPoint, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

end ArithmeticResults.EllipticTorsionTheory.FinalCountingInequality
